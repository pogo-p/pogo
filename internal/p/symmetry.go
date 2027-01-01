package p

import (
	"bytes"
	"cmp"
	"encoding/binary"
	"hash/maphash"
	"maps"
	"math/bits"
	"slices"
	"sync/atomic"
)

// Symmetry reduction in the explicit search: machines of one kind are interchangeable when nothing in the
// program tells them apart, so a state and its renamings reach the same states up to renaming and break the same
// invariants. The search fingerprints each state with its machines renamed into a canonical order, and expands only
// the first of a renaming class it meets. It still expands real states, so its traces are real.

// SymmetryMode is when the explicit search keeps one state per renaming of machines of a kind: Auto but in tests.
type SymmetryMode int

const (
	SymmetryAuto SymmetryMode = iota // when a probe of the first states finds enough of them renamings of others
	SymmetryOn
	SymmetryOff
)

// defaultSymmetryThreshold is SymmetryAuto's, unless a test sets another: the probe's states per state up to renaming
// past which symmetry turns on, as a canonical fingerprint costs about 1.6 plain ones.
const defaultSymmetryThreshold = 2

// probeStates are the states SymmetryAuto's probe fingerprints both ways before deciding.
const probeStates = 4096

const (
	probing int32 = iota
	probeOn
	probeOff
)

// probe is SymmetryAuto's, shared by a world's workers: the states seen up to renaming beside the plain ones, and of
// the first probeStates added, how many were new each way.
type probe struct {
	alt                 *seenShards
	n, plainNew, altNew atomic.Int64
	state               atomic.Int32
	ratio               float64 // plainNew per altNew, set before state leaves probing
}

// note counts a state added, new or not each way; the probeStates-th decides, past threshold states per state up to
// renaming. Off, canonical fingerprints stop at once; on, the seen set changes at the end of the level.
func (p *probe) note(plainNew, altNew bool, threshold float64) {
	if p.state.Load() != probing {
		return
	}
	if plainNew {
		p.plainNew.Add(1)
	}
	if altNew {
		p.altNew.Add(1)
	}
	if p.n.Add(1) == probeStates {
		p.ratio = float64(p.plainNew.Load()) / float64(max(1, p.altNew.Load()))
		if p.ratio >= threshold {
			p.state.Store(probeOn)
		} else {
			p.state.Store(probeOff)
		}
	}
}

// endProbe makes the probe's decision the search's: the states seen up to renaming become the seen set, or the
// search goes on without symmetry. Between levels, so no worker is adding.
func (x *explorer) endProbe() {
	p := x.probe // x is ws[0]
	on := p.state.Load() == probeOn
	for _, w := range x.ws {
		if w == nil {
			continue
		}
		if on {
			w.seen = p.alt
		} else {
			w.sym = nil
		}
		w.probe = nil
	}
	if on {
		x.reduced = p.ratio
	}
}

// asymmetric says that renaming machines of one kind could change what the program does: by an order over machines (a
// foreach or keys over a set or map of them, a set indexed by position), or a param holding one. A pure function without
// a body tells them apart too, but its table is a part of the state, renamed with them; without a table there is no
// symmetry, see explore.
func (v *verifier) asymmetric() bool {
	prog := v.prog
	for _, d := range prog.Params {
		if hasMachine(v.s.ty(d.Type)) {
			return true
		}
	}
	for e := range prog.tys {
		switch e := e.(type) {
		case *IndexExpr:
			if t := prog.tys[e.X]; t != nil && t.kind == kSet && hasMachine(t.elem) {
				return true
			}
		case *CallExpr:
			if e.Name == builtinKeys || e.Name == builtinValues { // format is a free choice in the search
				if t := prog.tys[e.Args[0]]; t != nil && hasMachine(keyOf(t)) {
					return true
				}
			}
		}
	}
	found := false
	for _, f := range withReceives(prog.code()) {
		if f == nil || f.Body == nil {
			continue
		}
		eachStmt(f.Body, func(s Stmt) {
			if fe, ok := s.(*ForeachStmt); ok {
				t := prog.tys[fe.Coll]
				found = found || t != nil && t.kind != kSeq && hasMachine(keyOf(t))
			}
		})
	}
	return found
}

// hasMachine says a value of type t may hold a machine.
func hasMachine(t *ty) bool { return hasKind(t, kPerm, kMachine, kAny) }

// hasKind says t is of one of kinds, or holds such a type.
func hasKind(t *ty, kinds ...tyKind) bool {
	if t == nil {
		return false
	}
	return slices.Contains(kinds, t.kind) || hasKind(t.elem, kinds...) || hasKind(t.key, kinds...) ||
		slices.ContainsFunc(t.elems, func(e *ty) bool { return hasKind(e, kinds...) })
}

// symmetry is the explicit search's machines that renaming may swap: groups of ids of one kind, ascending.
type symmetry struct {
	groups [][]int
}

// newSymmetry groups the world's machines, kinds[i] with id i+1, by kind, keeping the groups of two or more; nil
// when there are none.
func newSymmetry(kinds []*MachineDecl) *symmetry {
	byKind := map[*MachineDecl][]int{}
	var order []*MachineDecl
	for i, d := range kinds {
		if _, ok := byKind[d]; !ok {
			order = append(order, d)
		}
		byKind[d] = append(byKind[d], i+1)
	}
	s := &symmetry{}
	for _, d := range order {
		if len(byKind[d]) > 1 {
			s.groups = append(s.groups, byKind[d])
		}
	}
	if len(s.groups) == 0 {
		return nil // nothing to swap: fingerprint as usual
	}
	return s
}

// gain is the most states per state up to renaming: the product of the groups' sizes' factorials.
func (s *symmetry) gain() float64 {
	g := 1.0
	for _, ids := range s.groups {
		for k := 2; k <= len(ids); k++ {
			g *= float64(k)
		}
	}
	return g
}

// renaming is canonical's scratch space, by machine id.
type renaming struct {
	ren, blind []int    // the canonical renaming; every machine 0
	key, in    []uint64 // each machine's hash blind to ids; the messages to it and its goto pending, summed
	msgs       []sentMsg
	order      []int
	mh         []uint64 // each machine's hash renamed, at its new place, then the monitors'
	table      namedTable
	b          []byte
}

// sentMsg is a message's hash blind to machine ids, and its target.
type sentMsg struct {
	blind uint64
	to    int
}

// canonical is the fingerprint of the run's state with its machines renamed into a canonical order: within each
// group, by a hash blind to machine ids (ties keep their order), so renamings of a state mostly share it. Equal
// fingerprints mean renamings of one state, whatever order ties take.
func (x *explorer) canonical() uint64 {
	f, c := &x.fp, &x.fp.rn
	nm := len(x.r.machines)
	c.ren, c.blind = resize(c.ren, nm+1), resize(c.blind, nm+1)
	c.key, c.in = resize(c.key, nm+1), resize(c.in, nm+1)
	clear(c.blind)
	clear(c.in)
	for id := range c.ren {
		c.ren[id] = id
	}
	// what's sent to a machine tells it apart too, as add counts it: each in flight, each content sent once (those in
	// flight too), and its goto pending; rotated apart, as a sum mixes them
	c.msgs = c.msgs[:0]
	for k, ms := range [2][]message{x.rp.flying, x.rp.sent} {
		for _, msg := range ms {
			h := x.msgHash(msg, c.blind)
			if k == 0 {
				c.in[msg.to] += h
			}
			c.msgs = append(c.msgs, sentMsg{h, msg.to})
		}
	}
	slices.SortFunc(c.msgs, func(a, b sentMsg) int { return cmp.Or(cmp.Compare(a.blind, b.blind), cmp.Compare(a.to, b.to)) })
	for i, m := range c.msgs {
		if i == 0 || m != c.msgs[i-1] {
			c.in[m.to] += bits.RotateLeft64(m.blind, 21)
		}
	}
	for id, g := range x.rp.pending {
		c.in[id] += bits.RotateLeft64(maphash.Bytes(x.seed, x.appendGoto(f.msg[:0], id, g, c.blind)), 42)
	}
	if x.world != nil { // what the table says of each does too
		c.table.set(x.world, 0, x.seed)
		for id, h := range c.table.tells {
			c.in[id] += bits.RotateLeft64(h, 13)
		}
	}
	for _, g := range x.sym.groups {
		c.order = append(c.order[:0], g...)
		for _, id := range g {
			c.key[id] = x.machineHash(id-1, x.r.machines[id-1], c.blind)*31 + c.in[id]
		}
		slices.SortStableFunc(c.order, func(a, b int) int { return cmp.Compare(c.key[a], c.key[b]) })
		for i, id := range c.order {
			c.ren[id] = g[i]
		}
	}
	c.mh = resize(c.mh, nm)
	for n, m := range x.machines() {
		if h := x.machineHash(n, m, c.ren); n < nm {
			c.mh[c.ren[m.id]-1] = h
		} else {
			c.mh = append(c.mh, h)
		}
	}
	c.b = x.appendOrder(x.appendMessages(x.appendPending(appendHashes(c.b[:0], c.mh), c.ren), c.ren), c.ren)
	if x.world != nil {
		c.b = binary.LittleEndian.AppendUint64(c.b, c.table.as(c.ren))
	}
	return maphash.Bytes(x.seed, c.b)
}

// machineHash hashes machine or monitor n's state and variables, and what it goes on with in a receive, each machine in
// them renamed by ren; a variable holding none keeps the hash add gave it.
func (x *explorer) machineHash(n int, m *machine, ren []int) uint64 {
	f := &x.fp
	f.msg = appendString(f.msg[:0], m.state.Name)
	for i, v := range m.vars {
		h := f.vh[n][i] // add's, for this state
		if holdsMachine(v) {
			f.mb = appendValueAs(f.mb[:0], v, ren)
			h = maphash.Bytes(x.seed, f.mb)
		}
		f.msg = binary.LittleEndian.AppendUint64(f.msg, h)
	}
	f.msg = m.appendWait(f.msg, ren)
	return maphash.Bytes(x.seed, f.msg)
}

// appendPending appends the gotos pending, by machine, each machine renamed by ren (nil: as it is).
func (x *explorer) appendPending(b []byte, ren []int) []byte {
	f := &x.fp
	f.ids = slices.AppendSeq(f.ids[:0], maps.Keys(x.rp.pending))
	slices.SortFunc(f.ids, func(a, b int) int { return cmp.Compare(renamed(a, ren), renamed(b, ren)) })
	for _, id := range f.ids {
		b = x.appendGoto(b, id, x.rp.pending[id], ren)
	}
	return b
}

// appendGoto appends machine id's goto pending g, each machine renamed by ren.
func (x *explorer) appendGoto(b []byte, id int, g goingTo, ren []int) []byte {
	b = appendString(binary.LittleEndian.AppendUint32(b, uint32(renamed(id, ren))), g.s.Name) //nolint:gosec // machine ids fit
	if g.arg != nil {
		b = appendValueAs(b, g.arg, ren)
	}
	return b
}

// appendMessages appends the messages in flight and sent (by content: their labels' action counts differ by the
// order steps ran in), each hashed alone and the hashes sorted, as a multiset's order doesn't matter; each machine
// renamed by ren (nil: as it is).
func (x *explorer) appendMessages(b []byte, ren []int) []byte {
	f := &x.fp
	f.hs = f.hs[:0]
	for _, ms := range [2][]message{x.rp.flying, x.rp.sent} {
		for _, m := range ms {
			f.hs = append(f.hs, x.msgHash(m, ren))
		}
	}
	flying := f.hs[:len(x.rp.flying)]
	slices.Sort(flying)
	b = appendHashes(b, flying)
	slices.Sort(f.hs)
	return appendHashes(b, slices.Compact(f.hs)) // sent: each content once, those in flight too
}

// msgHash is m's hash, its target and content, each machine renamed by ren.
func (x *explorer) msgHash(m message, ren []int) uint64 {
	f := &x.fp
	f.msg = appendValueAs(appendString(binary.LittleEndian.AppendUint32(f.msg[:0], uint32(renamed(m.to, ren))), m.ev.name), m.ev.payload, ren) //nolint:gosec // machine ids fit
	return maphash.Bytes(x.seed, f.msg)
}

// renamed is machine id renamed by ren, which may leave out the last ones; those keep theirs.
func renamed(id int, ren []int) int {
	if id >= len(ren) {
		return id
	}
	return ren[id]
}

func appendHashes(b []byte, hs []uint64) []byte {
	b = binary.LittleEndian.AppendUint32(b, uint32(len(hs))) //nolint:gosec // sizes fit
	for _, h := range hs {
		b = binary.LittleEndian.AppendUint64(b, h)
	}
	return b
}

// resize is s with n elements, reusing its array.
func resize[T any](s []T, n int) []T {
	if cap(s) < n {
		return make([]T, n)
	}
	return s[:n]
}

// holdsMachine says v holds a machine.
func holdsMachine(v Value) bool {
	switch v := v.(type) {
	case MachineV:
		return true
	case *TupleV:
		return slices.ContainsFunc(v.Elems, holdsMachine)
	case *SeqV:
		return slices.ContainsFunc(v.Elems, holdsMachine)
	case *SetV:
		return slices.ContainsFunc(v.keys, holdsMachine)
	case *MapV:
		return slices.ContainsFunc(v.keys, holdsMachine) || slices.ContainsFunc(v.vals, holdsMachine)
	}
	return false
}

// appendEntries appends a set's keys or a map's entries renamed by ren, in the order of their encodings: renaming
// reorders keys holding machines.
func appendEntries(b []byte, keys, vals []Value, ren []int) []byte {
	var few [16][]byte
	es, all := few[:0], make([]byte, 0, 64*len(keys)) // one buffer for all; when it grows, those before stay in the old one
	for i, k := range keys {
		from := len(all)
		all = appendValueAs(all, k, ren)
		if vals != nil {
			all = appendValueAs(all, vals[i], ren)
		}
		es = append(es, all[from:])
	}
	slices.SortFunc(es, bytes.Compare)
	b = binary.LittleEndian.AppendUint32(b, uint32(len(es))) //nolint:gosec // sizes fit
	for _, e := range es {
		b = append(binary.LittleEndian.AppendUint32(b, uint32(len(e))), e...) //nolint:gosec // sizes fit
	}
	return b
}
