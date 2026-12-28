package p

import (
	"cmp"
	"encoding/binary"
	"hash/maphash"
	"slices"
	"strings"
)

// Symmetry in the exhaustive search: machines of a kind are interchangeable when no code can tell them apart, so a
// state and one with its machines renamed lead to the same states up to renaming. Their fingerprint is one, of the
// state with its machines renamed into a canonical order, and only the first of them is explored.

// unorderedMark, a comment on a line of its own, says that nothing in its file depends on the order in which it goes
// through a set or map of machines.
const unorderedMark = "//pogo:unordered"

// marked: text has the comment mark on a line of its own.
func marked(text, mark string) bool {
	for line := range strings.Lines(text) {
		if strings.TrimSpace(line) == mark {
			return true
		}
	}
	return false
}

// ordersMachines notes that code at pos goes through machines, or values holding them, in some order.
func (c *checker) ordersMachines(pos Pos, key *ty) {
	if hasMachine(key) && !c.prog.unordered[pos.File] {
		c.prog.tellsApart = true
	}
}

// tell is what one machine's state says of another: a hash of where it names it, blind to which machine it is.
type tell struct {
	id int
	h  uint64
}

// alikes is canonical's scratch space, by machine id.
type alikes struct {
	key, more []uint64
	order     []*machine
	blind     []int
	ren       []int
	ids       []int
	tells     []tell
	table     namedTable
}

// canonical is the fingerprint of r with its machines renamed into a canonical order, by a hash blind to ids, and the
// renaming, by id, good until the next call. Equal fingerprints mean renamings of one state, whatever order ties take.
func (r *run) canonical() (uint64, []int) {
	d := r.dfs
	a := &d.alikes
	n := len(r.machines) + 1
	a.key, a.more, a.blind = resize(a.key, n), resize(a.more, n), resize(a.blind, n)
	clear(a.blind)
	for _, ms := range [][]*machine{r.monitors, r.machines} {
		for _, m := range ms {
			m.look(a)
		}
	}
	// what each is, with what the others say of it; then again with who says it, and of whom it says things itself
	for _, m := range r.machines {
		a.key[m.id] = m.blind
	}
	clear(a.more)
	for _, ms := range [][]*machine{r.monitors, r.machines} {
		for _, m := range ms {
			for _, t := range m.tells {
				a.more[t.id] += t.h
			}
		}
	}
	if r.world != nil {
		a.table.set(r.world, r.table, d.seed)
		for id, h := range a.table.tells {
			a.more[id] += h
		}
	}
	for id := range a.key {
		a.key[id] = mix(a.key[id], a.more[id])
	}
	clear(a.more)
	for _, m := range r.machines {
		for _, t := range m.tells {
			a.more[t.id] += mix(t.h, a.key[m.id])
			a.more[m.id] += mix(a.key[t.id], t.h)
		}
	}
	for _, m := range r.machines { // a kind's machines side by side, as fewer renamings are left then
		a.key[m.id] = uint64(m.decl.part)<<48 | mix(a.key[m.id], a.more[m.id])>>16 //nolint:gosec // no negative one
	}
	a.order = append(a.order[:0], r.machines...)
	slices.SortStableFunc(a.order, func(x, y *machine) int { return cmp.Compare(a.key[x.id], a.key[y.id]) })
	a.ren = resize(a.ren, n)
	for i, m := range a.order {
		a.ren[m.id] = i + 1
	}
	d.buf = append(d.buf[:0], 'R') // apart from fingerprint's
	b := d.buf
	for _, m := range r.monitors {
		b = m.appendTold(b, a.ren)
	}
	for _, m := range a.order {
		b = m.appendTold(b, a.ren)
	}
	if r.world != nil {
		b = binary.LittleEndian.AppendUint64(append(b, 'w'), a.table.as(a.ren))
	}
	d.buf = b
	return maphash.Bytes(d.seed, b), a.ren
}

// namedTable is a table of the pure functions without a body, to hash with its machines renamed.
type namedTable struct {
	pw       *pureWorlds
	n        int // which of its
	seed     maphash.Seed
	fixed    uint64            // the rows without a machine, hashed and summed
	rows     []Value           // the others
	tells    []uint64          // by machine id, what they say of it, blind to which machines they name
	forms    map[string]uint64 // by the names of the world's machines
	key, buf []byte
}

// maxTableForms bounds the renamings of a table that a worker keeps.
const maxTableForms = 1 << 13

func (t *namedTable) set(pw *pureWorlds, n int, seed maphash.Seed) {
	if t.pw == pw && t.n == n {
		return
	}
	ids := pw.first + len(pw.kinds)
	*t = namedTable{pw: pw, n: n, seed: seed, tells: make([]uint64, ids), forms: map[string]uint64{}, key: t.key, buf: t.buf}
	blind := make([]int, ids)
	for i, a := range pw.apps {
		row := &TupleV{Elems: append(pw.args(a), StrV(a.key.name), pw.tables[n][i])}
		h := t.rowHash(row, blind)
		if !holdsMachine(row) {
			t.fixed += h
			continue
		}
		t.rows = append(t.rows, row)
		for at, e := range row.Elems {
			for _, id := range machinesIn(nil, e) {
				t.tells[id] += mix(h, uint64(at)) //nolint:gosec // an index
			}
		}
	}
}

func (t *namedTable) rowHash(row Value, ren []int) uint64 {
	t.buf = appendValueAs(t.buf[:0], row, ren)
	return maphash.Bytes(t.seed, t.buf)
}

// hash is the table's with its machines renamed by ren. Equal ones mean functions that are the same up to that.
func (t *namedTable) hash(ren []int) uint64 {
	h := t.fixed
	for _, row := range t.rows {
		h += t.rowHash(row, ren)
	}
	return h
}

// as is hash, kept.
func (t *namedTable) as(ren []int) uint64 {
	if len(t.rows) == 0 {
		return t.fixed
	}
	t.key = intsKey(t.key[:0], ren[t.pw.first:][:len(t.pw.kinds)])
	h, ok := t.forms[string(t.key)]
	if !ok {
		if h = t.hash(ren); len(t.forms) >= maxTableForms {
			clear(t.forms)
		}
		t.forms[string(t.key)] = h
	}
	return h
}

// appendTold is appendAs by what look found, where that is enough.
func (m *machine) appendTold(b []byte, ren []int) []byte {
	if m.byNames {
		return m.appendAs(append(b, 'a'), ren)
	}
	b = binary.LittleEndian.AppendUint64(append(b, 't'), m.blind)
	for _, t := range m.tells {
		b = appendInt(b, ren[t.id])
	}
	return b
}

// byNames says v has a set or map whose order depends on how machines are named.
func byNames(v Value) bool {
	switch v := v.(type) {
	case *TupleV:
		return slices.ContainsFunc(v.Elems, byNames)
	case *SeqV:
		return slices.ContainsFunc(v.Elems, byNames)
	case *SetV:
		return slices.ContainsFunc(v.keys, holdsMachine)
	case *MapV:
		return slices.ContainsFunc(v.keys, holdsMachine) || slices.ContainsFunc(v.vals, byNames)
	}
	return false
}

func mix(a, b uint64) uint64 {
	a = (a ^ b) * 0x9e3779b97f4a7c15
	return a ^ a>>29
}

// look finds m's hash blind to machine ids and what it says of machines, unless it hasn't changed since.
func (m *machine) look(a *alikes) {
	if m.looked && m.r.dfs.saves >= 0 {
		return
	}
	d := m.r.dfs
	d.buf = m.appendAs(d.buf[:0], a.blind)
	m.blind, m.looked, m.byNames = maphash.Bytes(d.seed, d.buf), true, false
	tells := a.tells[:0]
	at := uint64(0)
	say := func(vs ...Value) { // as one
		a.ids = a.ids[:0]
		for _, v := range vs {
			a.ids = machinesIn(a.ids, v)
		}
		if len(a.ids) == 0 {
			return
		}
		b := binary.LittleEndian.AppendUint64(d.buf[:0], at)
		for _, v := range vs {
			b = appendValueAs(b, v, a.blind)
		}
		d.buf = b
		h := maphash.Bytes(d.seed, b)
		for i, id := range a.ids {
			tells = append(tells, tell{id, mix(h, uint64(i))}) //nolint:gosec // an index
		}
	}
	m.eachValue(func(v Value) {
		at++
		m.byNames = m.byNames || byNames(v)
		switch v := v.(type) {
		case *SetV:
			for _, k := range v.keys {
				say(k)
			}
		case *MapV:
			for i, k := range v.keys {
				say(k, v.vals[i])
			}
		default:
			say(v)
		}
	})
	a.tells, m.tells = tells, slices.Clone(tells) // saved states share m.tells
}

// eachValue calls f with every value appendAs encodes.
func (m *machine) eachValue(f func(Value)) {
	if m.eachOwn(f); m.r.dfs.reduce && m.park == dead {
		return
	}
	for _, e := range m.inbox {
		f(e.payload)
	}
}

// machinesIn appends the ids of the machines in v, in v's order.
func machinesIn(ids []int, v Value) []int {
	switch v := v.(type) {
	case MachineV:
		return append(ids, v.ID)
	case *TupleV:
		for _, e := range v.Elems {
			ids = machinesIn(ids, e)
		}
	case *SeqV:
		for _, e := range v.Elems {
			ids = machinesIn(ids, e)
		}
	case *SetV:
		for _, k := range v.keys {
			ids = machinesIn(ids, k)
		}
	case *MapV:
		for i, k := range v.keys {
			ids = machinesIn(machinesIn(ids, k), v.vals[i])
		}
	}
	return ids
}

// renameMachines is v with each machine id renamed by ren.
func renameMachines(v Value, ren []int) Value {
	all := func(vs []Value) []Value {
		out := make([]Value, len(vs))
		for i, e := range vs {
			out[i] = renameMachines(e, ren)
		}
		return out
	}
	if !holdsMachine(v) {
		return v
	}
	switch v := v.(type) {
	case MachineV:
		v.ID = renamed(v.ID, ren)
		return v
	case *TupleV:
		return &TupleV{Names: v.Names, Elems: all(v.Elems)}
	case *SeqV:
		return &SeqV{Elems: all(v.Elems)}
	case *SetV:
		out := &SetV{}
		out.keys = all(v.keys) // only encoded, never looked into
		return out
	case *MapV:
		out := &MapV{vals: all(v.vals)}
		out.keys = all(v.keys)
		return out
	}
	return v
}

// value is the hash of v with its machines renamed by ren, kept to rename it again.
func (l *graphLog) value(v Value, ren []int) uint64 {
	if ren == nil {
		ren = []int{} // encoded as renamed ones are
	}
	l.buf = appendValueAs(l.buf[:0], v, ren)
	h := maphash.Bytes(l.seed, l.buf)
	if holdsMachine(v) {
		if _, ok := l.values[h]; !ok {
			if l.values == nil {
				l.values = map[uint64]Value{}
			}
			l.values[h] = renameMachines(v, ren)
		}
	}
	return h
}

// lift is part, the states of in, with machines told apart again: from its first state on, a state for each way its
// machines may have changed places, so that a cycle's machines and choices are the same all the way round.
func (g *graph) lift(part []int32, in inside) *graph {
	l := &graph{}
	type place struct{ node, perm int32 }
	at := map[place]int32{}
	var perms listTable[int] // by id in the canonical order of a state, the id at the first one; empty: the same
	var todo []place
	come := func(n int32, perm []int) int32 {
		p := place{n, perms.index(intsKey(nil, perm), perm)}
		i, ok := at[p]
		if !ok {
			i = int32(len(todo)) //nolint:gosec // memory runs out first
			at[p] = i
			todo = append(todo, p)
		}
		return i
	}
	steps := map[place]int32{}
	come(part[0], nil)
	for i := 0; i < len(todo); i++ {
		p := todo[i]
		perm := perms.lists[p.perm]
		as := func(id int) int { return renamed(id, perm) }
		k := *g.kindOf(p.node)
		var on []int
		for _, id := range g.enabled.lists[k.enabled] {
			on = append(on, as(id))
		}
		slices.Sort(on)
		k.enabled = l.enabled.index(intsKey(nil, on), on)
		l.nodes = append(l.nodes, graphNode{kind: l.kind(k)})
		l.first = append(l.first, len(l.edges))
		l.orig = append(l.orig, p.node)
		for _, e := range g.out(p.node) {
			if !in.keeps(&e) {
				continue
			}
			step, ok := steps[place{e.step, p.perm}]
			if !ok {
				var fs []fairPick
				for _, f := range g.picks(e.step) {
					f.took = g.valueAs(f.took, perm)
					f.fair = slices.Clone(f.fair)
					for i, v := range f.fair {
						f.fair[i] = g.valueAs(v, perm)
					}
					fs = append(fs, f)
				}
				step = l.stepOf(g.steps[e.step].outcome, fs)
				steps[place{e.step, p.perm}] = step
			}
			from, to := g.rens.lists[e.fromRen], g.rens.lists[e.toRen]
			next := make([]int, len(to))
			for id, now := range to {
				next[now] = as(from[id])
			}
			if slices.IsSorted(next) { // each keeps its place
				next = nil
			}
			e.node, e.mover, e.step = come(e.node, next), int32(as(int(e.mover))), step //nolint:gosec // machine ids fit
			l.edges = append(l.edges, e)
		}
	}
	l.first = append(l.first, len(l.edges))
	return l
}

// valueAs is the hash of the value with hash h, its machines renamed by perm.
func (g *graph) valueAs(h uint64, perm []int) uint64 {
	v, ok := g.values[h]
	if !ok || len(perm) == 0 {
		return h
	}
	return maphash.Bytes(g.seed, appendValueAs(nil, v, perm))
}

// findSwaps says for each table whether some renaming of the machines gives one of the tables. If none does, states that
// have it aren't renamings of each other.
func (pw *pureWorlds) findSwaps() []bool {
	out, sym := make([]bool, len(pw.tables)), newSymmetry(pw.kinds)
	if sym == nil {
		return out
	}
	rens := renamings(sym.groups, len(pw.kinds)+1)                                // the world's first machine is 1 here
	if len(rens) == 1 || len(rens)*len(pw.tables)*len(pw.apps) > maxRenamedApps { // too many to try
		return slices.Repeat([]bool{true}, len(out))
	}
	for i, perm := range rens {
		rens[i] = make([]int, pw.first, pw.first+len(pw.kinds))
		for _, id := range perm[1:] {
			rens[i] = append(rens[i], id-1+pw.first)
		}
	}
	ts, all, seed := make([]namedTable, len(out)), map[uint64]bool{}, maphash.MakeSeed()
	for i := range ts {
		ts[i].set(pw, i, seed)
		all[ts[i].hash(rens[0])] = true
	}
	for i := range ts {
		out[i] = slices.ContainsFunc(rens[1:], func(ren []int) bool { return all[ts[i].hash(ren)] })
	}
	return out
}

// hasCopies says r has two machines of a kind, which may change places.
func (r *run) hasCopies() bool {
	from := 0
	if r.world != nil && !r.world.swaps()[r.table] {
		from = 1 + len(r.world.kinds) // past main and the world's machines, which keep their places
	}
	for i := from; i < len(r.machines); i++ {
		if slices.ContainsFunc(r.machines[:i], func(o *machine) bool { return o.decl == r.machines[i].decl }) {
			return true
		}
	}
	return false
}
