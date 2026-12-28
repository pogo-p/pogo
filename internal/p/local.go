package p

import (
	"cmp"
	"encoding/binary"
	"hash/maphash"
	"slices"
)

// Partial order reduction. A step is local when it sends, creates and announces nothing, halts nobody
// and took no null event: it only used up its machine's own event or pause. Other machines can at most queue more
// events behind it, so it commutes with all they do, and a state where some machine's step is local needs no other
// machine's step explored: each is still there after it. No cycle is made of local steps alone, as each uses up an
// event or a pause and adds none, so none puts another machine off for good, and specs see the same events in the same
// orders.

// told is what other machines and specs may see of a step; a reduced search's sends at most once.
type told struct {
	to       int    // the machine it sent to; 0: none
	monitors uint64 // those that saw it, by bit
	makes    bool   // it created a machine
	more     bool   // something else
}

func (t told) any() bool { return t != told{} }

// localFirst puts the machines whose next step is likely local first, then those whose is likely apart, and gives the
// place of each, in a state just hashed: by canonical, if alike.
func (r *run) localFirst(enabled []*machine, alike bool) []uint64 {
	d := r.dfs
	alone := len(enabled) == 1 // one is enough: no other's step is explored then
	for _, m := range enabled {
		m.find(alike)
		m.turn = m.can
		if did, ok := d.habits[m.place]; ok && m.can != near {
			if m.turn = far; !did.any() {
				m.turn = near
			}
		}
		alone = alone || m.turn == near
	}
	for _, m := range enabled {
		if !alone && m.turn == far && r.apart(m, d.habits[m.place], len(r.machines)) {
			m.turn, alone = aside, true
		}
	}
	slices.SortStableFunc(enabled, func(a, b *machine) int { return cmp.Compare(a.turn, b.turn) })
	places := make([]uint64, len(enabled))
	for i, m := range enabled {
		places[i] = m.place
	}
	return places
}

// reach is how far a machine's next step reaches.
type reach uint8

const (
	noStep  reach = iota + 1
	near          // it is local
	aside         // it is apart: see apart.go
	restOf        // the rest of a step
	farther       // or it may be anything
	far           // others may see it
)

// habits is what the steps machines took did, by the place each began in: what the next from there likely does.
type habits map[uint64]told

// maxHabits bounds those a worker keeps.
const maxHabits = 1 << 12

const itself = -1 // told.to in a habit: a place has the names of the other machines, but not whose place it is

// learn notes what a step of m from place did.
func (h habits) learn(place uint64, m *machine, did told) {
	if did.to == m.id {
		did.to = itself
	}
	old, known := h[place]
	if known && (old == did || old.any() && !did.any()) { // another choice from there does more
		return
	}
	if len(h) >= maxHabits {
		clear(h)
	}
	h[place] = did
}

// find notes m's place in its code, with its values and events.
func (m *machine) find(alike bool) {
	m.place = m.hash
	if !alike {
		return
	}
	h := m.blind
	for _, t := range m.tells {
		h = mix(h, t.h^uint64(t.id)) //nolint:gosec // an id
	}
	m.place = h
}

// reaches guesses how far the step that able found reaches.
func (m *machine) reaches() reach {
	switch m.park {
	case preempted, turning:
		return restOf
	case unstarted:
		if m.decl.quiet {
			return near
		}
	case idle:
		if m.at > 0 {
			if t := m.state.On[m.inbox[m.at-1].name]; t != nil && t.quiet {
				return near
			}
		}
	case receiving, dead:
	}
	return farther
}

// markQuiet finds the handlers whose code shows that they send, create and announce nothing. A guess is enough: the
// search watches what each step does.
func (prog *Program) markQuiet() {
	for _, d := range prog.Machines {
		d.quiet = d.Start != nil && quiet(d.Start.Entry, map[*FunDecl]bool{})
		d.markRings()
		for _, s := range d.States {
			for _, t := range s.transitions() {
				seen := map[*FunDecl]bool{}
				t.quiet = t.Kind == Ignore || quiet(t.Fun, seen) &&
					(t.Kind != Goto || quiet(s.Exit, seen) && quiet(t.Target.Entry, seen))
			}
		}
	}
}

func quiet(f *FunDecl, seen map[*FunDecl]bool) bool {
	if f == nil || f.Body == nil || seen[f] {
		return true
	}
	seen[f] = true
	ok := true
	call := func(e Expr) {
		switch e := e.(type) {
		case *NewExpr:
			ok = false
		case *CallExpr:
			ok = ok && quiet(e.Fun, seen)
		}
	}
	eachStmt(f.Body, func(s Stmt) {
		switch s := s.(type) {
		case *SendStmt, *AnnounceStmt, *RaiseStmt, *ReceiveStmt:
			ok = false
		case *GotoStmt:
			ok = ok && (s.Target == nil || quiet(s.Target.Entry, seen))
		case *ExprStmt:
			call(s.X)
		case *AssignStmt:
			call(s.RHS)
		}
	})
	return ok
}

// markRings finds the states on loops of gotos that need no event, and back, one of which every such loop goes through.
func (d *MachineDecl) markRings() {
	const open, closed = 1, 2
	next, prev := map[*StateDecl][]*StateDecl{}, map[*StateDecl][]*StateDecl{}
	for _, s := range d.States {
		next[s] = s.leadsTo()
		for _, t := range next[s] {
			prev[t] = append(prev[t], s)
		}
	}
	at := map[*StateDecl]int{}
	var walk func(*StateDecl)
	walk = func(s *StateDecl) {
		at[s] = open
		for _, t := range next[s] {
			switch at[t] {
			case open:
				s.back = append(s.back, t)
			case closed:
			default:
				walk(t)
			}
		}
		at[s] = closed
	}
	for _, s := range d.States {
		if at[s] == 0 {
			walk(s)
		}
	}
	for _, s := range d.States {
		for _, t := range s.back {
			before := spread(prev, s)
			for u := range spread(next, t) {
				u.rings = u.rings || before[u]
			}
		}
	}
}

// spread is what next leads to from s, and s.
func spread(next map[*StateDecl][]*StateDecl, s *StateDecl) map[*StateDecl]bool {
	seen := map[*StateDecl]bool{s: true}
	for todo := []*StateDecl{s}; len(todo) > 0; {
		s := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		for _, t := range next[s] {
			if !seen[t] {
				seen[t] = true
				todo = append(todo, t)
			}
		}
	}
	return seen
}

// rounds is where the steps that paused in loops of gotos went on to: a step that can only come back to such pauses
// never ends, which no path shows, as each choice might leave the loop.
type rounds struct {
	to map[uint64][]uint64 // by machine.goes; nil: it can get out
}

// add notes that a step paused at from went on to the pause at to, or got out where to is 0.
func (g *rounds) add(from, to uint64) {
	if from == 0 {
		return
	}
	if g.to == nil {
		g.to = map[uint64][]uint64{}
	}
	next, known := g.to[from]
	if known && next == nil {
		return
	}
	if past, known := g.to[to]; to == 0 || known && past == nil {
		g.to[from] = nil
		return
	}
	if !slices.Contains(next, to) {
		g.to[from] = append(next, to)
	}
}

// join adds what another worker saw.
func (g *rounds) join(o *rounds) {
	for from, next := range o.to {
		if next == nil {
			g.add(from, 0)
		}
		for _, to := range next {
			g.add(from, to)
		}
	}
}

// endless are the pauses no way leads out of, of all a finished search came to.
func (g *rounds) endless() map[uint64]bool {
	from := map[uint64][]uint64{}
	var out []uint64
	for at, next := range g.to {
		if next == nil {
			out = append(out, at)
		}
		for _, to := range next {
			from[to] = append(from[to], at)
		}
	}
	for len(out) > 0 {
		at := out[len(out)-1]
		out = out[:len(out)-1]
		for _, f := range from[at] {
			if g.to[f] != nil {
				g.to[f] = nil
				out = append(out, f)
			}
		}
	}
	stuck := map[uint64]bool{}
	for at, next := range g.to {
		if next != nil {
			stuck[at] = true
		}
	}
	return stuck
}

// leadsTo is the states that code run as s is entered may go to.
func (s *StateDecl) leadsTo() (out []*StateDecl) {
	seen := map[*FunDecl]bool{}
	raised := false
	var walk func(*FunDecl)
	walk = func(f *FunDecl) {
		if f == nil || f.Body == nil || seen[f] {
			return
		}
		seen[f] = true
		for _, c := range f.calls {
			walk(c)
		}
		eachStmt(f.Body, func(st Stmt) {
			switch st := st.(type) {
			case *GotoStmt:
				if st.Target != nil {
					out = append(out, st.Target)
				}
			case *RaiseStmt:
				if raised {
					return
				}
				raised = true
				for _, t := range s.transitions() {
					if walk(t.Fun); t.Kind == Goto {
						out = append(out, t.Target)
					}
				}
			}
		})
	}
	walk(s.Entry)
	return out
}

// merge pauses m as its step enters state to after a choice: the search goes on from there once, whichever way led there.
// P has no pause there: others may move first only if they saw nothing of the step, which is then as good as not begun.
// A step from such a pause that closes a loop of gotos never counts as local: no cycle is made of local steps alone.
func (m *machine) merge(from, to *StateDecl) {
	d := m.r.dfs
	if d == nil || m.decl.Spec || from == nil || to.Entry == nil { // without one the step ends here anyway
		return
	}
	seen := m.r.told.any() && !m.due
	loop := slices.Contains(from.back, to)
	if loop && m.park == turning {
		m.r.told.more = true
	}
	if !m.branched || !d.reduce && !loop { // a loop with a choice in it would never end the step
		return
	}
	m.r.did.open = !m.due
	if seen {
		m.r.only = m
	}
	if m.stop(turning, to.Pos); to.rings {
		m.goes = m.restOfStep()
		if d.stuck[m.goes] {
			m.fail(to.Pos, "%s goes round a loop of gotos through state %s that no choice leaves (infinite loop)", m, to.Name)
		}
	}
}

// restOfStep is what fixes the rest of m's step, the same for machines that may change places: it, under which table, and
// with symmetry the machines it names by number, each of what kind and which of them is m itself.
func (m *machine) restOfStep() uint64 {
	d := m.r.dfs
	var ids, ren []int
	if d.sym {
		ren = make([]int, len(m.r.machines)+1)
		m.eachOwn(func(v Value) {
			for _, id := range machinesIn(nil, v) {
				if ren[id] == 0 {
					ids = append(ids, id)
					ren[id] = len(ids)
				}
			}
		})
	}
	b := m.appendSelf(d.buf[:0], ren)
	switch t := &d.alikes.table; {
	case !d.sym:
		b = appendInt(m.r.appendTable(b), m.id)
	case m.r.world != nil: // what the table says, as in canonical: another world may have the same; it names no machine here
		t.set(m.r.world, m.r.table, d.seed)
		b = binary.LittleEndian.AppendUint64(b, t.fixed)
	}
	for _, id := range ids {
		b = appendValue(appendString(b, m.r.machines[id-1].decl.Name), BoolV(id == m.id))
	}
	d.buf = b
	return max(1, maphash.Bytes(d.seed, b))
}
