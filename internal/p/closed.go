package p

import (
	"fmt"
	"math"
	"slices"
	"strings"
)

// A closed handler reads nothing of the state it starts in: no machine variable before it writes it, no payload, no
// this, no test parameter. It reaches nothing beyond its machine either: no send, new, receive, announce, raise or
// foreign call. So it runs the same from every state, and the interpreter proves it by running it: every choose, $
// and order of a foreach over a set or map tried, as the encoding leaves them open. Loops merge their paths at the head
// on states equal in what is read later, and calls are kept by their inputs, so the runs stay few.

// unknownV is a machine variable the handler hasn't written yet: reading it means the handler isn't closed.
type unknownV struct{}

func (unknownV) value()         {}
func (unknownV) String() string { return "unknown" }

// notClosed ends a closed run: the handler isn't closed, or the run passed its budget.
type notClosed struct {
	why string
	pos Pos
}

// pruned ends one path of a closed run: it broke an assume, so it is outside the model.
type pruned struct{}

// closedRun explores a closed handler's runs.
type closedRun struct {
	cur   *chooser               // the innermost exploration under way
	calls map[string][]closedOut // the ends of each, by function and inputs; nil while it runs
	reads *deadVars
	runs  int
	depth int
}

// chooser goes through every combination of one exploration's choices, depth first.
type chooser struct {
	trail []branch // the current run's choices
	at    int      // choices made so far this run
}

// closedOut is where an explored run came to: a loop's head, or one of the distinct ends of its function.
type closedOut struct {
	key  string
	vars []Value
	head *frame     // a loop's: the function there, with the locals it still reads
	to   *StateDecl // a goto's
	val  Value      // what the function returned, or the goto's payload
}

// unclosed ends a closed run where the handler does what a closed one can't.
func (m *machine) unclosed(pos Pos, why string) {
	if m.r.closed != nil {
		panic(notClosed{why, pos})
	}
}

func (c *closedRun) choice(n int) int {
	e := c.cur
	if e.at == len(e.trail) {
		e.trail = append(e.trail, branch{n: n})
	}
	e.at++
	return e.trail[e.at-1].v
}

// next sets e up for its next combination of choices; false once every one ran.
func (e *chooser) next() bool {
	for len(e.trail) > 0 {
		if b := &e.trail[len(e.trail)-1]; b.v+1 < b.n {
			b.v++
			e.at = 0
			return true
		}
		e.trail = e.trail[:len(e.trail)-1]
	}
	return false
}

// explore runs m's function from head h for every combination of the choices it makes, and gives each distinct place they
// come to once: the next loop's head, or an end. A run that pruned has none.
func (m *machine) explore(h *closedOut) []closedOut {
	c := m.r.closed
	prev := c.cur
	c.cur = &chooser{}
	defer func() { c.cur = prev }()
	var outs []closedOut
	seen := map[string]bool{}
	for {
		c.runs++
		if o, ok := m.attempt(h); ok {
			o.vars = m.vars
			o.key = c.key(&o)
			m.r.ops += len(o.key) >> 4 // the bookkeeping counts towards the budget too
			if !seen[o.key] {
				seen[o.key] = true
				outs = append(outs, o)
			}
		}
		if !c.cur.next() {
			return outs
		}
	}
}

// attempt is one run from h; false if it pruned.
func (m *machine) attempt(h *closedOut) (o closedOut, ok bool) {
	frames, scratch := m.frames, len(m.scratch)
	defer func() {
		m.frames, m.stopped = frames, false
		if r := recover(); r != nil {
			if _, cut := r.(pruned); !cut {
				panic(r)
			}
			clear(m.scratch[scratch:])
			m.scratch = m.scratch[:scratch]
		}
	}()
	m.vars = snapValues(h.vars)
	caller, fr := &frame{locals: make([]Value, 1)}, m.r.clone(h.head)
	fr.to = 0
	m.frames = []*frame{caller, fr}
	if fr.code.ins[fr.pc].op == opNext {
		m.r.closed.order(&fr.iters[len(fr.iters)-1])
	}
	for {
		m.runs(fr)
		switch {
		case m.stopped:
			return closedOut{head: fr}, true
		case len(m.frames) == 1:
			return closedOut{val: caller.locals[0]}, true
		case len(m.frames) == 0:
			mv := m.move
			m.move = crossing{}
			return closedOut{to: mv.to, val: mv.payload}, true
		}
		callee := m.frames[2]
		m.frames = m.frames[:2]
		end := m.r.closed.pick(m.ends(callee))
		m.vars = snapValues(end.vars)
		if end.to != nil {
			return closedOut{to: end.to, val: end.val}, true
		}
		if callee.to >= 0 {
			fr.locals[callee.to] = Copy(end.val)
		}
	}
}

// pick takes one of outs: the only one, or each in turn as the exploration's choice. None prunes the run.
func (c *closedRun) pick(outs []closedOut) closedOut {
	switch len(outs) {
	case 0:
		panic(pruned{})
	case 1:
		return outs[0]
	}
	return outs[c.choice(len(outs))]
}

// ends are the distinct ends of every run of the function that fr begins. The loops' heads they come to go depth first, so
// paths that meet run on once; a state that comes round again may loop forever, which the encoding doesn't rule out
// either, so the handler isn't proved by running it.
func (m *machine) ends(fr *frame) (ends []closedOut) {
	c := m.r.closed
	start := closedOut{head: fr, vars: m.vars}
	start.key = c.key(&start)
	if outs, ok := c.calls[start.key]; ok {
		if outs == nil {
			panic(notClosed{"a call may come back to a state it was in", fr.code.f.Pos})
		}
		return outs
	}
	c.calls[start.key] = nil
	color := map[string]int8{} // 1: a head being explored, 2: one that is done, or an end
	var visit func(h *closedOut)
	visit = func(h *closedOut) {
		color[h.key] = 1
		for _, o := range m.explore(h) {
			switch {
			case o.head == nil:
				if color[o.key] == 0 {
					color[o.key] = 2
					ends = append(ends, o)
				}
			case color[o.key] == 1:
				panic(notClosed{"a loop may come back to a state it was in", o.head.code.ins[o.head.pc-1].pos})
			case color[o.key] == 0:
				deep(&c.depth, func() { visit(&o) })
			}
		}
		color[h.key] = 2
	}
	deep(&c.depth, func() { visit(&start) })
	if ends == nil {
		ends = []closedOut{}
	}
	c.calls[start.key] = ends
	return ends
}

// order takes the next element of foreach it: of those left in a set or map, each in turn as the exploration's choice.
func (c *closedRun) order(it *eachOf) {
	if left := it.elems[it.next:]; it.set && len(left) > 1 {
		i := c.choice(len(left))
		it.elems, it.next = slices.Clone(left), 0
		it.elems[0], it.elems[i] = it.elems[i], it.elems[0]
	}
}

// snapValues copies values; copies share, so later writes clone.
func snapValues(vs []Value) []Value {
	out := make([]Value, len(vs))
	setValues(out, vs)
	return out
}

func setValues(dst, src []Value) {
	for i, v := range src {
		if v != nil {
			v = Copy(v)
		}
		dst[i] = v
	}
}

// key is o's encoding: equal sets and maps encode alike, whatever order their elements went in. A head forgets the locals
// that aren't read from it on.
func (c *closedRun) key(o *closedOut) string {
	var b strings.Builder
	write := func(vs []Value) {
		for _, v := range vs {
			if v == nil { // a local not declared yet
				b.WriteByte('x')
			} else {
				keyTo(&b, v)
			}
			b.WriteByte(';')
		}
		b.WriteByte('|')
	}
	write(o.vars)
	if fr := o.head; fr != nil {
		c.forget(fr)
		fmt.Fprintf(&b, "%d@%d:", fr.code.id, fr.pc)
		write(fr.locals)
		for i := range fr.iters {
			keyTo(&b, fr.iters[i].rest())
		}
		return b.String()
	}
	if o.to != nil {
		b.WriteString("goto " + o.to.Name + ";")
	}
	write([]Value{o.val})
	return b.String()
}

// forget clears the locals of fr that aren't read from where it is on.
func (c *closedRun) forget(fr *frame) {
	w := c.reads.alone(fr.code)
	for i := range fr.locals {
		if !w.need[fr.pc].has(w.local(i)) {
			fr.locals[i] = nil
		}
	}
}

// holdsCollection says v is or holds a set or map, which formats in its elements' order.
func holdsCollection(v Value) bool {
	switch v := v.(type) {
	case *SetV, *MapV:
		return true
	case *TupleV:
		return slices.ContainsFunc(v.Elems, holdsCollection)
	case *SeqV:
		return slices.ContainsFunc(v.Elems, holdsCollection)
	}
	return false
}

// closedInt ends a closed run where int op on a and b overflows: the encoding's ints are unbounded.
func closedInt(pos Pos, op string, a, b IntV) {
	var over bool
	switch op {
	case "+":
		over = b > 0 && a > math.MaxInt64-b || b < 0 && a < math.MinInt64-b
	case "-":
		over = b < 0 && a > math.MaxInt64+b || b > 0 && a < math.MinInt64+b
	case "*":
		over = a != 0 && b != 0 && ((a*b)/b != a || a == -1 && b == math.MinInt64 || b == -1 && a == math.MinInt64)
	case "/", "%":
		over = a == math.MinInt64 && b == -1
	}
	if over {
		panic(notClosed{fmt.Sprintf("%d %s %d overflows an int", a, op, b), pos})
	}
}

// closedEntry runs state s's entry, of machine kind d, by the interpreter: the distinct ends of every run, how many
// runs that took, or why the entry isn't proved so.
func (prog *Program) closedEntry(d *MachineDecl, s *StateDecl) (outs []closedOut, runs int, why string) {
	prog.compiled(proving)
	r := &run{prog: prog, test: &TestDecl{}, mode: proving, closed: &closedRun{calls: map[string][]closedOut{}, reads: newDeadVars(prog, d, proving)}}
	m := &machine{r: r, decl: d, state: s, vars: slices.Repeat([]Value{unknownV{}}, len(d.fields))}
	defer func() {
		switch rec := recover().(type) {
		case nil:
		case notClosed:
			outs, why = nil, fmt.Sprintf("%s: %s", rec.pos, rec.why)
		case *bugError:
			outs, why = nil, rec.msg
		default:
			panic(rec)
		}
	}()
	return m.ends(m.enters(s.Entry)), r.closed.runs, ""
}
