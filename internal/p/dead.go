package p

import "slices"

// Dead values: a machine's variable, or a local of a function it is in the middle of, is dead where no code reads it before
// writing it again, so states that differ only there have the same futures and count once.

// slotSet is a set of small numbers.
type slotSet []uint64

func (b slotSet) has(i int) bool { return b[i/64]&(1<<(i%64)) != 0 }
func (b slotSet) add(i int)      { b[i/64] |= 1 << (i % 64) }
func (b slotSet) drop(i int)     { b[i/64] &^= 1 << (i % 64) }
func (b slotSet) join(o slotSet) { // o may be shorter
	for i, w := range o {
		b[i] |= w
	}
}

// deadVars finds what is still read in one machine, going backward over the code each of its states may run. A set holds
// the machine's variables by slot, then, from a word of its own on, the locals of the function it is about.
type deadVars struct {
	prog     *Program
	mode     mode // of the code
	n        int  // the machine's variables
	words    int  // of a set, for them
	touches  map[*code][]touch
	readings []*reading // of every state, a caller before those it calls
	none     *StateDecl // see alone
	grew     bool
	cur      *reading // the one being looked at,
	need     slotSet  // and those of its instruction
	keep     slotSet
}

// reading is what a function's code reads when it runs in a state, by instruction.
type reading struct {
	in     *StateDecl
	code   *code
	called bool      // else a handler or entry of the state, which waits after it
	does   []touch   // by instruction
	need   []slotSet // what is read, from the instruction on, before it is written
	keep   []slotSet // the machine's variables that some way to the function's end leaves alone: read if its caller goes on to read them
}

// touch is what an instruction, or an argument of a call, reads and writes, as sets have it.
type touch struct {
	v     int  // what it writes: it reads nothing where that is dead, unless it stops; -1: nothing
	whole bool // all of v
	stops bool // it may do more than give values
	reads []int
	unset []int   // var statements'
	args  []touch // a call's
}

// readingOf names a reading of a state.
type readingOf struct {
	code   *code
	called bool
}

// markDead finds what each state still reads when it waits, and what its code reads from each instruction on.
func (prog *Program) markDead() {
	prog.compiled(checking)
	for _, m := range prog.Machines {
		l := newDeadVars(prog, m, checking)
		for _, s := range m.States {
			s.reads, s.readsIn, s.readings = make(slotSet, l.words), make(slotSet, l.words), map[readingOf]*reading{}
		}
		l.solveAll(func() {
			for _, s := range slices.Backward(m.States) {
				l.state(s)
			}
		})
	}
	// Init conditions and axioms read variables of specs when main's start entry ends, which no handler shows. Those of
	// machines hold their defaults then, as none but main has started.
	for _, e := range slices.Concat(prog.Proofs.Inits, prog.Proofs.Axioms) {
		inspectPure(e, func(e Expr) {
			if f, ok := e.(*FieldExpr); ok && f.Spec != nil {
				for _, s := range f.Spec.States {
					s.reads.add(f.Slot)
				}
			}
		})
	}
}

func newDeadVars(prog *Program, m *MachineDecl, as mode) *deadVars {
	return &deadVars{prog: prog, mode: as, n: len(m.fields), words: (len(m.fields) + 63) / 64, touches: map[*code][]touch{}}
}

// solveAll goes on until no reading grows, and first, called each time, nothing either.
func (l *deadVars) solveAll(first func()) {
	for l.grew = true; l.grew; {
		l.grew = false
		first()
		for _, w := range slices.Backward(l.readings) {
			l.solve(w)
		}
	}
}

// all adds every variable of the machine to b.
func (l *deadVars) all(b slotSet) {
	for i := range l.n {
		b.add(i)
	}
}

// alone is what c reads by itself, whatever the state, when what it leaves in the machine's variables is read.
func (l *deadVars) alone(c *code) *reading {
	if l.none == nil {
		l.none = &StateDecl{readings: map[readingOf]*reading{}}
	}
	w := l.none.readings[readingOf{c, true}]
	if w == nil {
		w = l.reading(l.none, c.f, true)
		l.solveAll(func() {})
	}
	return w
}

// forget clears the locals of fr that aren't read from where it is on.
func (l *deadVars) forget(fr *frame) {
	w := l.alone(fr.code)
	for i := range fr.locals {
		if !w.need[fr.pc].has(w.local(i)) {
			fr.locals[i] = nil
		}
	}
}

// state adds what s's code reads to s.reads and s.readsIn.
func (l *deadVars) state(s *StateDecl) {
	waits := slices.Clone(s.reads)
	for _, t := range s.transitions() {
		switch t.Kind {
		case Do:
			waits.join(l.after(s, t.Fun, false, s.reads))
		case Goto:
			waits.join(l.after(s, s.Exit, true, l.after(s, t.Fun, true, t.Target.readsIn)))
		case Defer, Ignore:
		}
	}
	entry := l.after(s, s.Entry, false, waits)
	if !slices.Equal(waits, s.reads) || !slices.Equal(entry, s.readsIn) {
		s.reads, s.readsIn, l.grew = waits, entry, true
	}
}

// after is the variables read from the start of f, called in s, on, given those read after it.
func (l *deadVars) after(s *StateDecl, f *FunDecl, called bool, then slotSet) slotSet {
	if f == nil {
		return then
	}
	then = slices.Clone(then)
	l.reading(s, f, called).back(0, then)
	return then
}

// back turns the variables read after the function into those read from instruction pc on.
func (w *reading) back(pc int, read slotSet) {
	for i := range read {
		read[i] = w.need[pc][i] | w.keep[pc][i]&read[i]
	}
}

// reading is f's in s, begun if it is new.
func (l *deadVars) reading(s *StateDecl, f *FunDecl, called bool) *reading {
	c := f.code[l.mode]
	k := readingOf{c, called}
	w := s.readings[k]
	if w == nil {
		n, size := len(c.ins), l.words+(c.locals+63)/64
		w = &reading{in: s, code: c, called: called, need: make([]slotSet, n), keep: make([]slotSet, n)}
		all := make(slotSet, n*(size+l.words))
		cut := func(n int) (b slotSet) {
			b, all = all[:n:n], all[n:]
			return b
		}
		for pc := range n {
			w.need[pc], w.keep[pc] = cut(size), cut(l.words)
		}
		s.readings[k], l.readings, l.grew = w, append(l.readings, w), true
	}
	return w
}

// solve goes backward over w's code until no loop in it gains anything.
func (l *deadVars) solve(w *reading) {
	l.cur, l.need, l.keep = w, resize(l.need, len(w.need[0])), resize(l.keep, l.words)
	if w.does == nil {
		w.does = l.touched()
	}
	for again := true; again; {
		again = false
		for pc := len(w.code.ins) - 1; pc >= 0; pc-- {
			clear(l.need)
			clear(l.keep)
			l.before(pc)
			if !slices.Equal(l.need, w.need[pc]) || !slices.Equal(l.keep, w.keep[pc]) {
				copy(w.need[pc], l.need)
				copy(w.keep[pc], l.keep)
				again, l.grew = true, true
			}
		}
	}
}

// local is where w's sets have the local in slot.
func (w *reading) local(slot int) int { return 64*len(w.keep[0]) + slot }

// before sets need and keep to what they are before instruction pc.
func (l *deadVars) before(pc int) {
	w := l.cur
	in := &w.code.ins[pc]
	then := func(pc int) {
		l.need.join(w.need[pc])
		l.keep.join(w.keep[pc])
	}
	switch in.op {
	case opJump, opEach:
		then(in.to)
	case opIf, opUnless:
		then(pc + 1)
		then(in.to)
	case opNext:
		then(in.to)
		l.sets(l.slot(in.stmt.(*ForeachStmt).Item))
		then(pc + 1)
		return // the collection was read at its start
	case opReceived:
		for f, at := range in.cases.at {
			need := slices.Clone(w.need[at])
			for _, p := range f.Params {
				need.drop(w.local(p.Slot))
			}
			l.need.join(need)
			l.keep.join(w.keep[at])
		}
	case opReturn:
		if w.called {
			l.all(l.keep)
		} else {
			l.need.join(w.in.reads)
		}
	case opGoto:
		if w.in == l.none {
			l.all(l.need)
			break
		}
		l.need.join(l.after(w.in, w.in.Exit, true, in.state.readsIn))
	case opRaise:
		l.need.join(w.in.reads)
	case opCall:
		then(pc + 1)
		l.gives(in.to)
		callee := l.reading(w.in, in.f, true)
		callee.back(0, l.need[:l.words])
		for i := range l.keep {
			l.keep[i] &= callee.keep[0][i]
		}
		for i, a := range w.does[pc].args {
			if a.stops || callee.need[0].has(callee.local(in.f.Params[i].Slot)) {
				l.read(a.reads)
			}
		}
		return
	case opMade:
		then(pc + 1)
		l.gives(in.to)
		return
	default:
		then(pc + 1)
	}
	l.does(&w.does[pc])
}

// gives is a call or new setting local to, unless it is -1.
func (l *deadVars) gives(to int) {
	if to >= 0 {
		l.need.drop(l.cur.local(to))
	}
}

// sets is a whole new value for the variable or local at i.
func (l *deadVars) sets(i int) {
	l.need.drop(i)
	if i < l.n {
		l.keep.drop(i)
	}
}

// slot is where a set has the variable or local e names; -1: e is something else.
func (l *deadVars) slot(e Expr) int {
	if x, ok := e.(*IdentExpr); ok {
		switch x.Kind {
		case MachineVar:
			return x.Slot
		case Local:
			return l.cur.local(x.Slot)
		case Unresolved, Constant, GlobalParam, Bound, SpecRef:
		}
	}
	return -1
}

// touched is what each instruction of the code looked at touches.
func (l *deadVars) touched() []touch {
	c := l.cur.code
	if ts := l.touches[c]; ts != nil {
		return ts
	}
	may := unset(l.cur.code.f) || l.mode == proving // a closed run takes the value of a local that isn't read
	ts := make([]touch, len(c.ins))
	for pc, in := range c.ins {
		t := &ts[pc]
		t.v = -1
		switch s := in.stmt.(type) {
		case nil:
		case *VarStmt:
			for _, i := range s.Slots {
				t.unset = append(t.unset, l.cur.local(i))
			}
		default:
			if in.op == opCall {
				for _, e := range s.(*ExprStmt).X.(*CallExpr).Args {
					t.args = append(t.args, touch{stops: mayStop(e, may), reads: l.slots(nil, e)})
				}
				break
			}
			t.v, t.whole = l.writes(s)
			for _, e := range evaluated(s, t.v, may) {
				t.stops, t.reads = t.stops || mayStop(e, may), l.slots(t.reads, e)
			}
		}
	}
	l.touches[c] = ts
	return ts
}

// does adds what t reads.
func (l *deadVars) does(t *touch) {
	for _, i := range t.unset {
		l.need.drop(i)
	}
	if v := t.v; v >= 0 {
		if !t.stops && !l.need.has(v) && (v >= l.n || !l.keep.has(v)) {
			return
		}
		if t.whole {
			l.sets(v)
		}
	}
	l.read(t.reads)
}

func (l *deadVars) read(slots []int) {
	for _, i := range slots {
		l.need.add(i)
	}
}

// slots adds where a set has what e reads to out.
func (l *deadVars) slots(out []int, e Expr) []int {
	inspect(e, func(e Expr) {
		if i := l.slot(e); i >= 0 && !slices.Contains(out, i) {
			out = append(out, i)
		}
	})
	return out
}

// evaluated is the expressions s evaluates itself whose variables matter: not v, which it writes, nor a text that only
// people read.
func evaluated(s Stmt, v int, unset bool) (out []Expr) {
	_, ops := operands(s)
	for _, o := range ops {
		if o.place && v >= 0 {
			out = append(out, indexes(*o.e)...)
		} else {
			out = append(out, *o.e)
		}
	}
	if s, ok := s.(*PrintStmt); ok && !mayStop(s.X, unset) {
		return nil
	}
	return out
}

// writes is the machine variable that s sets, or changes a part of, where no value the variable has makes that fail, or the
// local that it sets; -1: none. whole: it sets all of it.
func (l *deadVars) writes(s Stmt) (v int, whole bool) {
	var lhs Expr
	switch s := s.(type) {
	case *AssignStmt:
		lhs = s.LHS
		if v = l.slot(lhs); v >= 0 {
			return v, true
		}
		if x, ok := lhs.(*IndexExpr); ok && l.is(x.X, kMap) { // a new key is fine
			lhs = x.X
		}
	case *InsertStmt:
		lhs = s.Coll
		if end := l.is(lhs, kSeq) && appends(s); !end && !l.is(lhs, kSet) {
			return -1, false
		}
	case *RemoveStmt:
		if lhs = s.Coll; !l.is(lhs, kSet) && !l.is(lhs, kMap) {
			return -1, false
		}
	default:
		return -1, false
	}
	for {
		switch x := lhs.(type) {
		case *FieldExpr:
			lhs = x.X
		case *TupleIdxExpr:
			lhs = x.X
		case *IdentExpr:
			if x.Kind == MachineVar {
				return x.Slot, false
			}
			return -1, false
		default:
			return -1, false
		}
	}
}

func (l *deadVars) is(e Expr, k tyKind) bool {
	t := l.prog.tyIn(l.cur.code, e)
	return t != nil && t.kind == k
}

// appends says s is `x += (sizeof(x), v)`, x a variable.
func appends(s *InsertStmt) bool {
	x, ok := s.Coll.(*IdentExpr)
	n := sizeofCall(s.Key)
	if !ok || n == nil {
		return false
	}
	of, ok := n.Args[0].(*IdentExpr)
	return ok && of.Kind == x.Kind && of.Name == x.Name
}

// indexes are the expressions in l-value e's brackets.
func indexes(e Expr) []Expr {
	switch e := e.(type) {
	case *FieldExpr:
		return indexes(e.X)
	case *TupleIdxExpr:
		return indexes(e.X)
	case *IndexExpr:
		return append(indexes(e.X), e.Idx)
	}
	return nil
}

// mayStop says evaluating e may do more than give a value, for some values of the variables in it; unset: code may run
// before its var statements.
func mayStop(e Expr, unset bool) (stops bool) {
	inspect(e, func(e Expr) {
		switch e := e.(type) {
		case *LitExpr, *ThisExpr, *NondetExpr, *TupleExpr, *TupleIdxExpr, *UnaryExpr, *DefaultExpr:
		case *IdentExpr:
			stops = stops || e.Kind == Bound || e.Kind == SpecRef || e.Kind == Local && unset
		case *FieldExpr:
			stops = stops || e.Machine != nil || e.Spec != nil || e.Event != ""
		case *BinaryExpr:
			stops = stops || e.Op == "/" || e.Op == "%"
		case *CallExpr:
			builtin := e.Fun == nil && e.Pure == nil
			stops = stops || !builtin || !slices.Contains([]string{builtinSizeof, builtinKeys, builtinValues, builtinFormat}, e.Name)
		default:
			stops = true
		}
	})
	return stops
}

func isVar(s Stmt) bool {
	_, ok := s.(*VarStmt)
	return ok
}

// unset says that code of f, or of a receive's case, may run before a var statement of it, and then fails where it reads
// that local.
func unset(f *FunDecl) (found bool) {
	if f.Body == nil {
		return false
	}
	b := f.Body
	first := 0
	for first < len(b.Stmts) && isVar(b.Stmts[first]) {
		first++
	}
	for _, s := range b.Stmts[first:] {
		eachStmt(s, func(s Stmt) {
			switch s := s.(type) {
			case *VarStmt:
				found = true
			case *ReceiveStmt:
				for _, c := range s.Cases {
					found = found || unset(c.Fun)
				}
			}
		})
	}
	return found
}
