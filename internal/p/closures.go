package p

import (
	"fmt"
	"slices"
)

// Expressions as closures. None calls a function of the program: the compiler has taken those out.

// nested makes the closure of an expression in others with f. Closures nest as deep as the source does, so they go on on
// a new stack every hopEvery levels.
func nested[T any](c *compiler, f func() func(*machine, *frame) T) func(*machine, *frame) T {
	run := deeper(&c.nest, f)
	if (c.nest+1)%hopEvery != 0 {
		return run
	}
	return func(m *machine, fr *frame) T { return onNewStack(func() T { return run(m, fr) }) }
}

func (c *compiler) expr(e Expr) valueOf { return nested(c, func() valueOf { return c.expr1(e) }) }
func (c *compiler) cond(e Expr) holds   { return nested(c, func() holds { return c.cond1(e) }) }

// owned is e as a value to keep: those built fresh, and temporaries, which are read once, skip the copy.
func (c *compiler) owned(e Expr) valueOf {
	x := c.expr(e)
	if fresh(e) || c.temporary(e) {
		return x
	}
	return func(m *machine, fr *frame) Value { return Copy(x(m, fr)) }
}

// moved is owned for a returned value: a local dies there, so it moves out unshared.
func (c *compiler) moved(e Expr) valueOf {
	if id, ok := e.(*IdentExpr); ok && id.Kind == Local {
		return c.expr(e)
	}
	return c.owned(e)
}

func (c *compiler) exprs(es []Expr) []valueOf {
	xs := make([]valueOf, len(es))
	for i, e := range es {
		xs[i] = c.expr(e)
	}
	return xs
}

func (c *compiler) allOwned(es []Expr) []valueOf {
	xs := make([]valueOf, len(es))
	for i, e := range es {
		xs[i] = c.owned(e)
	}
	return xs
}

func (c *compiler) temporary(e Expr) bool {
	id, ok := e.(*IdentExpr)
	return ok && id.Kind == Local && id.Name == tempName
}

func (c *compiler) expr1(e Expr) valueOf {
	switch e := e.(type) {
	case *LitExpr:
		v := e.V
		return func(*machine, *frame) Value { return v }
	case *DefaultExpr:
		v := Copy(Default(e.T))
		return func(*machine, *frame) Value { return v }
	case *ThisExpr:
		return c.open(func(m *machine, _ *frame) Value { return m.self }, e.Pos, "it reads this")
	case *NondetExpr:
		return func(m *machine, _ *frame) Value { return m.nondet(e.Fair, e.Pos) }
	case *IdentExpr:
		return c.ident(e)
	case *TestExpr:
		if e.Machine != nil {
			x := c.expr(e.X)
			return func(m *machine, fr *frame) Value { return e.kindOf(x(m, fr)) }
		}
	case *TupleExpr:
		xs := c.allOwned(e.Elems)
		return func(m *machine, fr *frame) Value {
			t := newTuple(e.Names, len(xs))
			for i, x := range xs {
				t.Elems[i] = x(m, fr)
			}
			return t
		}
	case *FieldExpr:
		if e.Machine == nil && e.Spec == nil && e.Event == "" {
			return c.field(e)
		}
	case *TupleIdxExpr:
		x := c.expr(e.X)
		return func(m *machine, fr *frame) Value {
			t, i := m.element(e, x(m, fr))
			return t.Elems[i]
		}
	case *IndexExpr:
		x, idx := c.expr(e.X), c.expr(e.Idx)
		return func(m *machine, fr *frame) Value {
			v := x(m, fr)
			return m.lookup(e, v, idx(m, fr))
		}
	case *UnaryExpr:
		if e.Op == "!" {
			return truth(c.cond(e))
		}
		x := c.expr(e.X)
		if c.mode == proving {
			return func(m *machine, fr *frame) Value {
				v := x(m, fr)
				if i, ok := v.(IntV); ok && m.r.closed != nil {
					closedInt(e.Pos, "-", 0, i)
				}
				return m.negate(e, v)
			}
		}
		return func(m *machine, fr *frame) Value { return m.negate(e, x(m, fr)) }
	case *BinaryExpr:
		return c.binary(e)
	case *CallExpr:
		return c.call(e)
	case *CastExpr:
		x := c.expr(e.X)
		return func(m *machine, fr *frame) Value { return m.cast(x(m, fr), e) }
	}
	return c.proof(e)
}

func (c *compiler) ident(e *IdentExpr) valueOf {
	slot := e.Slot
	switch e.Kind {
	case Local:
		x := func(m *machine, fr *frame) Value {
			v := fr.locals[slot]
			if v == nil {
				m.fail(e.Pos, "%s used before its var statement", e.Name)
			}
			return v
		}
		if c.mode == checking {
			return x
		}
		return func(m *machine, fr *frame) Value {
			if rp := m.r.replay; rp != nil { // every read of a local passes here, which lazy choices rely on
				rp.settle(fr, slot, true)
			}
			return x(m, fr)
		}
	case MachineVar:
		if c.mode == checking {
			return func(m *machine, _ *frame) Value { return m.vars[slot] }
		}
		return func(m *machine, _ *frame) Value {
			if m.r.replay != nil {
				return m.r.replay.reads(m, slot)
			}
			v := m.vars[slot]
			if _, unknown := v.(unknownV); unknown {
				panic(notClosed{"it reads " + e.Name + " before writing it", e.Pos})
			}
			return v
		}
	case Constant:
		v := e.Const
		return func(*machine, *frame) Value { return v }
	case GlobalParam:
		return c.open(func(m *machine, _ *frame) Value { return m.r.test.Params[e.Param] }, e.Pos, "it reads a test parameter")
	case Bound:
		unbound := c.proof(e)
		return func(m *machine, fr *frame) Value {
			if v, ok := m.r.bound[e.Name]; ok {
				return v
			}
			return unbound(m, fr)
		}
	case Unresolved:
		return func(*machine, *frame) Value {
			panic(&bugError{msg: fmt.Sprintf("%s: internal error: %s was never resolved", e.Pos, e.Name), pos: e.Pos, internal: true})
		}
	case SpecRef:
	}
	return c.proof(e)
}

// open is x, which no closed handler reads: why says what it is.
func (c *compiler) open(x valueOf, at Pos, why string) valueOf {
	if c.mode == checking {
		return x
	}
	return func(m *machine, fr *frame) Value {
		m.unclosed(at, why)
		return x(m, fr)
	}
}

// field reads a tuple's field: at the index its type gives, and by name where a value says otherwise.
func (c *compiler) field(e *FieldExpr) valueOf {
	x, i := c.expr(e.X), 0
	if t := c.prog.tyIn(c.code, e.X); t != nil {
		i = max(i, slices.Index(t.names, e.Name))
	}
	return func(m *machine, fr *frame) Value {
		v := x(m, fr)
		if t, ok := v.(*TupleV); ok && i < len(t.Names) && t.Names[i] == e.Name {
			return t.Elems[i]
		}
		t, j := m.element(e, v)
		return t.Elems[j]
	}
}

func (c *compiler) call(e *CallExpr) valueOf {
	xs := c.exprs(e.Args)
	values := func(m *machine, fr *frame) []Value {
		args := make([]Value, len(xs))
		for i, x := range xs {
			args[i] = x(m, fr)
		}
		return args
	}
	switch {
	case e.Pure != nil:
		return func(m *machine, fr *frame) Value { return m.pure(e, values(m, fr)) }
	case e.Fun != nil && c.mode == checking:
		return func(m *machine, fr *frame) Value { return m.callForeign(e.Fun, values(m, fr)) }
	case e.Fun != nil:
		return func(m *machine, fr *frame) Value {
			values(m, fr) // which may choose or fail
			m.unclosed(e.Pos, "it calls a foreign function")
			if e.Fun.Ret == nil {
				return Null
			}
			return m.r.replay.saw(m.r.replay.choice(e.Pos))
		}
	case sizeofCall(e) != nil:
		x := xs[0]
		return func(m *machine, fr *frame) Value {
			v := x(m, fr)
			if s, ok := v.(StrV); ok {
				return IntV(len(s))
			}
			elems, ok := elemsOf(v)
			if !ok {
				m.fail(e.Pos, "bad arguments to %s", e.Name)
			}
			return IntV(len(elems))
		}
	}
	return func(m *machine, fr *frame) Value {
		n := m.push(fr, xs)
		v := m.builtin(e.Name, m.scratch[n:], e.Pos) // builtins keep no reference to their arguments
		m.pop(n)
		return v
	}
}

// push puts the values of xs on the scratch, from n on, until pop.
func (m *machine) push(fr *frame, xs []valueOf) (n int) {
	n = len(m.scratch)
	for _, x := range xs {
		v := x(m, fr) // a nested call pushes and pops above n first
		m.scratch = append(m.scratch, v)
	}
	return n
}

func (m *machine) pop(n int) {
	clear(m.scratch[n:])
	m.scratch = m.scratch[:n]
}

// ---- operators ----

// truth is a condition as a value.
func truth(b holds) valueOf {
	return func(m *machine, fr *frame) Value { return BoolV(b(m, fr)) }
}

func (c *compiler) cond1(e Expr) holds {
	switch e := e.(type) {
	case *UnaryExpr:
		if e.Op == "!" {
			b := c.cond(e.X)
			return func(m *machine, fr *frame) bool { return !b(m, fr) }
		}
	case *BinaryExpr:
		if b := c.test(e); b != nil {
			return b
		}
	}
	x := c.expr(e)
	return func(m *machine, fr *frame) bool {
		b, ok := x(m, fr).(BoolV)
		if !ok {
			m.fail(e.pos(), "condition is not a bool")
		}
		return bool(b)
	}
}

// test is an operator that gives a bool; nil for the others.
func (c *compiler) test(e *BinaryExpr) holds {
	switch e.Op {
	case "&&", "||":
		return c.junction(e)
	case opImplies: // of proofs, as is <==>
		x, y := c.cond(e.X), c.cond(e.Y)
		return func(m *machine, fr *frame) bool { return !x(m, fr) || y(m, fr) }
	case opIff:
		x, y := c.cond(e.X), c.cond(e.Y)
		return func(m *machine, fr *frame) bool { return x(m, fr) == y(m, fr) }
	case "==", "!=":
		x, y, same := c.expr(e.X), c.expr(e.Y), e.Op == "=="
		return func(m *machine, fr *frame) bool {
			a := x(m, fr)
			b := y(m, fr)
			if i, j, ok := ints(a, b); ok {
				return (i == j) == same
			}
			return Equal(a, b) == same
		}
	case "in":
		x := c.expr(e.X)
		if k := keysCall(e.Y); k != nil { // a lookup, not a scan of a keys seq
			y := c.expr(k.Args[0])
			return func(m *machine, fr *frame) bool {
				v := x(m, fr)
				return m.hasKey(k, y(m, fr), v)
			}
		}
		y := c.expr(e.Y)
		return func(m *machine, fr *frame) bool {
			v := x(m, fr)
			return bool(m.operate(e, v, y(m, fr)).(BoolV))
		}
	case "<", "<=", ">", ">=":
		x, y := c.expr(e.X), c.expr(e.Y)
		less, equal := e.Op[0] == '<', len(e.Op) == 2
		return func(m *machine, fr *frame) bool {
			a := x(m, fr)
			b := y(m, fr)
			if i, j, ok := ints(a, b); ok {
				return i == j && equal || i != j && (i < j) == less
			}
			return bool(m.operate(e, a, b).(BoolV))
		}
	}
	return nil
}

// junction is && or ||: the right side runs only if it matters.
func (c *compiler) junction(e *BinaryExpr) holds {
	x, y := c.cond(e.X), c.cond(e.Y)
	b := func(m *machine, fr *frame) bool { return x(m, fr) && y(m, fr) }
	if e.Op == "||" {
		b = func(m *machine, fr *frame) bool { return x(m, fr) || y(m, fr) }
	}
	fair, coins := flips(e)
	if !coins {
		return b
	}
	return func(m *machine, fr *frame) bool {
		if d := m.r.dfs; d != nil && d.reduce { // either result can come, and a pick each leaves copies of the same step
			return bool(m.nondet(fair, e.Pos))
		}
		return b(m, fr)
	}
}

func (c *compiler) binary(e *BinaryExpr) valueOf {
	if b := c.test(e); b != nil {
		return truth(b)
	}
	switch e.Op {
	case "+", "-", "*", "/", "%":
		x, y, op := c.expr(e.X), c.expr(e.Y), e.Op[0]
		if c.mode == proving {
			return func(m *machine, fr *frame) Value {
				a := x(m, fr)
				b := y(m, fr)
				if i, j, ok := ints(a, b); ok && m.r.closed != nil {
					closedInt(e.Pos, e.Op, i, j)
				}
				return m.operate(e, a, b)
			}
		}
		return func(m *machine, fr *frame) Value {
			a := x(m, fr)
			b := y(m, fr)
			if i, j, ok := ints(a, b); ok {
				switch op {
				case '+':
					return i + j
				case '-':
					return i - j
				}
			}
			return m.operate(e, a, b)
		}
	}
	panic(fmt.Sprintf("internal error: can't compile operator %s", e.Op))
}

func ints(a, b Value) (i, j IntV, ok bool) {
	if i, ok = a.(IntV); ok {
		j, ok = b.(IntV)
	}
	return i, j, ok
}

// ---- l-values ----

// store writes a value to l.
func (c *compiler) store(l Expr) setter {
	switch l := l.(type) {
	case *IdentExpr:
		slot := l.Slot
		switch {
		case l.Kind == Local && c.mode == proving:
			return func(m *machine, fr *frame, v Value) {
				fr.locals[slot] = v
				if rp := m.r.replay; rp != nil {
					rp.settle(fr, slot, false)
				}
			}
		case l.Kind == Local:
			return func(_ *machine, fr *frame, v Value) { fr.locals[slot] = v }
		case c.mode == proving:
			return func(m *machine, _ *frame, v Value) {
				m.vars[slot] = v
				if m.r.replay != nil {
					delete(m.r.replay.stale, varOf{m, slot})
				}
			}
		}
		return func(m *machine, _ *frame, v Value) { m.vars[slot] = v }
	case *IndexExpr:
		coll, idx := c.place(l.X), c.expr(l.Idx)
		return func(m *machine, fr *frame, v Value) {
			x := coll(m, fr)
			k := idx(m, fr)
			if mp, ok := x.(*MapV); ok {
				mp.Put(Copy(k), v) // a new key is fine here
				return
			}
			*m.slotIn(x, k, l) = v
		}
	}
	at := c.slot(l)
	return func(m *machine, fr *frame, v Value) { *at(m, fr) = v }
}

// place is l-value e's collection or tuple, which its variable or element alone holds: shared ones are cloned on the way.
func (c *compiler) place(e Expr) valueOf {
	return nested(c, func() valueOf {
		switch l := e.(type) {
		case *IdentExpr:
			if l.Kind != Local && l.Kind != MachineVar { // a param's or constant's clone is a temporary
				break
			}
			x, set := c.expr(l), c.store(l)
			return func(m *machine, fr *frame) Value {
				old := x(m, fr)
				v := mutable(old)
				if v != old {
					set(m, fr, v)
				}
				return v
			}
		case *FieldExpr, *TupleIdxExpr, *IndexExpr:
			at := c.slot(l)
			return func(m *machine, fr *frame) Value {
				p := at(m, fr)
				v := mutable(*p)
				*p = v
				return v
			}
		}
		x := c.expr(e)
		return func(m *machine, fr *frame) Value { return mutable(x(m, fr)) }
	})
}

// slot is where the tuple element or existing seq or map element e names is stored, its containers owned.
func (c *compiler) slot(e Expr) slotOf {
	var x Expr
	switch e := e.(type) {
	case *IndexExpr:
		coll, idx := c.place(e.X), c.expr(e.Idx)
		return func(m *machine, fr *frame) *Value {
			v := coll(m, fr)
			return m.slotIn(v, idx(m, fr), e)
		}
	case *FieldExpr:
		x = e.X
	case *TupleIdxExpr:
		x = e.X
	}
	t := c.place(x)
	return func(m *machine, fr *frame) *Value {
		v, i := m.element(e, t(m, fr))
		return &v.Elems[i]
	}
}
