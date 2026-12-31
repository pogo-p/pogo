package p

import (
	"slices"
	"strconv"
)

// A call that may wait, inside a larger expression, runs as a statement of its own: lowering takes it out to a
// temporary first, along with what the statement evaluates before it, so resuming after the call goes on with the
// next statement. The verifier takes out those that may wait in a receive, and what picks or calls where a statement
// changes a collection, as it reads the l-value more than once; the compiler every call and new.

// setTemp declares temporary t, of x's type, holding x.
type setTemp struct {
	t *IdentExpr
	x Expr
}

func (*setTemp) stmt()      {}
func (s *setTemp) pos() Pos { return s.t.Pos }

// waits says e is a call that may wait in a receive.
func (v *verifier) waits(e Expr) bool {
	c, ok := e.(*CallExpr)
	return ok && c.Fun != nil && c.Fun.Body != nil && len(v.modified(c.Fun.Body).takes) > 0
}

// waitsIn says some call in e may wait.
func (v *verifier) waitsIn(e Expr) bool {
	found := false
	inspect(e, func(e Expr) { found = found || v.waits(e) })
	return found
}

// picks says e calls a function or makes a choice: evaluated twice, it may give another value.
func picks(e Expr) bool {
	switch e := e.(type) {
	case *CallExpr:
		return e.Fun != nil || e.Pure == nil && e.Name == builtinChoose
	case *NondetExpr, *NewExpr:
		return true
	}
	return false
}

func picksIn(e Expr) bool {
	found := false
	inspect(e, func(e Expr) { found = found || picks(e) })
	return found
}

// settles says s changes a collection or tuple whose l-value picks, or one that a call in s may change first: its
// calls and choices have to be over by then.
func settles(s Stmt) bool {
	switch s := s.(type) {
	case *AssignStmt:
		return picksIn(s.LHS)
	case *InsertStmt:
		return picksIn(s.Coll) || callsAny(s.Key) || callsAny(s.Val)
	case *RemoveStmt:
		return picksIn(s.Coll) || callsAny(s.Key)
	}
	return false
}

// lowered is s with its calls that may wait, inside larger expressions, taken out; s itself when it has none.
func (v *verifier) lowered(s Stmt) Stmt {
	if l, ok := v.s.lowers[s]; ok {
		return l
	}
	l := v.lower(s)
	if v.s.lowers == nil {
		v.s.lowers = map[Stmt]Stmt{}
	}
	v.s.lowers[s] = l
	return l
}

func (v *verifier) lower(s Stmt) Stmt {
	c, ops := operands(s)
	alone, within := v.waits, v.waitsIn
	all := settles(s)
	if all {
		alone, within = picks, picksIn
	}
	need := all || slices.ContainsFunc(ops, func(o operand) bool {
		if call, ok := (*o.e).(*CallExpr); ok && o.whole && !slices.ContainsFunc(call.Args, v.waitsIn) {
			return false // the statement takes the call whole: resuming after it goes on with its use
		}
		return v.waitsIn(*o.e)
	})
	if !need {
		return s
	}
	l := &lowering{alone: alone, within: within, coins: all, typed: func(e, as Expr) { v.prog.tys[e] = v.prog.tys[as] },
		name: func(e Expr) *IdentExpr {
			v.s.temps++
			return &IdentExpr{Pos: e.pos(), Name: "~t" + strconv.Itoa(v.s.temps), Kind: Local}
		}}
	if w, ok := s.(*WhileStmt); ok { // the condition is tested at the top of each iteration
		cond := l.expr(w.Cond)
		stop := &IfStmt{Pos: w.Pos, Cond: l.not(cond), Then: &BreakStmt{Pos: w.Pos}}
		yes := &LitExpr{Pos: w.Pos, V: BoolV(true)}
		l.typed(yes, w.Cond)
		return &WhileStmt{Pos: w.Pos, Cond: yes, Body: &Block{Pos: w.Pos, Stmts: append(l.out, stop, w.Body)}}
	}
	l.operands(ops)
	return &Block{Pos: s.pos(), Stmts: append(l.out, c)}
}

// operand is an expression a statement evaluates itself: an l-value's (place) only its indexes; whole when the
// statement takes a call there as it is.
type operand struct {
	e            *Expr
	place, whole bool
}

// operands is a shallow copy of s, and the expressions it evaluates itself (not those of the statements in it), in
// the order it evaluates them.
func operands(s Stmt) (Stmt, []operand) {
	switch s := s.(type) {
	case *AssignStmt:
		c := *s
		return &c, []operand{{e: &c.RHS, whole: true}, {e: &c.LHS, place: true}}
	case *InsertStmt:
		c := *s
		return &c, []operand{{e: &c.Key}, {e: &c.Val}, {e: &c.Coll, place: true}}
	case *RemoveStmt:
		c := *s
		return &c, []operand{{e: &c.Key}, {e: &c.Coll, place: true}}
	case *IfStmt:
		c := *s
		return &c, []operand{{e: &c.Cond}}
	case *WhileStmt:
		c := *s
		return &c, []operand{{e: &c.Cond}}
	case *ForeachStmt:
		c := *s
		return &c, []operand{{e: &c.Coll}}
	case *ReturnStmt:
		c := *s
		return &c, []operand{{e: &c.X, whole: true}}
	case *AssertStmt:
		c := *s
		return &c, []operand{{e: &c.Cond}}
	case *AssumeStmt:
		c := *s
		return &c, []operand{{e: &c.Cond}}
	case *PrintStmt:
		c := *s
		return &c, []operand{{e: &c.X}}
	case *ExprStmt:
		c := *s
		return &c, []operand{{e: &c.X, whole: true}}
	case *SendStmt:
		c := *s
		return &c, []operand{{e: &c.Target}, {e: &c.Event}, {e: &c.Payload}}
	case *AnnounceStmt:
		c := *s
		return &c, []operand{{e: &c.Event}, {e: &c.Payload}}
	case *RaiseStmt:
		c := *s
		return &c, []operand{{e: &c.Event}, {e: &c.Payload}}
	case *GotoStmt:
		c := *s
		return &c, []operand{{e: &c.Payload}}
	case *tailCall:
		c := *s.CallExpr
		c.Args = slices.Clone(c.Args)
		ops := make([]operand, len(c.Args))
		for i := range c.Args {
			ops[i] = operand{e: &c.Args[i]}
		}
		return &tailCall{&c}, ops
	}
	return s, nil
}

// lowering collects the statements that go before the one lowered.
type lowering struct {
	alone  func(Expr) bool             // the expression itself is taken out
	within func(Expr) bool             // one in it is
	typed  func(e, as Expr)            // gives a new expression the type of another
	name   func(holds Expr) *IdentExpr // a new temporary
	coins  bool                        // $ is kept too: the order of choices matters
	out    []Stmt
}

// slots lowers expressions evaluated in this order: those before the last that calls what may wait are kept as
// they are then.
func (l *lowering) slots(ks []*Expr) {
	last := -1
	for i, k := range ks {
		if l.within(*k) {
			last = i
		}
	}
	for i := range last {
		*ks[i] = l.freeze(l.expr(*ks[i]))
	}
	if last >= 0 {
		*ks[last] = l.expr(*ks[last])
	}
}

// operands lowers a statement's own expressions.
func (l *lowering) operands(ops []operand) {
	if len(ops) == 1 && ops[0].whole {
		if call, ok := (*ops[0].e).(*CallExpr); ok { // stays whole: without a result, it has no value for a temporary
			c, args := l.shallow(call)
			l.slots(args)
			*ops[0].e = c
			return
		}
	}
	var ks []*Expr
	for _, o := range ops {
		if o.place {
			ks = append(ks, l.place(o.e)...)
		} else {
			ks = append(ks, o.e)
		}
	}
	l.slots(ks)
}

// place is the expressions an l-value evaluates, its indexes, outermost first; it copies the l-value to change them.
func (l *lowering) place(lv *Expr) []*Expr {
	switch e := (*lv).(type) {
	case *FieldExpr:
		c := *e
		l.typed(&c, e)
		*lv = &c
		return l.place(&c.X)
	case *TupleIdxExpr:
		c := *e
		l.typed(&c, e)
		*lv = &c
		return l.place(&c.X)
	case *IndexExpr:
		c := *e
		l.typed(&c, e)
		*lv = &c
		return append(l.place(&c.X), &c.Idx)
	}
	return nil
}

// expr is e with its calls that may wait taken out to temporaries, in evaluation order.
func (l *lowering) expr(e Expr) Expr {
	if e == nil || !l.within(e) {
		return e
	}
	if b, ok := e.(*BinaryExpr); ok && (b.Op == "&&" || b.Op == "||") && l.within(b.Y) { // Y runs only if needed
		t := l.temp(l.expr(b.X))
		y := *l
		y.out = nil
		rhs := y.expr(b.Y)
		y.out = append(y.out, &AssignStmt{Pos: b.Pos, LHS: t, RHS: rhs})
		var cond Expr = t
		if b.Op == "||" {
			cond = l.not(t)
		}
		l.out = append(l.out, &IfStmt{Pos: b.Pos, Cond: cond, Then: &Block{Pos: b.Pos, Stmts: y.out}})
		return t
	}
	c, ks := l.shallow(e)
	l.slots(ks)
	if l.alone(c) {
		return l.temp(c)
	}
	return c
}

// shallow is a copy of e, and its operands in evaluation order.
func (l *lowering) shallow(e Expr) (Expr, []*Expr) {
	var c Expr
	var ks []*Expr
	switch e := e.(type) {
	case *TupleExpr:
		x := *e
		x.Elems = slices.Clone(e.Elems)
		for i := range x.Elems {
			ks = append(ks, &x.Elems[i])
		}
		c = &x
	case *FieldExpr:
		x := *e
		c, ks = &x, []*Expr{&x.X}
	case *TupleIdxExpr:
		x := *e
		c, ks = &x, []*Expr{&x.X}
	case *IndexExpr:
		x := *e
		c, ks = &x, []*Expr{&x.X, &x.Idx}
	case *UnaryExpr:
		x := *e
		c, ks = &x, []*Expr{&x.X}
	case *BinaryExpr:
		x := *e
		c, ks = &x, []*Expr{&x.X, &x.Y}
	case *CallExpr:
		x := *e
		x.Args = slices.Clone(e.Args)
		for i := range x.Args {
			ks = append(ks, &x.Args[i])
		}
		c = &x
	case *CastExpr:
		x := *e
		c, ks = &x, []*Expr{&x.X}
	case *TestExpr:
		x := *e
		c, ks = &x, []*Expr{&x.X}
	case *NewExpr:
		x := *e
		c, ks = &x, []*Expr{&x.Payload}
	default:
		return e, nil
	}
	l.typed(c, e)
	return c, ks
}

// freeze is e's value now: a temporary, unless nothing a call does changes it.
func (l *lowering) freeze(e Expr) Expr {
	switch e := e.(type) {
	case nil, *LitExpr, *ThisExpr, *DefaultExpr:
		return e
	case *NondetExpr:
		if !l.coins {
			return e
		}
	case *IdentExpr:
		if e.Kind != MachineVar { // a local is the caller's own; the rest are constants
			return e
		}
	}
	return l.temp(e)
}

// temp is a new temporary holding e.
func (l *lowering) temp(e Expr) *IdentExpr {
	t := l.name(e)
	l.typed(t, e)
	l.out = append(l.out, &setTemp{t: t, x: e})
	return t
}

func (l *lowering) not(e Expr) Expr {
	n := &UnaryExpr{Pos: e.pos(), Op: "!", X: e}
	l.typed(n, e)
	return n
}
