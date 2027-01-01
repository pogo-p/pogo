package p

import (
	"maps"
	"slices"
	"strconv"
	"strings"
)

// Primitive type names the interpreter tests for.
const (
	typeInt     = "int"
	typeBool    = "bool"
	typeFloat   = "float"
	typeString  = "string"
	typeMachine = "machine"
	typeEvent   = "event"
)

type resolver struct {
	prog    *Program
	m       *MachineDecl       // nil inside global functions
	f       *FunDecl           // whose body it is, nil outside
	scope   map[string]slotted // the locals, by name
	slots   int                // slots used so far in the outermost function
	aliases map[string]int     // 0 unvisited, 1 resolving, 2 done (cycle detection)
	bound   map[string]int     // quantified variables and pure parameters in scope, by name: how many deep
	depth   int
	proof   bool         // resolving proofs, not code
	each    *ForeachStmt // the foreach whose invariants are being resolved: `visited` and old(x) are theirs
}

// resolve checks every name and fills in the AST's resolved fields.
func (prog *Program) resolve() (err error) {
	defer catch(&err)
	rs := &resolver{prog: prog, aliases: map[string]int{}, bound: map[string]int{}}
	for _, n := range slices.Sorted(maps.Keys(prog.Types)) { // errors in a stable order
		t := prog.Types[n]
		rs.try(t, func() { rs.alias(n, t.pos()) })
	}
	for _, n := range slices.Sorted(maps.Keys(prog.Events)) {
		if ev := prog.Events[n]; ev.Payload != nil {
			rs.tryType(ev.Payload)
		}
	}
	for _, n := range slices.Sorted(maps.Keys(prog.Interfaces)) {
		if d := prog.Interfaces[n]; d.Payload != nil {
			rs.tryType(d.Payload)
		}
	}
	for _, n := range slices.Sorted(maps.Keys(prog.Params)) {
		rs.tryType(prog.Params[n].Type)
	}
	for _, n := range slices.Sorted(maps.Keys(prog.Funs)) {
		rs.fun(prog.Funs[n], nil, nil)
	}
	for _, m := range prog.Machines {
		rs.machine(m)
	}
	if prog.tol == nil { // nothing of a program with errors runs
		prog.numberParts()
		for _, m := range prog.Machines {
			for _, v := range m.Vars {
				m.defaults = append(m.defaults, slices.Repeat([]Value{Copy(Default(v.Type))}, len(v.Names))...)
			}
		}
	}
	rs.proofs()
	seen := map[string]bool{}
	for _, t := range prog.Tests {
		rs.try(t, func() { rs.test(t) })
		if seen[t.Name] {
			prog.note(errAt(t.Pos, "test %s declared twice", t.Name))
		}
		seen[t.Name] = true
		if t.Param != nil { // a repeated value would name two expansions alike
			for _, d := range t.Param.Domain {
				names := map[string]bool{}
				for _, v := range d.Values {
					if names[mangle(v)] {
						prog.note(errAt(t.Pos, "test %s: %s lists %s twice", t.Name, d.Name, v))
					}
					names[mangle(v)] = true
				}
			}
		}
	}
	for _, t := range prog.Tests { // expanded names are T___..., so no other test may take that prefix
		for _, pt := range prog.Tests {
			if pt.Param != nil && pt != t && strings.HasPrefix(t.Name, pt.Name+"___") {
				prog.note(errAt(t.Pos, "test %s may clash with the expansions of parameterised test %s", t.Name, pt.Name))
			}
		}
	}
	if main := prog.MachineByID["Main"]; len(prog.Tests) == 0 && main != nil && !main.Spec {
		prog.dflt = &TestDecl{Name: "Main", Main: "Main"}
		for _, m := range prog.Machines {
			if m.Spec && !m.Scenario {
				prog.dflt.Asserts = append(prog.dflt.Asserts, m.Name)
			}
		}
		rs.try(prog.dflt, func() { rs.test(prog.dflt) })
	}
	return nil
}

// try is prog.try, with the scopes as they were after an error.
func (rs *resolver) try(n Node, f func()) {
	saved := *rs
	if !rs.prog.try(n, f) {
		*rs = saved
	}
}

func (rs *resolver) tryType(t Type) { rs.try(t, func() { rs.typ(t) }) }

func (rs *resolver) tryExpr(e Expr) { rs.try(e, func() { rs.expr(e) }) }

func (rs *resolver) alias(name string, pos Pos) Type {
	t := rs.prog.Types[name]
	switch rs.aliases[name] {
	case 1:
		panic(errAt(pos, "type %s refers to itself", name))
	case 0:
		rs.aliases[name] = 1
		defer func() { rs.aliases[name] = 2 }()
		rs.typ(t)
	}
	return t
}

func (rs *resolver) typ(t Type) {
	switch t := t.(type) {
	case *NamedType:
		switch {
		case primTypes[t.Name] != nil:
		case rs.prog.Enums[t.Name] != nil:
			t.Enum = rs.prog.Enums[t.Name]
		case rs.prog.Types[t.Name] != nil:
			t.Alias = rs.alias(t.Name, t.Pos)
		case rs.prog.MachineByID[t.Name] != nil:
		case rs.prog.Events[t.Name] != nil: // proofs quantify over one event's labels: (e: eVote)
		case rs.prog.Interfaces[t.Name] != nil:
			t.Iface = rs.prog.Interfaces[t.Name]
		default:
			panic(errAt(t.Pos, "unknown type %s", t.Name))
		}
	case *SeqType:
		rs.typ(t.Elem)
	case *SetType:
		rs.typ(t.Elem)
	case *MapType:
		rs.typ(t.Key)
		rs.typ(t.Val)
	case *TupleType:
		for _, e := range t.Elems {
			rs.typ(e)
		}
	}
}

func (rs *resolver) event(name string, pos Pos) {
	if rs.prog.Events[name] == nil {
		rs.prog.note(errAt(pos, "unknown event %s", name))
	}
}

func (rs *resolver) machine(m *MachineDecl) {
	if m.Start == nil {
		rs.prog.note(errAt(m.Pos, "machine %s has no start state", m.Name))
	}
	for i, e := range m.Observes {
		rs.event(e, m.ObservesAt[i])
	}
	for _, v := range m.Vars {
		rs.tryType(v.Type)
	}
	for _, n := range slices.Sorted(maps.Keys(m.Funs)) {
		rs.fun(m.Funs[n], m, nil)
	}
	done := map[*Trans]bool{} // `on e1, e2 do ...` shares one Trans
	for _, s := range m.States {
		if (s.Hot || s.Cold) && !m.Spec {
			rs.prog.note(errAt(s.Pos, "hot and cold states belong in spec monitors"))
		}
		rs.try(s.Entry, func() { s.Entry = rs.handler(s.Entry, m) })
		rs.try(s.Exit, func() { s.Exit = rs.handler(s.Exit, m) })
		if t := s.On[nullEvent]; t != nil { // not a queued event: the state's move when none can be taken
			if t.Kind != Do && t.Kind != Goto {
				rs.prog.note(errAt(t.Pos, "null can only have an on-do or on-goto handler"))
			}
			s.Null = t
			delete(s.On, nullEvent)
		}
		for _, e := range slices.Sorted(maps.Keys(s.On)) {
			rs.event(e, s.OnAt[e])
		}
		for _, t := range s.transitions() {
			if done[t] {
				continue
			}
			done[t] = true
			if t.Kind == Goto {
				if t.Target = m.StateByName[t.Goto]; t.Target == nil {
					rs.prog.note(errAt(t.GotoAt, "unknown state %s in machine %s", t.Goto, m.Name))
				}
				m.reentered = m.reentered || t.Target != nil && t.Target == m.Start
			}
			rs.try(t.Fun, func() { t.Fun = rs.handler(t.Fun, m) })
		}
	}
}

// handler resolves an inline handler, or swaps a named one (parsed with no body) for its declaration.
func (rs *resolver) handler(f *FunDecl, m *MachineDecl) *FunDecl {
	if f == nil {
		return nil
	}
	if f.Body != nil {
		rs.fun(f, m, nil)
	} else {
		f = rs.lookupFun(f.Name, f.Pos, m)
	}
	if len(f.Params) > 1 {
		panic(errAt(f.Pos, "a handler takes at most one parameter (the event's payload)"))
	}
	if f.Foreign != "" {
		f = f.called()
		rs.fun(f, m, nil)
	}
	return f
}

// called is a handler with a body, which calls foreign function f.
func (f *FunDecl) called() *FunDecl {
	call := &CallExpr{Pos: f.Pos, Name: f.Name}
	for _, p := range f.Params {
		call.Args = append(call.Args, &IdentExpr{Pos: f.Pos, Name: p.Name})
	}
	return &FunDecl{Pos: f.Pos, End: f.End, Name: f.Name, Params: slices.Clone(f.Params),
		Body: &Block{Pos: f.Pos, Stmts: []Stmt{&ExprStmt{Pos: f.Pos, X: call}}}}
}

// lookupFun finds a machine function, then a global one.
func (rs *resolver) lookupFun(name string, pos Pos, m *MachineDecl) *FunDecl {
	if m != nil && m.Funs[name] != nil {
		return m.Funs[name]
	}
	if f := rs.prog.Funs[name]; f != nil {
		return f
	}
	panic(errAt(pos, "unknown function %s", name))
}

// slotted is a local's frame slot, and for a receive case's with the name of one around it, a name of its own.
type slotted struct {
	slot int
	as   string
}

// fun resolves a body; outer is the enclosing scope for receive cases, which share their function's frame.
func (rs *resolver) fun(f *FunDecl, m *MachineDecl, outer map[string]slotted) {
	saved, savedM, savedF := rs.scope, rs.m, rs.f
	rs.m, rs.f = m, f
	if outer == nil {
		rs.slots = 0
	}
	rs.scope = maps.Clone(outer)
	if rs.scope == nil {
		rs.scope = map[string]slotted{}
	}
	own := map[string]bool{}
	slot := func(name string) (int, string) {
		if !own[name] {
			own[name] = true
			l := slotted{slot: rs.slots}
			if _, shadows := outer[name]; shadows {
				l.as = name + "'" + strconv.Itoa(l.slot)
			}
			rs.scope[name] = l
			rs.slots++
		}
		l := rs.scope[name]
		return l.slot, l.as
	}
	for i := range f.Params {
		rs.tryType(f.Params[i].Type)
		f.Params[i].Slot, f.Params[i].as = slot(f.Params[i].Name)
	}
	if f.Ret != nil {
		rs.tryType(f.Ret)
	}
	if f.Body != nil { // foreign functions have none
		eachVar(f.Body, func(v *VarStmt) {
			v.Slots, v.as = make([]int, len(v.Names)), make([]string, len(v.Names))
			for i, n := range v.Names {
				v.Slots[i], v.as[i] = slot(n)
			}
		})
		rs.stmt(f.Body)
	}
	if f.RetName != "" {
		slot(f.RetName)
	}
	for _, e := range slices.Concat(f.Requires, f.Ensures) {
		rs.tryExpr(e)
	}
	if outer == nil {
		f.Locals = rs.slots
	}
	rs.scope, rs.m, rs.f = saved, savedM, savedF
}

// eachVar calls f with every var declaration in a body: P declares locals for the whole function.
func eachVar(s Stmt, f func(*VarStmt)) {
	eachStmt(s, func(s Stmt) {
		if v, ok := s.(*VarStmt); ok {
			f(v)
		}
	})
}

// eachStmt calls f on s and every statement nested in it, but not in a receive's cases.
func eachStmt(s Stmt, f func(Stmt)) {
	var depth int
	var walk func(Stmt)
	walk = func(s Stmt) {
		deep(&depth, func() {
			f(s)
			switch s := s.(type) {
			case *Block:
				for _, x := range s.Stmts {
					walk(x)
				}
			case *IfStmt:
				walk(s.Then)
				if s.Else != nil {
					walk(s.Else)
				}
			case *WhileStmt:
				walk(s.Body)
			case *ForeachStmt:
				walk(s.Body)
			}
		})
	}
	walk(s)
}

func (rs *resolver) inSpec() bool { return rs.m != nil && rs.m.Spec }

func (rs *resolver) stmt(s Stmt) {
	rs.try(s, func() { deep(&rs.depth, func() { rs.stmtAt(s) }) })
}

func (rs *resolver) stmtAt(s Stmt) {
	switch s := s.(type) {
	case *Block:
		for _, x := range s.Stmts {
			rs.stmt(x)
		}
	case *VarStmt:
		rs.typ(s.Type)
	case *AssignStmt:
		rs.lvalue(s.LHS)
		rs.expr(s.RHS)
	case *InsertStmt:
		rs.lvalue(s.Coll)
		rs.expr(s.Key)
		if s.Val != nil {
			rs.expr(s.Val)
		}
	case *RemoveStmt:
		rs.lvalue(s.Coll)
		rs.expr(s.Key)
	case *IfStmt:
		rs.tryExpr(s.Cond)
		rs.stmt(s.Then)
		if s.Else != nil {
			rs.stmt(s.Else)
		}
	case *WhileStmt:
		rs.tryExpr(s.Cond)
		rs.stmt(s.Body)
	case *ForeachStmt:
		rs.try(s.Coll, func() { rs.lvalue(s.Item); rs.expr(s.Coll) })
		rs.each = s
		for _, inv := range s.Invariants {
			rs.tryExpr(inv)
		}
		rs.each = nil
		rs.stmt(s.Body)
	case *AssumeStmt:
		rs.exprs(s.Cond, s.Msg)
	case *ReturnStmt:
		if s.X != nil {
			rs.expr(s.X)
		}
	case *AssertStmt:
		rs.expr(s.Cond)
		if s.Msg != nil {
			rs.expr(s.Msg)
		}
	case *PrintStmt:
		rs.expr(s.X)
	case *SendStmt:
		if rs.inSpec() {
			panic(errAt(s.Pos, "a spec can't send"))
		}
		rs.expr(s.Target)
		rs.exprs(s.Event, s.Payload)
	case *AnnounceStmt:
		if rs.inSpec() {
			panic(errAt(s.Pos, "a spec can't announce"))
		}
		rs.exprs(s.Event, s.Payload)
	case *RaiseStmt:
		rs.exprs(s.Event, s.Payload)
	case *GotoStmt:
		if rs.m == nil {
			panic(errAt(s.Pos, "goto outside a machine"))
		}
		if s.Target = rs.m.StateByName[s.State]; s.Target == nil {
			panic(errAt(s.StateAt, "unknown state %s in machine %s", s.State, rs.m.Name))
		}
		rs.m.reentered = rs.m.reentered || s.Target == rs.m.Start
		rs.exprs(s.Payload)
	case *ExprStmt:
		rs.expr(s.X)
	case *ReceiveStmt:
		if rs.inSpec() { // a global function's receive runs in the machine that calls it
			panic(errAt(s.Pos, "a spec can't receive"))
		}
		for _, c := range s.Cases {
			for i, e := range c.Events {
				if e != nullEvent { // legal, but nothing queues null, so the case never matches
					rs.event(e, c.At[i])
				}
			}
			if c.Fun.Body == nil {
				rs.prog.note(errAt(s.Pos, "a receive case needs a body"))
				c.Fun.Body = &Block{Pos: s.Pos}
			}
			rs.fun(c.Fun, rs.m, rs.scope)
		}
	case *BreakStmt, *ContinueStmt:
	}
}

// isLocal fills in e's slot when e names a local.
func (rs *resolver) isLocal(e *IdentExpr) bool {
	l, ok := rs.scope[e.Name]
	e.Slot, e.as = l.slot, l.as
	return ok
}

// isVar fills in e's slot when e names a variable of the machine.
func (rs *resolver) isVar(e *IdentExpr) bool {
	if rs.m == nil {
		return false
	}
	e.Slot = slices.Index(rs.m.fields, e.Name)
	return e.Slot >= 0
}

func (rs *resolver) exprs(es ...Expr) {
	for _, e := range es {
		if e != nil {
			rs.expr(e)
		}
	}
}

func (rs *resolver) lvalue(e Expr) {
	deep(&rs.depth, func() { rs.lvalueAt(e) })
}

func (rs *resolver) lvalueAt(e Expr) {
	switch e := e.(type) {
	case *IdentExpr:
		rs.expr(e)
		if e.Kind == Constant || e.Kind == GlobalParam { // a param is one value shared by every schedule and worker
			panic(errAt(e.Pos, "can't assign to %s", e.Name))
		}
	case *FieldExpr:
		rs.lvalue(e.X)
	case *TupleIdxExpr:
		rs.lvalue(e.X)
	case *IndexExpr:
		rs.lvalue(e.X)
		rs.expr(e.Idx)
	default:
		panic(errAt(e.pos(), "can't assign to this expression"))
	}
}

func (rs *resolver) expr(e Expr) {
	deep(&rs.depth, func() { rs.exprAt(e) })
}

func (rs *resolver) exprAt(e Expr) {
	switch e := e.(type) {
	case *IdentExpr:
		switch {
		case rs.bound[e.Name] > 0:
			e.Kind = Bound
		case rs.isLocal(e):
			e.Kind = Local
		case rs.isVar(e):
			e.Kind = MachineVar
		case rs.prog.Params[e.Name] != nil:
			e.Kind, e.Param = GlobalParam, rs.prog.Params[e.Name].Index
		case rs.prog.EnumElem[e.Name] != nil:
			en := rs.prog.EnumElem[e.Name]
			e.Kind, e.Const = Constant, EnumV{Enum: en, I: slices.Index(en.Elems, e.Name)}
		case rs.prog.Events[e.Name] != nil:
			e.Kind, e.Const = Constant, EventV(e.Name)
		case rs.prog.MachineByID[e.Name] != nil && rs.prog.MachineByID[e.Name].Spec:
			e.Kind = SpecRef
		case rs.each != nil && e.Name == loopVisited: // only where no variable has the name; the loop binds it
			e.Kind = Bound
		default:
			rs.prog.note(errAt(e.Pos, "unknown name %s", e.Name))
		}
	case *ThisExpr:
		if rs.inSpec() {
			panic(errAt(e.Pos, "a spec has no this"))
		}
	case *TupleExpr:
		rs.exprs(e.Elems...)
	case *FieldExpr:
		rs.expr(e.X)
	case *TupleIdxExpr:
		rs.expr(e.X)
	case *IndexExpr:
		rs.expr(e.X)
		rs.expr(e.Idx)
	case *UnaryExpr:
		rs.expr(e.X)
	case *BinaryExpr:
		rs.expr(e.X)
		rs.expr(e.Y)
	case *CallExpr:
		rs.exprs(e.Args...)
		pure := rs.prog.Proofs.Pures[e.Name]
		fun := rs.prog.Funs[e.Name] != nil || rs.m != nil && rs.m.Funs[e.Name] != nil
		switch {
		case builtins[e.Name]:
		case pure != nil && !fun:
			e.Pure = pure
			if !rs.proof {
				if rs.prog.codePures == nil {
					rs.prog.codePures = map[*PureDecl]bool{}
				}
				rs.prog.codePures[pure] = true
			}
			if len(e.Args) != len(pure.Params) {
				panic(errAt(e.Pos, "%s takes %d arguments, got %d", e.Name, len(pure.Params), len(e.Args)))
			}
		case rs.each != nil && e.Name == loopOld && len(e.Args) == 1 && !fun: // only where no function has the name
			e.Old, rs.each.UsesOld = true, true
		default:
			e.Fun = rs.lookupFun(e.Name, e.Pos, rs.m)
			if rs.f != nil {
				rs.f.calls = append(rs.f.calls, e.Fun)
			}
		}
		if e.Fun != nil && len(e.Args) != len(e.Fun.Params) {
			panic(errAt(e.Pos, "%s takes %d arguments, got %d", e.Name, len(e.Fun.Params), len(e.Args)))
		}
	case *QuantExpr:
		rs.quantified(e.Bound, func() { rs.expr(e.Body) })
	case *TestExpr:
		rs.expr(e.X)
	case *TargetsExpr:
		rs.exprs(e.X, e.Target)
	case *FlyingExpr:
		rs.expr(e.X)
	case *StartedExpr:
		rs.prog.started = true
		rs.expr(e.X)
	case *WaitingExpr:
		rs.expr(e.X)
	case *BeforeExpr:
		rs.prog.ordered = true
		rs.exprs(e.X, e.Y)
	case *NewExpr:
		if rs.inSpec() {
			panic(errAt(e.Pos, "a spec can't create machines"))
		}
		e.M, e.Iface = rs.prog.MachineByID[e.Machine], rs.prog.Interfaces[e.Machine]
		if (e.M == nil || e.M.Spec) && e.Iface == nil {
			panic(errAt(e.NameAt, "unknown machine or interface %s", e.Machine))
		}
		if rs.f != nil {
			rs.f.news = append(rs.f.news, e)
		}
		rs.exprs(e.Payload)
	case *DefaultExpr:
		rs.typ(e.T)
	case *CastExpr:
		rs.expr(e.X)
		rs.typ(e.T)
	case *LitExpr, *NondetExpr:
	}
}

// quantified runs f with bound's names in scope as quantified variables.
func (rs *resolver) quantified(bound []Param, f func()) {
	for _, b := range bound {
		rs.typ(b.Type)
		rs.bound[b.Name]++
		defer func() { rs.bound[b.Name]-- }()
	}
	f()
}

// proofs resolves the proof language: pure functions, invariants, axioms, init conditions and prove commands.
func (rs *resolver) proofs() {
	rs.proof = true
	defer func() { rs.proof = false }()
	pr := &rs.prog.Proofs
	rs.m, rs.scope = nil, map[string]slotted{}
	for _, n := range slices.Sorted(maps.Keys(pr.Pures)) {
		d := pr.Pures[n]
		rs.tryType(d.Ret)
		if d.Body != nil {
			rs.try(d.Body, func() { rs.quantified(d.Params, func() { rs.expr(d.Body) }) })
		} else {
			for _, p := range d.Params {
				rs.tryType(p.Type)
			}
		}
	}
	for _, inv := range pr.Invariants {
		for _, e := range inv.reads() {
			if ms := inv.Measure; ms != nil && e == Expr(ms.Spec) {
				if m := rs.prog.MachineByID[ms.Spec.Name]; m == nil || !m.Spec {
					rs.prog.note(errAt(ms.Spec.Pos, "%s is not a spec", ms.Spec.Name))
					continue
				}
			}
			rs.tryExpr(e)
		}
	}
	for _, e := range slices.Concat(pr.Axioms, pr.Inits) {
		rs.tryExpr(e)
	}
	for _, b := range pr.Blocks {
		for _, c := range b.Cmds {
			rs.try(c, func() { rs.prove(c) })
		}
	}
	rs.acyclic()
}

// prove resolves a command's goals and premises to invariants: names of invariants or groups, or expressions.
func (rs *resolver) prove(c *ProveCmd) {
	pr := &rs.prog.Proofs
	invs := func(es []Expr) []*Invariant {
		var out []*Invariant
		for _, e := range es {
			if id, ok := e.(*IdentExpr); ok {
				if inv := pr.InvByName[id.Name]; inv != nil {
					out = append(out, inv)
					continue
				}
				if g := pr.Groups[id.Name]; g != nil {
					out = append(out, g.Invs...)
					continue
				}
			}
			rs.expr(e)
			out = append(out, &Invariant{Pos: e.pos(), Name: "expression at " + e.pos().String(), Body: e})
		}
		return out
	}
	c.Goals, c.Premises = invs(c.Targets), invs(c.Using)
	if c.AllGoals {
		c.Goals = pr.Invariants
	}
	if c.AllUsing {
		c.Premises, _ = measures(pr.Invariants)
	}
	ex := invs(c.Except)
	c.Goals = slices.DeleteFunc(slices.Clone(c.Goals), func(i *Invariant) bool { return slices.Contains(ex, i) })
	c.Premises = slices.DeleteFunc(slices.Clone(c.Premises), func(i *Invariant) bool {
		return slices.Contains(ex, i) || slices.Contains(c.Goals, i)
	})
}

// acyclic rejects prove commands whose goals, through their premises, end up assuming themselves.
func (rs *resolver) acyclic() {
	uses := map[*Invariant][]*Invariant{}
	at := map[*Invariant]Pos{}
	for _, b := range rs.prog.Proofs.Blocks {
		for _, c := range b.Cmds {
			for _, g := range c.Goals {
				uses[g] = append(uses[g], c.Premises...)
				at[g] = c.Pos
			}
		}
	}
	state := map[*Invariant]int{} // 1 visiting, 2 done
	var visit func(i *Invariant)
	visit = func(i *Invariant) {
		switch state[i] {
		case 1:
			rs.prog.note(errAt(at[i], "proof of %s depends on itself", i.Name))
			return
		case 2:
			return
		}
		state[i] = 1
		for _, u := range uses[i] {
			visit(u)
		}
		state[i] = 2
	}
	for _, inv := range rs.prog.Proofs.Invariants {
		visit(inv)
	}
}

func (rs *resolver) test(t *TestDecl) {
	if m := rs.prog.MachineByID[t.Main]; m == nil || m.Spec {
		panic(errAt(t.Pos, "test %s: unknown main machine %s", t.Name, t.Main))
	}
	t.Bindings = map[string]*MachineDecl{}
	rs.bind(t, t.Binds, map[string]bool{})
	for _, a := range t.Asserts {
		m := rs.prog.MachineByID[a]
		if m == nil || !m.Spec {
			panic(errAt(t.Pos, "test %s: %s is not a spec", t.Name, a))
		}
		if !m.Scenario && !slices.Contains(t.Specs, m) { // scenarios are attached below anyway
			t.Specs = append(t.Specs, m)
		}
	}
	for _, m := range rs.prog.Machines {
		if m.Scenario {
			t.Scenarios = append(t.Scenarios, m)
		}
	}
	t.Params = make([]Value, len(rs.prog.Params))
	for _, p := range rs.prog.Params {
		t.Params[p.Index] = Default(p.Type)
	}
	if t.Param == nil {
		return
	}
	for _, d := range t.Param.Domain {
		p := rs.prog.Params[d.Name]
		if p == nil {
			panic(errAt(t.Pos, "test %s: %s is not a declared param", t.Name, d.Name))
		}
		for _, v := range d.Values {
			if !Conforms(v, p.Type) {
				panic(errAt(t.Pos, "test %s: %s can't take %s", t.Name, d.Name, v))
			}
		}
	}
	if t.Param.Assume != nil {
		rs.expr(t.Param.Assume)
		rs.static(t.Param.Assume)
	}
}

// static rejects what a test's assume can't use: it sees only literals, params and constants.
func (rs *resolver) static(e Expr) {
	deep(&rs.depth, func() { rs.staticAt(e) })
}

func (rs *resolver) staticAt(e Expr) {
	switch e := e.(type) {
	case *LitExpr:
	case *IdentExpr:
		if e.Kind != GlobalParam && e.Kind != Constant {
			panic(errAt(e.Pos, "assume can only use params and constants, not %s", e.Name))
		}
	case *UnaryExpr:
		rs.static(e.X)
	case *BinaryExpr:
		rs.static(e.X)
		rs.static(e.Y)
	default:
		panic(errAt(e.pos(), "assume can only use literals, params, constants and operators"))
	}
}

// bind records the interface bindings of a test's module expression, following named modules and collecting the
// specs they assert.
func (rs *resolver) bind(t *TestDecl, binds []Bind, seen map[string]bool) {
	for _, b := range binds {
		if mod := rs.prog.Modules[b.Name]; mod != nil && b.Bare {
			if seen[b.Name] {
				panic(errAt(mod.Pos, "module %s includes itself", b.Name))
			}
			seen[b.Name] = true
			t.Asserts = append(t.Asserts, mod.Asserts...)
			rs.bind(t, mod.Binds, seen)
			delete(seen, b.Name) // a module included twice without a cycle is fine
			continue
		}
		m := rs.prog.MachineByID[b.Name]
		if m == nil {
			panic(errAt(t.Pos, "test %s: unknown machine or module %s", t.Name, b.Name))
		}
		if b.Iface != "" { // every machine also declares an interface of its own name
			if rs.prog.Interfaces[b.Iface] == nil && rs.prog.MachineByID[b.Iface] == nil {
				panic(errAt(t.Pos, "test %s: unknown interface %s", t.Name, b.Iface))
			}
			t.Bindings[b.Iface] = m
		}
	}
}
