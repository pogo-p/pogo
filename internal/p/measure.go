package p

import (
	"cmp"
	"fmt"
	"slices"
	"strings"
)

// A measure proves that a spec cools. Its numbers can't go down for ever, so in a run where the spec never cools they stop changing. From then
// on no step takes a message that `by` picks, and none of those on their way is lost or stops being one that its machine can take. But in a
// hot state there is one, P's inbox gives a machine first what came first, and a fair scheduler lets each machine go on: so it is taken.

// Measure is the rest of an invariant declared as `measure name for Spec: (numbers) [by (e: event) :: picks];`.
type Measure struct {
	Spec *IdentExpr
	Nums []Expr     // the first counts most
	By   *QuantExpr // exists e: picks

	// Filled in by typecheck.
	of     *MachineDecl
	warm   []*StateDecl // the states where the spec may not have cooled since a hot one, and may get hot again
	floor  Expr         // in those no number is below 0; nil where none can be
	helped Expr         // in a hot one there is an e that helps
	some   Expr         // there is one
	helps  Expr         // e is on its way, can be taken, and by picks it
	can    *TakeableExpr
}

// TakeableExpr is that the machine event e is on its way to can take it, whatever entry runs first, and will if it comes to that: it is there
// for sure, and never halts. Measures use it; it has no syntax.
type TakeableExpr struct {
	Pos
	X       Expr
	halting map[*MachineDecl]bool // kinds that may halt
	made    map[*MachineDecl]bool // kinds that a new makes: to a proof they are there, yet to start, before it does
}

func (*TakeableExpr) expr() {}

// title is what inv is called where it fails.
func (inv *Invariant) title() string {
	if inv.Measure != nil {
		return "measure " + inv.Name
	}
	return "invariant " + inv.Name
}

// claim is a part of what an invariant says of a state.
type claim struct {
	e    Expr
	what string
	hint func() string // where it isn't proved; nil: none
}

func (inv *Invariant) claims() []claim {
	ms := inv.Measure
	if ms == nil {
		return []claim{{inv.Body, inv.title(), nil}}
	}
	out := []claim{{ms.helped, inv.title() + ": while " + ms.of.Name + " is hot, a message that fits can be taken", ms.unfit}}
	if ms.floor != nil {
		out = append(out, claim{ms.floor, inv.title() + ": no number is below 0", ms.lukewarm})
	}
	return out
}

// unfit says which messages don't count as ones that can be taken, though they may look so.
func (ms *Measure) unfit() string {
	names := func(in map[*MachineDecl]bool) string {
		var out []string
		for m := range in {
			if !m.Spec {
				out = append(out, m.Name)
			}
		}
		slices.Sort(out)
		return strings.Join(out, ", ")
	}
	var out []string
	if who := names(ms.can.halting); who != "" {
		out = append(out, "a message to a machine that may halt doesn't count: "+who)
	}
	if who := names(ms.can.made); who != "" && ofGoto(ms.helps, ms.By.Bound[0].Name) >= 0 {
		out = append(out, "the start of a machine that a new makes doesn't count: "+who)
	}
	return strings.Join(out, "; ")
}

// broken says what a state that breaks ms is like; nothing where ms is nil.
func (ms *Measure) broken() string {
	if ms == nil {
		return ""
	}
	out := ms.of.Name + " is hot and no message that fits can be taken"
	whys := []string{ms.unfit()}
	if ms.floor != nil {
		out += ", or a number is below 0"
		whys = append(whys, ms.lukewarm())
	}
	for _, why := range whys {
		if why != "" {
			out += "; " + why
		}
	}
	return out
}

// reads are the expressions of inv as written.
func (inv *Invariant) reads() []Expr {
	if ms := inv.Measure; ms != nil {
		return append([]Expr{ms.Spec, ms.By}, ms.Nums...)
	}
	return []Expr{inv.Body}
}

// measure parses a measure after the word.
func (ps *parser) measure() {
	name, pos := ps.name()
	ps.expect("for")
	ms := &Measure{}
	spec, at := ps.name()
	ms.Spec = &IdentExpr{Pos: at, Name: spec}
	ps.expect(":")
	nums := ps.expr()
	if t, ok := nums.(*TupleExpr); ok && t.Names == nil {
		ms.Nums = t.Elems
	} else {
		ms.Nums = []Expr{nums}
	}
	by := ps.peek().pos
	if ps.accept("by") {
		ms.By = &QuantExpr{Pos: by, Exists: true, Bound: ps.params()}
		ps.expect("::")
		ms.By.Body = ps.expr()
	} else {
		ms.By = &QuantExpr{Pos: pos, Exists: true, Bound: []Param{{At: pos, Name: "e", Type: &NamedType{Pos: pos, Name: "event"}}},
			Body: &LitExpr{Pos: pos, V: BoolV(true)}}
	}
	ps.expect(";")
	ps.declare(&Invariant{Pos: pos, Name: name, Measure: ms})
}

// measure types inv's measure, and says what it has a proof keep.
func (c *checker) measure(inv *Invariant) {
	ms := inv.Measure
	c.try(inv, func() {
		if ms.Spec.Kind == SpecRef {
			ms.of = c.prog.MachineByID[ms.Spec.Name]
		}
		switch {
		case ms.of == nil: // said already
			return
		case !ms.of.live():
			panic(errAt(ms.Spec.Pos, "%s has no hot state that a run mustn't end or stay in", ms.of.Name))
		}
		typed := func(e Expr, t *ty) Expr {
			c.prog.tys[e] = t
			return e
		}
		op := func(x Expr, op string, y Expr) Expr {
			return typed(&BinaryExpr{Pos: inv.Pos, Op: op, X: x, Y: y}, tyBool)
		}
		in := func(picks func(s *StateDecl) bool) (out Expr) {
			for _, s := range ms.of.States {
				if !picks(s) {
					continue
				}
				is := typed(&TestExpr{Pos: inv.Pos, X: ms.Spec, Name: s.Name, State: s, StateOf: ms.of}, tyBool)
				if out == nil {
					out = is
				} else {
					out = op(out, "||", is)
				}
			}
			return out
		}
		ms.warm = ms.of.warm()
		for _, n := range ms.Nums {
			switch t := c.expr(n); t.kind {
			case kInt:
				least := op(n, ">=", typed(&LitExpr{Pos: n.pos(), V: IntV(0)}, tyInt))
				if ms.floor != nil {
					least = op(ms.floor, "&&", least)
				}
				ms.floor = least
			case kBool:
			default:
				panic(errAt(n.pos(), "a measure's numbers are of type int, or bool with false below true, not %s", t))
			}
		}
		if ms.floor != nil {
			ms.floor = op(in(func(s *StateDecl) bool { return slices.Contains(ms.warm, s) }), opImplies, ms.floor)
		}
		by := ms.By
		if len(by.Bound) != 1 || c.typ(by.Bound[0].Type).kind != kEvent {
			panic(errAt(by.Pos, "by takes one event variable, as in by (e: event) :: e is eDone"))
		}
		c.quant(by)
		t := c.typ(by.Bound[0].Type)
		e := func() Expr { return typed(&IdentExpr{Pos: by.Pos, Name: by.Bound[0].Name, Kind: Bound}, t) }
		ms.can = &TakeableExpr{Pos: by.Pos, X: e()}
		ms.can.halting, ms.can.made = c.prog.fates()
		ms.helps = op(typed(&FlyingExpr{Pos: by.Pos, X: e()}, tyBool), "&&", typed(ms.can, tyBool))
		if t.name != "" {
			ms.helps = op(ms.helps, "&&", typed(&TestExpr{Pos: by.Pos, X: e(), Name: t.name, Event: t.name}, tyBool))
		}
		ms.helps = op(ms.helps, "&&", by.Body)
		ms.some = typed(&QuantExpr{Pos: by.Pos, Exists: true, Bound: by.Bound, Body: ms.helps}, tyBool)
		ms.helped = op(in(func(s *StateDecl) bool { return s.Hot }), opImplies, ms.some)
		inv.Body = ms.helped
		if ms.floor != nil {
			inv.Body = op(ms.floor, "&&", ms.helped)
		}
	})
}

// warm are d's hot states, and those a run may come through from one to one without a cold state between.
func (d *MachineDecl) warm() []*StateDecl {
	next := map[*StateDecl][]*StateDecl{}
	for _, s := range d.States {
		next[s] = slices.DeleteFunc(d.targets(s), func(t *StateDecl) bool { return t.Cold })
	}
	in := map[*StateDecl]bool{}
	for _, h := range d.States {
		if !h.Hot {
			continue
		}
		in[h] = true
		for s := range spread(next, h) {
			in[s] = in[s] || slices.ContainsFunc(d.States, func(h *StateDecl) bool { return h.Hot && spread(next, s)[h] })
		}
	}
	return slices.DeleteFunc(slices.Clone(d.States), func(s *StateDecl) bool { return !in[s] })
}

// fates are the kinds of machine that may halt, and those that a new makes.
func (prog *Program) fates() (halting, made map[*MachineDecl]bool) {
	halting, made = map[*MachineDecl]bool{}, map[*MachineDecl]bool{}
	every := func(in map[*MachineDecl]bool) {
		for _, m := range prog.Machines {
			in[m] = true
		}
	}
	isHalt := func(e Expr) bool {
		id, ok := e.(*IdentExpr)
		return ok && id.Kind == Constant && id.Const == EventV(haltEvent)
	}
	walk := func(m *MachineDecl, fs []*FunDecl) { // m: whose code it is; nil: any machine's
		for _, f := range withReceives(fs) {
			if f == nil || f.Body == nil {
				continue
			}
			eachStmt(f.Body, func(s Stmt) {
				_, ops := operands(s)
				for _, op := range ops {
					if r, ok := s.(*RaiseStmt); ok && *op.e == r.Event && isHalt(r.Event) && m != nil {
						halting[m] = true
						continue
					}
					inspect(*op.e, func(e Expr) {
						if isHalt(e) { // sent, or a value that may be
							every(halting)
						}
						if n, ok := e.(*NewExpr); ok && n.Iface != nil {
							every(made)
						} else if ok {
							made[n.M] = true
						}
					})
				}
			})
		}
	}
	walk(nil, byName(prog.Funs))
	for _, m := range prog.Machines {
		walk(m, m.code())
	}
	for _, t := range prog.Tests {
		for k, m := range t.Bindings {
			made[m] = made[m] || made[prog.MachineByID[k]]
		}
	}
	return halting, made
}

// takeable is e in st. It says what can't be taken: that the rest are a machine's own gotos, which come first, no rule can say.
func (x *exec) takeable(st *sstate, e *TakeableExpr) term {
	l := x.expr(st, e.X)
	r := targetOf(l)
	only := x.v.prog.tys[e.X].name
	var stuck []term
	for _, m := range x.v.s.machines() {
		if e.halting[m] {
			stuck = append(stuck, x.v.kindIs(r, m))
			continue
		}
		if e.made[m] && only == "" {
			stuck = append(stuck, isGoto(l, m, m.Start))
		}
		for _, ev := range x.v.s.sent {
			if only != "" && ev != only {
				continue
			}
			var at []term // the states that leave it
			for _, s := range m.States {
				if t := s.On[ev]; t == nil || t.Kind == Defer {
					at = append(at, eq(sel(st.statesAt(m), r), con("s", m.Name, s.Name)))
				}
			}
			left := or(at...)
			if x.v.s.receives(m) {
				w, a := sel(st.fieldsAt(m, waitField), r), awaited{m, ev}
				x.v.s.awaited.add(a.name(), a)
				left = ite(eq(w, noWait(m)), left, not(app(a.name(), w)))
			}
			stuck = append(stuck, and(x.v.kindIs(r, m), isEvent(l, ev), left))
		}
	}
	return x.v.folded(not(or(stuck...)))
}

// takes says that m, which the run goes on with between steps, takes ev from its inbox when it comes to it, and goes on.
func (e *TakeableExpr) takes(m *machine, ev string) bool {
	if e.halting[m.decl] || m.queued(ev) == Defer {
		return false
	}
	return m.park == receiving || m.state.On[ev] != nil
}

// endless obliges that no handler goes on for ever at pos, where what is how it may, from st if more: its machine would take nothing any more.
func (x *exec) endless(st *sstate, more term, what string, pos Pos) {
	if x.deep != nil { // what led here says so
		return
	}
	for _, inv := range x.q.measures {
		x.q.oblige(not(and(st.pc, more)), inv.title()+": "+what, pos, inv)
	}
}

// While a step of a measure's proof runs, its spec has two more variables: whether it got cold on the way, and hot.
const (
	coolField = "~cooled"
	heatField = "~heated"
)

// watch has st say that no measure's spec was either yet.
func (q *query) watch(st *sstate) {
	for _, inv := range q.measures {
		vars := st.g.svars[inv.Measure.of]
		vars[coolField], vars[heatField] = smtFalse, smtFalse
	}
}

// enters notes in vars, a spec's variables, that it went to state s.
func enters(vars map[string]term, s *StateDecl) {
	if vars[coolField] == nil {
		return
	}
	if s.Cold {
		vars[coolField] = smtTrue
	}
	if s.Hot {
		vars[heatField] = smtTrue
	}
}

// specIn says that spec d is in one of states in g.
func specIn(g *globals, d *MachineDecl, states []*StateDecl) term {
	var in []term
	for _, s := range states {
		in = append(in, eq(g.spec[d], con("s", d.Name, s.Name)))
	}
	return or(in...)
}

// cools obliges what measure inv asks of a step from pre to t.post: by handler h, or with h nil one that runs no code, which took label l.
func (v *verifier) cools(q *query, inv *Invariant, pre *globals, h *handler, l term, t took) {
	ms := inv.Measure
	x := &exec{v: v, q: q, logical: true}
	from, to := &sstate{g: pre, pc: smtTrue}, &sstate{g: t.post, pc: smtTrue}
	oblige := func(ok term, what string, hint func() string) {
		q.oblige(ok, inv.title()+": "+what, t.at, inv)
		q.obs[len(q.obs)-1].hint = hint
	}
	passed := func(f string) term { return cmp.Or(t.post.svars[ms.of][f], smtFalse) }
	warm := q.define("Bool", "warm", and(specIn(pre, ms.of, ms.warm), specIn(t.post, ms.of, ms.warm), not(passed(coolField))))

	same, down := smtTrue, smtFalse
	for _, n := range slices.Backward(ms.Nums) {
		num := func(st *sstate) term {
			out := x.expr(st, n)
			if v.prog.tys[n].kind == kBool {
				out = ite(out, intLit(1), intLit(0))
			}
			return q.define(sortInt, "number", out)
		}
		was, is := num(from), num(to)
		same, down = and(eq(is, was), same), or(app("<", is, was), and(eq(is, was), down))
	}
	oblige(implies(warm, or(same, down)), "the first number that changes goes down", ms.lukewarm)
	idle := q.define("Bool", "idle", and(warm, same))

	helps := func(st *sstate, e term) term {
		defer st.bind(ms.By.Bound[0].Name, e)()
		return x.expr(st, ms.helps)
	}
	e := boundVar("e")
	q.binders++
	stays := implies(helps(from, e), helps(to, e))
	q.binders--
	if h == nil || h.ev != nullEvent {
		oblige(implies(idle, not(helps(from, l))), "taking a message that fits lowers a number", h.another)
		stays = or(eq(e, l), stays)
	}
	oblige(implies(idle, forall(e, sortLabel, stays)), "a message that fits can still be taken", nil)

	if h != nil && h.wait == nil && h.ev == "" {
		var round []term
		for _, g := range t.gotos {
			for _, s := range v.round(h.m, h.s) {
				round = append(round, and(inFlight(t.post, g), isGoto(g, h.m, s)))
			}
		}
		if round != nil {
			oblige(implies(idle, not(or(round...))), "entries whose gotos go round lower a number", nil)
		}
	}
	if heated := passed(heatField); heated != smtFalse {
		hot := specIn(t.post, ms.of, slices.DeleteFunc(slices.Clone(ms.warm), func(s *StateDecl) bool { return !s.Hot }))
		oblige(implies(and(idle, heated, not(hot)), x.expr(to, ms.some)),
			"a step through a hot state lowers a number, or a message that fits can be taken", ms.lukewarm)
	}
}

// lukewarm says in which states that aren't hot the spec still counts as hot.
func (ms *Measure) lukewarm() string {
	var in []string
	for _, s := range ms.warm {
		if !s.Hot {
			in = append(in, s.Name)
		}
	}
	if in == nil {
		return ""
	}
	return fmt.Sprintf("%s counts as hot in %s too, until it is in a cold state: declare cold where nothing is owed", ms.of.Name, strings.Join(in, ", "))
}

// another says which number may be missing where h takes a message that fits and lowers none.
func (h *handler) another() string {
	if h == nil || h.ev == "" {
		return ""
	}
	return fmt.Sprintf("add a number that goes down there, such as whether one is on its way: exists (e: %s) :: inflight e", h.ev)
}

// round are the states that the entry of m's state s may go to and that entries alone may lead back from.
func (v *verifier) round(m *MachineDecl, s *StateDecl) []*StateDecl {
	next := map[*StateDecl][]*StateDecl{}
	for _, s := range m.States {
		if s.Entry == nil || s.Entry.Body == nil {
			continue
		}
		mod := v.modifiedIn(s.Entry.Body, true)
		for _, t := range m.States {
			if mod.gotos[t] || len(mod.raises) > 0 { // what is raised may have any handler run
				next[s] = append(next[s], t)
			}
		}
	}
	return slices.DeleteFunc(next[s], func(t *StateDecl) bool { return !spread(next, t)[s] })
}

// measures splits invs: those without a measure, and those with one.
func measures(invs []*Invariant) (plain, ms []*Invariant) {
	for _, inv := range invs {
		if inv.Measure == nil {
			plain = append(plain, inv)
		} else {
			ms = append(ms, inv)
		}
	}
	return plain, ms
}
