package p

import (
	"cmp"
	"fmt"
	"maps"
	"slices"
)

// The proof follows recursion verify.unroll calls deep, and has a summary of what it may change past that. What may fail there is
// checked in a run apart, from any state where the recursion can be.

// deepCode is code of machine self checked in such a run: a function, the entry of a spec's state, or an escape from state in.
type deepCode struct {
	self *MachineDecl
	in   *StateDecl
	code any // *FunDecl, *StateDecl or escape
}

// rank orders codes: none leads to one of a lower rank, as specs never run a machine's code and a function's run leaves out its
// gotos and raises.
func (c deepCode) rank() int {
	n := 0
	if c.self.Spec {
		n = 2
	}
	if _, ok := c.code.(*FunDecl); ok {
		n++
	}
	return n
}

// deepRun is a run of codes, from every path that leads to it.
type deepRun struct {
	codes []deepCode // reached again inside it, they need no further run: it began in any such state
	wild  bool       // begun in any state at all, for paths from runs of its own rank: those may lead to each other
	ran   bool
	x     exec
	paths []*sstate
	run   func(x *exec, st *sstate)
}

func (r *deepRun) has(c deepCode) bool { return r != nil && slices.Contains(r.codes, c) }

// enough says a run of x.self's code that took so many gotos or raises follows no more of them itself, but leaves them to further
// runs: all their orders would be too many.
func (x *exec) enough(taken int) bool {
	return x.deep != nil && x.deep.codes[0].self == x.self && (x.deep.wild || taken > 1)
}

// beyond puts off a run of codes from st, any state where the recursion can be, until the step's own code is encoded. It returns
// st on paths apart from the run's, so that later assumptions say nothing about it.
func (x *exec) beyond(st *sstate, codes []deepCode, run func(x *exec, st *sstate)) *sstate {
	if x.q.seeking || x.deep.has(codes[0]) { // a search is for runs that happen: not from any state
		return st
	}
	_, fun := codes[0].code.(*FunDecl)
	wild := !fun && x.deep != nil && x.deep.codes[0].rank() == codes[0].rank()
	i := slices.IndexFunc(x.q.deeper, func(r *deepRun) bool { return r.wild == wild && r.codes[0] == codes[0] })
	if i < 0 {
		i = len(x.q.deeper)
		x.q.deeper = append(x.q.deeper, &deepRun{codes: codes, wild: wild, x: *x, run: run})
	} else if wild {
		return st
	}
	r := x.q.deeper[i]
	if r.ran {
		panic(internalAt(x.self.Pos, "a run of recursion before all that leads to it"))
	}
	here := x.q.fresh("Bool", "deep")
	b := st.clone(and(st.pc, here))
	if wild { // later paths don't come in: nothing of this one stays
		b.pc = here
		b = x.anything(b)
	}
	b.locals, b.lsort = map[string]term{}, map[string]string{}
	r.paths = append(r.paths, b)
	return st.clone(and(st.pc, not(here)))
}

// leads says c may lead to d, but not d to c.
func (v *verifier) leads(c, d deepCode) bool {
	if c.rank() != d.rank() {
		return c.rank() < d.rank()
	}
	f, ok := c.code.(*FunDecl)
	return ok && c.self == d.self && v.reaches(f, d.code.(*FunDecl))
}

// reaches says f calls g, itself or through others.
func (v *verifier) reaches(f, g *FunDecl) bool { return v.modifiedIn(f.Body, true).calls[g] }

// runDeeper makes the runs that a step's recursion leads to, and those they lead to, each once what leads to it ran. Their ends
// count for nothing, as the summaries have them, and nor do runs with nothing to check.
func (v *verifier) runDeeper(q *query) {
	if len(q.deeper) == 0 {
		q.deepIn = "" // a step that resumed inside recursion set it
		return
	}
	undo, obs := q.undoing(), len(q.obs)
	for {
		var r *deepRun
		for _, o := range q.deeper {
			if !o.ran && (r == nil || v.leads(o.codes[0], r.codes[0])) {
				r = o
			}
		}
		if r == nil {
			break
		}
		r.ran = true
		x := r.x
		x.deep, x.in, x.frames = r, nil, nil
		x.leaves, x.escaped, x.escaping, x.sends, x.gotos = nil, nil, nil, nil, nil
		r.run(&x, x.merge(r.paths))
	}
	if len(q.obs) == obs {
		undo()
	}
	q.deeper, q.deepIn = nil, ""
}

// undoing gives what takes back all that is said in q from here on, if none of it is an obligation.
func (q *query) undoing() (undo func()) {
	decls, arrays, defs, hyps, picks, loops, size, looped := q.decls, q.arrays, q.defs, q.hyps, q.picks, q.loops, q.size, q.looped
	prem, writes, empties, text := maps.Clone(q.prem), maps.Clone(q.writes), maps.Clone(q.empties), maps.Clone(q.text)
	keyed, sized, counted, formed := maps.Clone(q.keyed), maps.Clone(q.sized), maps.Clone(q.counted), maps.Clone(q.formed)
	return func() {
		q.decls, q.arrays, q.defs, q.hyps, q.picks, q.loops, q.size, q.looped = decls, arrays, defs, hyps, picks, loops, size, looped
		q.prem, q.writes, q.empties, q.text = prem, writes, empties, text
		q.keyed, q.sized, q.counted, q.formed = keyed, sized, counted, formed
	}
}

// deepCall checks f, and what it calls itself through, for calls deeper than the proof follows: from st, the state after
// them, with any arguments that the function's leading asserts allow, as every call is checked for those.
func (x *exec) deepCall(st *sstate, f *FunDecl, pos Pos) *sstate {
	fs := x.v.recursion(f)
	codes := make([]deepCode, len(fs))
	for i, g := range fs {
		codes[i] = deepCode{self: x.self, code: g}
	}
	return x.beyond(st, codes, func(x *exec, st *sstate) {
		x.inner = true
		given := *x
		given.logical = true
		for _, g := range fs {
			x.q.deepIn = deepHint(g)
			x.frames = []kont{{deep: g}}
			b := st.clone(and(st.pc, x.q.fresh("Bool", "deep"))) // each apart: what one assumes says nothing about the next
			args := x.anyArgs(g, pos)
			in := x.called(b, g, args, pos)
			for _, a := range leading(g) {
				x.q.assume(implies(b.pc, given.expr(in, a.Cond)))
			}
			x.inline(b, g, args, pos, dropped)
		}
	})
}

// deepHint says why code in f can fail that holds in its first calls.
func deepHint(f *FunDecl) string {
	return fmt.Sprintf("where %s calls itself more than verify.unroll deep, its arguments and all it changes may be anything: "+
		"begin it with an assert of what holds at every call", cmp.Or(f.Name, "the handler"))
}

// deepened is for x resuming inside f, deeper than the proof follows: the functions it is in are summaries when called again.
func (x *exec) deepened(f *FunDecl) {
	x.inner, x.q.deepIn = true, deepHint(f)
	calling := x.inlining().calling
	for g := range calling {
		calling[g] += x.v.unrolls
	}
}

// recursion is f and the functions it calls that lead back to it.
func (v *verifier) recursion(f *FunDecl) []*FunDecl {
	fs := []*FunDecl{f}
	for g := range v.modifiedIn(f.Body, true).calls {
		if g != f && v.reaches(g, f) {
			fs = append(fs, g)
		}
	}
	slices.SortFunc(fs, func(a, b *FunDecl) int { return a.compare(b.Pos) })
	return fs
}

// deepEntry checks target's entry in a spec whose gotos go round: from st, where its variables may be anything.
func (x *exec) deepEntry(st *sstate, target *StateDecl, pos Pos) *sstate {
	return x.beyond(st, []deepCode{{self: x.self, code: target}}, func(x *exec, st *sstate) {
		x.q.deepIn = fmt.Sprintf("%s's gotos lead to %s again, where its variables and the argument may be anything", x.self.Name, target.Name)
		x.state, x.entering = target, map[*StateDecl]bool{target: true}
		st.g.spec[x.self] = con("s", x.self.Name, target.Name)
		x.inline(st, target.Entry, x.anyArgs(target.Entry, pos), pos, dropped)
		x.ended()
	})
}

// deepEscape checks what e does where its own run leads to it again: from st, where the machine's variables may be anything.
func (x *exec) deepEscape(st *sstate, e escape, pos Pos) *sstate {
	return x.beyond(st, []deepCode{{self: x.self, in: x.state, code: e}}, func(x *exec, st *sstate) {
		x.q.deepIn = fmt.Sprintf("recursion leads here again, where %s's variables and what it is given may be anything", x.self.Name)
		x.escaping = map[escape]bool{e: true}
		x.escape(st, e, pos)
		x.ended()
	})
}

// anyArgs are arbitrary arguments for f.
func (x *exec) anyArgs(f *FunDecl, pos Pos) []term {
	args := make([]term, len(f.Params))
	for i, p := range f.Params {
		t := x.v.s.ty(p.Type)
		args[i] = x.anyOf(t, x.v.s.of(t, pos), p.Name)
	}
	return args
}

// leading are the asserts f begins with, if they only read its parameters and the machine: what must hold at every call.
func leading(f *FunDecl) []*AssertStmt {
	params := map[string]bool{}
	for _, p := range f.Params {
		params[p.Name] = true
	}
	reads := func(e Expr) bool {
		ok := true
		inspect(e, func(e Expr) {
			switch e := e.(type) {
			case *IdentExpr:
				ok = ok && (e.Kind != Local || params[e.local()])
			case *CallExpr:
				ok = ok && e.Name == builtinSizeof && e.Fun == nil
			case *NewExpr, *NondetExpr:
				ok = false
			}
		})
		return ok
	}
	var out []*AssertStmt
	for _, s := range f.Body.Stmts {
		if _, ok := s.(*VarStmt); ok {
			continue
		}
		a, ok := s.(*AssertStmt)
		if !ok || !reads(a.Cond) {
			break
		}
		out = append(out, a)
	}
	return out
}
