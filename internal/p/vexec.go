package p

import (
	"cmp"
	"fmt"
	"maps"
	"slices"
	"strconv"
	"strings"
)

// The symbolic executor runs one handler over an arbitrary state: every assignment defines a fresh constant, an if
// splits the path condition and merges with ite, and asserts, requires and loop invariants become obligations
// checked under the assumptions made before them.

// globals is the shared state: each machine's state and variables as arrays over references, each spec's state and
// variables, the labels sent and received, and the next label's count.
type globals struct {
	st                map[*MachineDecl]term
	fields            map[*MachineDecl]map[string]term
	spec              map[*MachineDecl]term
	svars             map[*MachineDecl]map[string]term
	sent, recv, count term
	known, past       term // where a rule uses before (else nil), of sorts sortKnown and sortPast
}

func (g *globals) clone() *globals {
	c := *g
	c.st, c.spec = maps.Clone(g.st), maps.Clone(g.spec)
	c.fields, c.svars = map[*MachineDecl]map[string]term{}, map[*MachineDecl]map[string]term{}
	for m, f := range g.fields {
		c.fields[m] = maps.Clone(f)
	}
	for m, f := range g.svars {
		c.svars[m] = maps.Clone(f)
	}
	return &c
}

// obligation is a term to prove under the first hyps assumptions of its query.
type obligation struct {
	term       term
	hyps       int
	what       string
	at         Pos
	inv        *Invariant    // the invariant it checks, if any
	consistent bool          // the assumptions so far must not be refuted: otherwise everything after holds vacuously
	program    bool          // an assert or requires in the program
	keeps      int16         // for keepLoops to prove: keepsAll, keepsShort, or i+1 for the step's i-th kept invariant alone
	hint       func() string // for an unproved one, once everything is encoded: what may prove it, or ""
	deep       string        // that hint where it checks recursion deeper than the proof follows
}

const (
	keepsAll   = -1 // a loop keeps the step's invariants
	keepsShort = -2 // a loop runs at most once
)

// assumed is an invariant a query assumes, and as what.
type assumed struct {
	inv *Invariant
	as  role
}

// role is what an assumption is to its command's goals, the ones a proof needs most often first. 0 is everything else:
// the step, the bookkeeping, definitions.
type role int

const (
	goalBefore    role = iota + 1 // a goal, before the step: the induction hypothesis
	premiseBefore                 // a premise, before the step
	premiseAfter                  // a premise again, after it
)

// failure is the failure ob rules out, if it checks no invariant, not consistency and no loop's keeping.
func (ob obligation) failure() (failing, bool) {
	return failing{ob.at, ob.what}, ob.inv == nil && !ob.consistent && ob.keeps == 0
}

// loopAt is a loop and how many obligations its query had when it began.
type loopAt struct {
	at  Pos
	obs int
}

// query is one solver check: fresh constants, their definitions, assumptions in program order, and obligations.
type query struct {
	binders int // quantifiers and pure bodies being encoded: their terms can't leave them
	name    string
	decls   []string // printed commands
	arrays  []arrayConst
	defs    []string
	hyps    []term
	prem    map[int]assumed // the hyps that assume an invariant, by index: unsat cores name them, leaner attempts drop them
	obs     []obligation
	picks   []pick // what the solver chooses, for a replay to read from the model
	n       int
	keyed   map[term]bool   // the keys seqs described so far
	sized   map[term]bool   // the collections said empty iff they have no keys
	counted map[term]bool   // the keys seqs a count reads: said empty for the empty collection
	formed  map[readAs]term // the values read out of collections and tuples said well formed, and on which paths
	empties map[string]term // an empty set or map per sort, said by a quantifier
	text    map[term]string // terms printed
	asserts []string        // hyps' assert commands, printed once the encoding is done: every obligation's script shares them
	chain   []string        // chain[k] hashes the script before hyps[k]: decls, defs, asserts[:k]
	size    int             // bytes printed into commands, for the guard in grow
	at      Pos             // the statement being encoded, for grow's error; zero outside statements
	world   string          // a finite world's machines: what it spells out grows with them, so a term past the bounds is no bug
	recast  bool            // it takes a machine as one of another kind somewhere
	seeking bool            // a search's: it looks for runs failing an assert, so asserts aren't assumed past them
	looped  bool            // some loop, or entries of a spec going round, may end anyhow
	loops   []loopAt        // the loops without invariants of their own, in encoding order
	writes  map[term][]term // the keys each array constant defined in it was stored at, for splitting goals
	deeper  []*deepRun      // runs to come of recursion deeper than the proof follows
	deepIn  string          // while such a run is encoded, why what it checks can fail
	consts  constants       // what near looks up, made once the encoding is done
	labels  []term          // a search's: all that may have been sent before the step; nil: any may have
	// measures are those it proves of a step, or of the start
	measures []*Invariant
}

// maxTerm and maxQuery bound an encoding: past them a term has been copied into itself, and verify stops with an
// error rather than running out of memory. maxWorld is maxQuery for a world check lists: its script is all ground, and
// the solver takes some 40 times its size.
const maxTerm, maxQuery, maxWorld = 8 << 20, 256 << 20, 96 << 20

// grow counts printed term t, encoded at at, into the query's size, failing past the bounds.
func (q *query) grow(t string, at Pos) string {
	q.growBy(len(t), at)
	return t
}

func (q *query) growBy(n int, at Pos) {
	q.size += n
	if q.world != "" && (n > maxTerm || q.size > maxWorld) {
		panic(errAt(at, "too much to spell out in a world of %s (a %d MB term, %d MB so far): create fewer machines",
			q.world, n>>20, q.size>>20))
	}
	if n > maxTerm || q.size > maxQuery {
		panic(internalAt(at, "the encoding of %q blew up (a %d MB term, %d MB so far); please report it",
			q.name, n>>20, q.size>>20))
	}
}

// print is t's text, printed once per query.
func (q *query) print(t term, at Pos) string {
	if s, ok := q.text[t]; ok {
		return s
	}
	if q.text == nil {
		q.text = map[term]string{}
	}
	s, ok := t.print(maxTerm)
	if !ok { // printing stopped early
		q.growBy(maxTerm+1, at)
	}
	q.text[t] = q.grow(s, at)
	return s
}

// assert is the command asserting t.
func (q *query) assert(t term, at Pos) string { return "(assert " + q.print(t, at) + ")" }

// freshFun is a new function from args to sort.
func (q *query) freshFun(args []string, sort, hint string) string {
	q.n++
	f := sym("v", strconv.Itoa(q.n), hint)
	q.decls = append(q.decls, q.grow("(declare-fun "+f+" ("+strings.Join(args, " ")+") "+sort+")", q.at))
	return f
}

func (q *query) fresh(sort, hint string) term {
	q.n++
	c := atom(sym("v", strconv.Itoa(q.n), hint))
	if strings.HasPrefix(sort, "(Array ") {
		q.arrays = append(q.arrays, arrayConst{c, sort, len(q.decls)})
	}
	q.decls = append(q.decls, q.grow("(declare-const "+c.text+" "+sort+")", q.at))
	return c
}

// define names t with a fresh constant, keeping the solver's terms small and giving a model the value.
func (q *query) define(sort, hint string, t term) term {
	if isName(t) || q.binders > 0 { // already a name or literal, or can't leave its binder
		return t
	}
	c := q.fresh(sort, hint)
	q.defs = append(q.defs, q.assert(eq(c, t), q.at))
	if ks := q.written(t); len(ks) > 0 {
		if q.writes == nil {
			q.writes = map[term][]term{}
		}
		q.writes[c] = ks
	}
	return c
}

// written are the keys array t was stored at in this query, through its stores, ites and definitions.
func (q *query) written(t term) []term {
	switch {
	case t.kind != appNode:
		return q.writes[t]
	case t.text == "store":
		return addKeys(slices.Clone(q.written(t.args[0])), t.args[1])
	case t.text == "ite":
		return addKeys(slices.Clone(q.written(t.args[1])), q.written(t.args[2])...)
	}
	return nil
}

// addKeys adds to ks the closed keys of more it lacks: a bound key can't guard the goal's variable.
func addKeys(ks []term, more ...term) []term {
	for _, k := range more {
		if len(k.free) == 0 && !slices.Contains(ks, k) {
			ks = append(ks, k)
		}
	}
	return ks
}

// splits are goal t in cases, guarded by each way a variable it quantifies may equal a key the arrays it indexes
// were stored at, or none: cvc5 doesn't split on that itself. At most most cases: capped if that left a variable out.
func (q *query) splits(t term, most int) (cases []term, capped bool) {
	if t.kind != quantNode || t.text != "forall" || most < 2 {
		return nil, false
	}
	body := t.args[len(t.args)-1]
	guards := []term{smtTrue}
	for _, v := range t.vars {
		ks := q.indexed(body, v)
		if len(ks) == 0 {
			continue
		}
		if len(guards)*(len(ks)+1) > most {
			capped = true
			continue
		}
		var next []term
		for _, g := range guards {
			none := []term{g}
			for _, k := range ks {
				next = append(next, and(g, eq(v, k)))
				none = append(none, not(eq(v, k)))
			}
			next = append(next, and(none...))
		}
		guards = next
	}
	if len(guards) == 1 {
		return nil, capped
	}
	for _, g := range guards {
		if len(t.args) == 2 { // with a pattern
			cases = append(cases, quantPat(t.vars, t.sorts, implies(g, body), t.args[0]))
		} else {
			cases = append(cases, quant("forall", t.vars, t.sorts, implies(g, body)))
		}
	}
	return cases, capped
}

// indexed are the keys written into the arrays body selects at v.
func (q *query) indexed(body, v term) []term {
	var ks []term
	seen := map[term]bool{}
	var walk func(t term)
	walk = func(t term) {
		if seen[t] || !slices.Contains(t.free, v) {
			return
		}
		seen[t] = true
		if t.kind == appNode && t.text == fSelect && t.args[1] == v {
			ks = addKeys(ks, q.written(t.args[0])...)
		}
		for _, a := range t.args {
			walk(a)
		}
	}
	walk(body)
	return ks
}

func (q *query) assume(t term) {
	if t != smtTrue {
		q.hyps = append(q.hyps, t)
	}
}

// consistent obliges the solver not to refute the assumptions so far.
func (q *query) consistent(what string, at Pos) {
	q.obs = append(q.obs, obligation{term: smtTrue, hyps: len(q.hyps), what: what, at: at, consistent: true})
}

func (q *query) oblige(t term, what string, at Pos, inv *Invariant) {
	q.obs = append(q.obs, obligation{term: t, hyps: len(q.hyps), what: what, at: at, inv: inv, deep: q.deepIn})
}

// obligeKeeps obliges t of a loop, for keepLoops to prove.
func (q *query) obligeKeeps(t term, what string, at Pos, keeps int16) {
	q.obs = append(q.obs, obligation{term: t, hyps: len(q.hyps), what: what, at: at, keeps: keeps})
}

// index is i, obliged in range of length n.
func (x *exec) index(st *sstate, i, n term, pos Pos) term {
	x.must(st, inRange(i, n), whatIndex, pos)
	return i
}

// ended assumes that a step's run reaches its end post (nil: it never ends): a loop's head is where it ends. Of a step that in.cut is
// set for, it returns that instead, as an assert may fail before the assume or the loop.
func (q *query) ended(post *sstate, in *inlining) term {
	pc := smtFalse
	if post != nil {
		pc = post.pc
	}
	if in.ends != nil {
		q.assume(eq(in.ends, pc))
	}
	if in.cut {
		return pc
	}
	q.assume(pc)
	return smtTrue
}

// nested runs another machine's or state's handler inside x's: same query and call bookkeeping, its own paths.
func (x *exec) nested(self *MachineDecl, state *StateDecl, entering map[*StateDecl]bool) *exec {
	return &exec{v: x.v, q: x.q, logical: x.logical, self: self, state: state, pre: x.pre,
		in: x.inlining(), depth: x.depth, entering: entering, deep: x.deep}
}

// inlining is a handler's call and loop bookkeeping, shared with the handlers nested in it.
type inlining struct {
	calling  map[*FunDecl]int // functions being inlined, and how deep: calling one again is recursion
	recursed int              // recursive calls inlined, bounding a call tree's growth
	copies   int              // how many times the loops being encoded encode their bodies, multiplied
	looped   bool             // a loop ran as its invariants say, not iteration by iteration
	cut      bool             // a search's run may stop at an assume or a loop, after an assertion failed
	ends     term             // that the run ends: behind such a loop, a search counts what fails only then; nil: no loop
}

func newInlining() *inlining { return &inlining{calling: map[*FunDecl]int{}, copies: 1} }

func (x *exec) inlining() *inlining {
	if x.in == nil {
		x.in = newInlining()
	}
	return x.in
}

// mayStop says that a search's run may come no further than here, an assume or a loop, with an assertion failed before.
func (x *exec) mayStop() bool {
	in := x.inlining()
	in.cut = in.cut || x.q.seeking && slices.ContainsFunc(x.q.obs, func(ob obligation) bool { return ob.program })
	return in.cut
}

// summarized is pc behind code that runs as its invariants say, a loop or entries going round, not as it does.
func (x *exec) summarized(pc term) term {
	in := x.inlining()
	x.q.looped, in.looped = true, true
	if x.mayStop(); !x.q.seeking {
		return pc
	}
	if in.ends == nil {
		in.ends = x.q.fresh("Bool", "ends")
	}
	return and(pc, in.ends)
}

// must obliges ok where the program runs (not in a proof's expressions): P fails the run where it doesn't hold.
func (x *exec) must(st *sstate, ok term, what string, pos Pos) *obligation {
	if x.logical {
		return nil
	}
	return x.q.assertion(implies(st.pc, ok), what, pos)
}

// assertion obliges what the program itself asserts: a failure is a bug in it, not in its proof.
func (q *query) assertion(t term, what string, at Pos) *obligation {
	if q.binders > 0 { // inside a quantifier or pure body: a logical term, where x/0 and a failed cast are any value
		return nil
	}
	q.oblige(t, what, at, nil)
	ob := &q.obs[len(q.obs)-1]
	ob.program = true
	return ob
}

// sstate is the symbolic state at a program point.
type sstate struct {
	g       *globals
	run     *running        // the machine whose handler runs; nil between steps
	mstate  term            // its state, committed to g when the handler ends: rules read statesAt
	mfields map[string]term // its variables, likewise: rules read fieldsAt
	locals  map[string]term
	lsort   map[string]string // the current function's locals' sorts
	bound   map[string]term   // the terms bound variables stand for
	pc      term
	// posted: this step sent to another machine (nil: it hasn't). The receiver may run before what follows, which
	// the atomic step doesn't model, so no spec may observe anything after it.
	posted term
	knows  term // the labels sent before what the running machine sends next, committed to g.known; nil where no rule uses before
}

func (s *sstate) clone(pc term) *sstate {
	return &sstate{g: s.g.clone(), run: s.run, mstate: s.mstate, mfields: maps.Clone(s.mfields), locals: maps.Clone(s.locals),
		lsort: s.lsort, bound: maps.Clone(s.bound), pc: pc, posted: s.posted, knows: s.knows}
}

// running is machine this, of kind m, and its variables and sstate.knows as its handler began.
type running struct {
	m      *MachineDecl
	this   term
	loaded map[string]term
	knew   term
}

// fieldsAt is variable f of every machine of kind m, with what the running handler wrote.
func (s *sstate) fieldsAt(m *MachineDecl, f string) term {
	// Unchanged: an identity store stalls cvc5 on frame steps.
	if s.run == nil || s.run.m != m || s.mfields[f] == s.run.loaded[f] {
		return s.g.fields[m][f]
	}
	return store(s.g.fields[m][f], s.run.this, s.mfields[f])
}

// statesAt is the state of every machine of kind m, as fieldsAt.
func (s *sstate) statesAt(m *MachineDecl) term {
	if s.run == nil || s.run.m != m {
		return s.g.st[m]
	}
	return store(s.g.st[m], s.run.this, s.mstate)
}

// bind makes bound variable name stand for term, until the returned func restores what it stood for before.
func (s *sstate) bind(name string, t term) (restore func()) {
	if s.bound == nil {
		s.bound = map[string]term{}
	}
	old, had := s.bound[name]
	s.bound[name] = t
	return func() {
		if had {
			s.bound[name] = old
		} else {
			delete(s.bound, name)
		}
	}
}

// exit is a path that left its function: by return (with a value) or, out of the whole handler, by goto.
type exit struct {
	st        *sstate
	ret       term
	leave     bool
	brk, cont bool // left the innermost loop's iteration by break or continue; leave: a goto or raise
}

// exec runs code of one machine (or spec, which runs on sends) inside a query.
type exec struct {
	v         *verifier
	q         *query
	logical   bool // a proof's expression, not the program's: P's runtime failures aren't obligations
	self      *MachineDecl
	state     *StateDecl // the state whose handler runs: a goto runs its exit
	this      term
	pre       *globals            // when the handler began: `new` quantifiers range over what was sent since
	leaves    []*sstate           // paths that left the handler by a goto inside a call
	in        *inlining           // nil until a call: x.inlining()
	entering  map[*StateDecl]bool // a spec's states whose entries are running: entering one again may never end
	depth     int                 // recursion depth of the walk, for deeper
	frames    []kont              // what runs after the statement being run, innermost last: a receive resumes into them
	sends     []term              // every label sent, on whichever path
	gotos     []term              // of them, the gotos
	halts     []term              // the paths where the machine stops
	unfolds   map[*PureDecl]int   // pure functions being expanded, and how deep
	reunfolds int                 // of those expansions, recursive ones
	escaped   map[escape]*pending // gotos and raises recursion may make, run once the handler ends
	escaping  map[escape]bool     // the escapes whose runs led to the code running
	deep      *deepRun            // the code running is recursion deeper than the proof follows; nil for a step's own
	inner     bool                // in a function deeper than that: the summary has its gotos and raises
	kept      *keep               // a step's invariants, which its loops without invariants keep; nil for none
	entry     *sstate             // while a foreach's invariants are encoded, the state it began in, for old(x)
}

// keep is the step's invariants that its loops keep.
type keep struct {
	invs  []*Invariant
	to    *StateDecl // the one state the handler's gotos go to, if any
	split bool       // an obligation per invariant, to find the ones a loop doesn't keep
}

// keptAt is each of the step's invariants in st, a state mid-handler, read as if the machine were already in the state
// it leaves to: a Start entry's loop can't break what holds only once it leaves.
func (x *exec) keptAt(st *sstate) []term {
	g, out := x.stored(st), make([]term, len(x.kept.invs))
	if to := x.kept.to; to != nil {
		g.st[x.self] = store(g.st[x.self], x.this, con("s", x.self.Name, to.Name))
	}
	for i, inv := range x.kept.invs {
		out[i] = x.v.holdsOn(x.q, g, st.pc, inv.Body)
	}
	return out
}

// maxUnfold is how many recursive calls of pure functions expand in a row; a definition might not terminate, so
// deeper calls are arbitrary rather than defined by an equation that could be contradictory.
const maxUnfold = 4

// unknown is an arbitrary value of call e's type, a function of its arguments (they may be bound variables).
func (x *exec) unknown(e *CallExpr, args []term) term {
	if len(args) == 0 {
		return x.q.fresh(x.sortOf(e), e.Name)
	}
	sorts := make([]string, len(args))
	for i, p := range e.Pure.Params {
		sorts[i] = x.v.s.of(x.v.s.ty(p.Type), e.Pos)
	}
	return app(x.q.freshFun(sorts, x.sortOf(e), e.Name), args...)
}

// pick is a value the solver chooses at pos ($, choose, format, a foreign result) on paths where pc holds.
type pick struct {
	at       Pos
	term, pc term
	made     *MachineDecl // at a new, the kind it makes
	count    term         // and the next label's count there
	arg      term         // and its start's argument, when the payload has that sort
}

// choose is a fresh constant the solver picks for the expression at pos.
func (x *exec) choose(st *sstate, sort, hint string, pos Pos) term {
	c := x.q.fresh(sort, hint)
	x.q.picks = append(x.q.picks, pick{at: pos, term: c, pc: st.pc})
	return c
}

// enter marks f as being inlined until the returned func runs; inlining it again inside is recursion.
func (x *exec) enter(f *FunDecl) func() {
	calling := x.inlining().calling
	calling[f]++
	return func() {
		if calling[f]--; calling[f] == 0 {
			delete(calling, f)
		}
	}
}

func (x *exec) sortOf(e Expr) string { return x.v.s.of(x.v.prog.tys[e], e.pos()) }

// merge joins states reached on disjoint paths, each under its own pc.
func (x *exec) merge(states []*sstate) *sstate {
	switch len(states) {
	case 0:
		return nil
	case 1:
		return states[0]
	}
	pcs := make([]term, len(states))
	for i, s := range states {
		pcs[i] = s.pc
	}
	out := states[0].clone(or(pcs...))
	out.pc = x.q.define("Bool", "pc", out.pc)
	pick := func(sort, hint string, get func(*sstate) term) term {
		t := get(states[len(states)-1])
		same := true
		for i := len(states) - 2; i >= 0; i-- {
			v := get(states[i])
			same = same && v == t
			t = ite(states[i].pc, v, t)
		}
		if same {
			return get(states[0])
		}
		return x.q.define(sort, hint, t)
	}
	if slices.ContainsFunc(states, func(s *sstate) bool { return s.posted != nil }) {
		out.posted = pick("Bool", "posted", func(s *sstate) term { return cmp.Or(s.posted, smtFalse) })
	}
	g := out.g
	g.sent = pick(sortLabels, "sent", func(s *sstate) term { return s.g.sent })
	g.recv = pick(sortLabels, "recv", func(s *sstate) term { return s.g.recv })
	g.count = pick(sortInt, "count", func(s *sstate) term { return s.g.count })
	if g.known != nil {
		g.known = pick(sortKnown, "known", func(s *sstate) term { return s.g.known })
		g.past = pick(sortPast, "past", func(s *sstate) term { return s.g.past })
	}
	if out.knows != nil {
		out.knows = pick(sortLabels, "knows", func(s *sstate) term { return s.knows })
	}
	for _, sp := range x.v.s.specs() { // in order, as every map here: the same query text on every run
		g.spec[sp] = pick(sym("S", sp.Name), "spec", func(s *sstate) term { return s.g.spec[sp] })
		for _, f := range slices.Sorted(maps.Keys(g.svars[sp])) {
			g.svars[sp][f] = pick(x.v.varSort(sp, f), f, func(s *sstate) term { return s.g.svars[sp][f] })
		}
	}
	if r := out.run; r != nil { // also while a spec runs: deep runs of its code merge paths from all over the handler
		out.mstate = pick(sym("S", r.m.Name), "state", func(s *sstate) term { return s.mstate })
		for _, f := range slices.Sorted(maps.Keys(out.mfields)) {
			out.mfields[f] = pick(x.v.varSort(r.m, f), f, func(s *sstate) term { return s.mfields[f] })
		}
	}
	for _, l := range slices.Sorted(maps.Keys(out.locals)) {
		def := out.locals[l]
		out.locals[l] = pick(out.lsort[l], l, func(s *sstate) term {
			if v, ok := s.locals[l]; ok {
				return v
			}
			return def // a path without this local (another handler's, after a raise) doesn't read it
		})
	}
	return out
}

// unrollForeach runs a loop over machines in a finite world exactly: the body once per machine in the collection, in
// reference order.
func (x *exec) unrollForeach(st *sstate, s *ForeachStmt, n int, dom []term, start term, in func(r term) term) (*sstate, []exit) {
	cur := st
	var breaks []*sstate
	var out []exit
	visited := start
	if start == nil {
		visited = x.noneVisited(s)
	}
	for _, r := range dom {
		x.frames[n].after = store(visited, r, smtTrue) // a wait inside goes on with the machines after r
		visited = x.frames[n].after
		cond := in(r)
		if start != nil { // resumed: the machines visited before are done
			cond = and(cond, not(sel(start, r)))
		}
		c := x.q.define("Bool", "in", cond)
		it := cur.clone(and(cur.pc, c))
		x.assign(it, s.Item, r)
		next, brk, ex := x.iteration(it, s.Body)
		breaks, out = append(breaks, brk...), append(out, ex...)
		cur = x.merge(append(next, cur.clone(and(cur.pc, not(c)))))
	}
	return x.merge(append([]*sstate{cur}, breaks...)), out
}

// iteration runs a loop body: the states going on to the next iteration (off its end, or by continue), those
// breaking out, and the exits leaving the function.
func (x *exec) iteration(st *sstate, body Stmt) (next, breaks []*sstate, out []exit) {
	return split(x.stmt(st, body))
}

// split sorts how a loop's body ended: falling through or continuing runs it again, breaking leaves it.
func split(fall *sstate, exits []exit) (next, breaks []*sstate, out []exit) {
	if fall != nil {
		next = append(next, fall)
	}
	for _, e := range exits {
		switch {
		case e.brk:
			breaks = append(breaks, e.st)
		case e.cont:
			next = append(next, e.st)
		default:
			out = append(out, e)
		}
	}
	return next, breaks, out
}

// ---- statements ----

// block runs statements; fall is nil when every path left.
func (x *exec) stmt(st *sstate, s Stmt) (*sstate, []exit) {
	s = x.v.lowered(s)
	defer func(at Pos) { x.q.at = at }(x.q.at) // terms landed after it belong to the enclosing statement
	x.q.at = s.pos()
	type out struct {
		fall  *sstate
		exits []exit
	}
	r := deeper(&x.depth, func() out {
		fall, exits := x.stmt1(st, s)
		return out{fall, exits}
	})
	return r.fall, r.exits
}

func (x *exec) stmt1(st *sstate, s Stmt) (fall *sstate, exits []exit) {
	switch s := s.(type) {
	case *Block:
		return x.block(st, s, 0)
	case *VarStmt: // a local starts at its type's default each time its declaration runs, as in P
		t := x.v.s.ty(s.Type)
		for i, n := range s.Names {
			st.locals[s.local(i)] = x.defaultLocal(t, n, s.Pos)
		}
		return st, nil
	case *PrintStmt: // for its calls, and what may fail in it
		x.expr(st, s.X)
		return st, nil
	case *AssignStmt:
		x.assign(st, s.LHS, x.asUsed(st, s.RHS, x.v.prog.tys[s.LHS], useAssign, s.LHS))
	case *InsertStmt:
		t := x.v.prog.tys[s.Coll]
		c, k := x.expr(st, s.Coll), x.key(st, s.Key, t)
		switch t.kind {
		case kSet:
			x.put(st, s.Coll, t, c, k, smtTrue, true, s.Pos)
		case kMap:
			val := x.as(st, s.Val, t.elem)
			x.must(st, not(x.v.s.has(c, t, k, s.Pos)), whatNewKey, s.Pos)
			x.put(st, s.Coll, t, c, k, some(x.v.s.of(t.elem, s.Pos), val, x.v.s), true, s.Pos)
		case kSeq:
			x.assign(st, s.Coll, x.seqInsert(st, t, c, k, x.as(st, s.Val, t.elem), s.Pos))
		default:
			panic(unsupported(s.Pos, "+= on %s", t))
		}
	case *RemoveStmt:
		t := x.v.prog.tys[s.Coll]
		c, k := x.expr(st, s.Coll), x.key(st, s.Key, t)
		switch t.kind {
		case kSet:
			x.put(st, s.Coll, t, c, k, smtFalse, false, s.Pos)
		case kMap:
			x.put(st, s.Coll, t, c, k, none(x.v.s.of(t.elem, s.Pos), x.v.s), false, s.Pos)
		case kSeq:
			x.assign(st, s.Coll, x.seqRemove(st, t, c, k, s.Pos))
		default:
			panic(unsupported(s.Pos, "-= on %s", t))
		}
	case *IfStmt:
		var c term
		if nd, ok := s.Cond.(*NondetExpr); ok {
			c = x.choose(st, "Bool", "choice", nd.Pos)
		} else {
			c = x.q.define("Bool", "cond", x.expr(st, s.Cond))
		}
		thenSt, thenEx := x.stmt(st.clone(and(st.pc, c)), s.Then)
		elseSt, elseEx := st.clone(and(st.pc, not(c))), []exit(nil)
		if s.Else != nil {
			elseSt, elseEx = x.stmt(elseSt, s.Else)
		}
		var falls []*sstate
		for _, f := range []*sstate{thenSt, elseSt} {
			if f != nil {
				falls = append(falls, f)
			}
		}
		return x.merge(falls), append(thenEx, elseEx...)
	case *ForeachStmt:
		return x.foreach(st, s)
	case *WhileStmt:
		return x.while(st, s)
	case *BreakStmt:
		return nil, []exit{{st: st, brk: true}}
	case *ContinueStmt:
		return nil, []exit{{st: st, cont: true}}
	case *ReturnStmt:
		var ret term
		if s.X != nil {
			ret = x.asUsed(st, s.X, x.retTy(), useReturn, nil)
		}
		return nil, []exit{{st: st, ret: ret}}
	case *AssertStmt:
		x.assert(st, s)
	case *AssumeStmt:
		c := x.expr(st, s.Cond)
		if x.mayStop() {
			st.pc = x.q.define("Bool", "assumed", and(st.pc, c))
		} else {
			x.q.assume(implies(st.pc, c))
		}
	case *SendStmt:
		x.send(st, s)
	case *GotoStmt:
		var arg term
		if a := x.v.s.entryArg(s.Target); a != nil {
			if s.Payload == nil {
				arg = x.null(a, s.Pos)
			} else {
				arg = x.as(st, s.Payload, a)
			}
		}
		if st = x.transfer(st, &move{target: s.Target, arg: arg}, s.Pos); st == nil {
			return nil, nil
		}
		return nil, []exit{{st: st, leave: true}}
	case *ExprStmt:
		x.asUsed(st, s.X, nil, useDrop, nil)
	case *setTemp:
		t := x.v.prog.tys[s.t]
		st.lsort[s.t.Name] = x.v.s.of(t, s.t.Pos)
		x.assign(st, s.t, x.asUsed(st, s.x, t, useAssign, s.t))
	case *tailCall:
		args := make([]term, len(s.Args))
		for i, a := range s.Args {
			args[i] = x.as(st, a, x.v.s.ty(s.Fun.Params[i].Type))
		}
		x.declare(st, s.Fun.Body) // a new call's locals
		for i, p := range s.Fun.Params {
			st.locals[p.Name] = args[i]
		}
		return nil, []exit{{st: st, cont: true}}
	case *AnnounceStmt:
		x.join(st, x.eachEvent(st, s.Event, s.Payload, s.Pos, func(b *sstate, ev string, pay term) *sstate {
			x.observe(b, ev, pay, s.Pos)
			return b
		}))
	case *RaiseStmt:
		raised := x.merge(x.eachEvent(st, s.Event, s.Payload, s.Pos, func(b *sstate, ev string, pay term) *sstate {
			return x.raise(b, ev, pay, s.Pos)
		}))
		if raised == nil {
			return nil, nil
		}
		return nil, []exit{{st: raised, leave: true}}
	case *ReceiveStmt:
		return nil, []exit{{st: x.suspend(st, s), leave: true}}
	default:
		panic(unsupported(s.pos(), "this statement"))
	}
	return st, nil
}

// assign writes v to an l-value: a variable, or a field or entry of one, rebuilt up to the variable.
func (x *exec) assign(st *sstate, lv Expr, v term) {
	switch l := lv.(type) {
	case *IdentExpr:
		switch l.Kind {
		case Local:
			st.locals[l.local()] = x.q.define(st.lsort[l.local()], l.Name, v)
		case MachineVar:
			if x.self.Spec {
				st.g.svars[x.self][l.Name] = x.q.define(x.v.varSort(x.self, l.Name), l.Name, v)
			} else {
				st.mfields[l.Name] = x.q.define(x.v.varSort(x.self, l.Name), l.Name, v)
			}
		default:
			panic(unsupported(l.Pos, "assigning %s", l.Name))
		}
	case *FieldExpr, *TupleIdxExpr:
		var base Expr
		var i int
		if f, ok := l.(*FieldExpr); ok {
			base = f.X
			i = slices.Index(x.v.prog.tys[base].names, f.Name)
		} else {
			t := l.(*TupleIdxExpr)
			base, i = t.X, t.Idx
		}
		t := x.v.prog.tys[base]
		cur := x.expr(st, base)
		elems := make([]term, len(t.elems))
		for j := range t.elems {
			elems[j] = x.v.s.field(t, j, cur, lv.pos())
		}
		elems[i] = v
		x.assign(st, base, x.v.s.mkTuple(t, elems, lv.pos()))
	case *IndexExpr:
		t := x.v.prog.tys[l.X]
		cur := x.expr(st, l.X)
		switch t.kind {
		case kMap:
			x.put(st, l.X, t, cur, x.key(st, l.Idx, t), some(x.v.s.of(t.elem, l.Pos), v, x.v.s), true, l.Pos)
		case kSeq:
			x.assign(st, l.X, x.seqPut(st, t, cur, x.expr(st, l.Idx), v, l.Pos))
		default:
			panic(unsupported(l.Pos, "assigning into %s", t))
		}
	default:
		panic(unsupported(lv.pos(), "this assignment"))
	}
}

// send adds the label (target, event and payload, count) to sent and runs the specs observing the event.
func (x *exec) send(st *sstate, s *SendStmt) {
	target := x.expr(st, s.Target)
	_, this := s.Target.(*ThisExpr)
	if !this {
		x.must(st, not(eq(target, x.v.s.zero(x.v.prog.tys[s.Target], s.Pos))), whatTarget, s.Pos)
	}
	x.join(st, x.eachEvent(st, s.Event, s.Payload, s.Pos, func(b *sstate, ev string, pay term) *sstate {
		act := con("ev", ev)
		if pay != nil {
			act = app(sym("ev", ev), pay)
		}
		x.label(b, target, act)
		x.observe(b, ev, pay, s.Pos)
		return b
	}))
	if !this && len(x.v.s.specs()) > 0 {
		other := not(eq(target, x.this))
		if st.posted != nil {
			other = or(st.posted, other)
		}
		st.posted = other
	}
}

// eachEvent runs do on a path per event e may be (one, for a named event), with the payload as that event's; an
// event value must be one whose payload this fits, as P checks when it sends.
func (x *exec) eachEvent(st *sstate, e, payload Expr, at Pos, do func(b *sstate, ev string, pay term) *sstate) []*sstate {
	keep := func(b *sstate) []*sstate {
		if b == nil {
			return nil
		}
		return []*sstate{b}
	}
	if id, ok := e.(*IdentExpr); ok && id.Kind == Constant {
		var pay term
		if want := x.v.s.payload(id.Name); payload != nil && want != nil { // a payload of null is none
			pay = x.as(st, payload, want)
		}
		return keep(do(st, id.Name, pay))
	}
	v := x.q.define(sortLabel, "event", x.expr(st, e))
	var p term
	var pt *ty
	if payload != nil {
		p, pt = x.expr(st, payload), x.v.prog.tys[payload]
	}
	var outs []*sstate
	var fits, known []term
	for _, ev := range x.v.s.events() {
		known = append(known, isEvent(v, ev))
		want := x.v.s.payload(ev)
		if (want == nil) != (payload == nil) || want != nil && !fitsPayload(want, pt) {
			continue
		}
		is := isEvent(v, ev)
		fits = append(fits, is)
		b := st.clone(and(st.pc, is))
		var pay term
		if want != nil {
			pay = x.convert(b, p, pt, want, at)
		}
		outs = append(outs, keep(do(b, ev, pay))...)
	}
	isKnown := or(known...)
	x.must(st, isKnown, whatEvent, at) // null: no event, and P fails
	if len(fits) < len(x.v.s.events()) {
		x.q.assertion(implies(st.pc, implies(isKnown, or(fits...))), "the event takes this payload", at)
	}
	return outs
}

// fitsPayload says whether a payload of type from goes with an event whose payload is to, unwrapping or wrapping a
// one-element tuple as P does.
func fitsPayload(to, from *ty) bool {
	return assignable(to, from) || single(to) != nil && assignable(single(to), from) ||
		single(from) != nil && assignable(to, single(from))
}

// join makes st the join of the paths it split into; with none (no event fits), it stays as it was.
func (x *exec) join(st *sstate, paths []*sstate) {
	if m := x.merge(paths); m != nil {
		*st = *m
	}
}

// observe runs the specs observing ev.
func (x *exec) observe(st *sstate, ev string, pay term, at Pos) {
	observed := false
	for _, sp := range x.v.s.specs() {
		if slices.Contains(sp.Observes, ev) {
			if !observed && st.posted != nil && !x.logical { // not a program assertion: no interpreter run fails here
				x.q.oblige(implies(st.pc, not(st.posted)),
					"a spec observes "+ev+" after a send to another machine in the same step (the receiver may run first)", at, nil)
			}
			observed = true
			x.specHandle(st, sp, ev, pay, at)
		}
	}
}

// runsNothing says a state whose transition for ev is t, nil for none, takes ev without running code.
func runsNothing(t *Trans, ev string) bool {
	if t == nil {
		return ev == haltEvent
	}
	return t.Kind == Ignore
}

// raise ends the handler and has the machine take ev in its state at once; nil when every path aborts.
func (x *exec) raise(st *sstate, ev string, pay term, at Pos) *sstate {
	if x.inner {
		return nil
	}
	t := x.state.On[ev]
	switch {
	case runsNothing(t, ev):
		if t == nil {
			x.halts = append(x.halts, st.pc)
		}
		return st // to a proof the machine may take more, which only adds behaviours
	case t == nil: // the run fails there; the state stays as it was
		x.q.assertion(not(st.pc), whatRaised(x.self.Name, ev, x.state.Name), at)
		return st
	case t.Kind == Defer:
		x.q.assertion(not(st.pc), whatRaisedDeferred(ev, x.state.Name), at)
		return st
	}
	defer func(frames []kont) { x.frames = frames }(x.frames)
	x.frames = nil // the raising handler ends: a receive in the raised one resumes into that one alone
	return x.trans(st, t, pay, ev, at)
}

// label records a sent label and advances the count.
func (x *exec) label(st *sstate, to, act term) term {
	l := label(to, act, st.g.count)
	x.sends = append(x.sends, l)
	st.g.sent = x.q.define(sortLabels, "sent", store(st.g.sent, l, smtTrue))
	st.g.count = x.q.define(sortInt, "count", plus(st.g.count, 1))
	x.posts(st, l)
	return l
}

// assert runs s in st.
func (x *exec) assert(st *sstate, s *AssertStmt) {
	t := implies(st.pc, x.expr(st, s.Cond))
	x.q.assertion(t, whatAssertion, s.Pos)
	if !x.q.seeking { // past an assert the run has it, as P stops where one fails: a lemma for what follows
		x.q.assume(t)
	}
}

// passed is payload pay of event ev (nil for none) as type to: no payload passes null, as P does.
func (x *exec) passed(st *sstate, pay term, ev string, to *ty, pos Pos) term {
	if pay == nil {
		return x.null(to, pos)
	}
	return x.convert(st, pay, x.v.s.payload(ev), to, pos)
}

// null is null as type t, its default; a type without null has no encoding for it.
func (x *exec) null(t *ty, pos Pos) term {
	if !nullable(t) {
		panic(unsupported(pos, "null where %s is expected", t))
	}
	return x.v.s.zero(t, pos)
}

// trans runs a handler's transition t: a goto runs the state's exit, then the with function, then moves to t.Target.
func (x *exec) trans(st *sstate, t *Trans, pay term, ev string, pos Pos) *sstate {
	if t.Kind == Goto {
		var arg term
		if a := x.v.s.entryArg(t.Target); a != nil {
			arg = x.passed(st, pay, ev, a, pos)
		}
		return x.transfer(st, &move{target: t.Target, with: t.Fun, arg: arg, pay: pay, ev: ev}, pos)
	}
	if t.Fun != nil {
		st, _ = x.call(st, t.Fun, x.handlerArgs(st, t.Fun, pay, ev, pos), pos, dropped)
	}
	return st
}

// transfer runs a goto: the state's exit, then the with function, then the move to the target.
func (x *exec) transfer(st *sstate, mv *move, pos Pos) *sstate {
	if x.inner {
		return nil
	}
	if x.state != nil && x.state.Exit != nil {
		n := x.push(kont{move: mv})
		st, _ = x.call(st, x.state.Exit, nil, pos, dropped)
		x.pop(n)
	}
	return x.moveOn(st, mv, pos)
}

// moveOn is a goto once its state's exit ran: the with function, then the move.
func (x *exec) moveOn(st *sstate, mv *move, pos Pos) *sstate {
	if st != nil && mv.with != nil {
		after := *mv
		after.with = nil // ran
		n := x.push(kont{move: &after})
		st, _ = x.call(st, mv.with, x.handlerArgs(st, mv.with, mv.pay, mv.ev, pos), pos, dropped)
		x.pop(n)
	}
	if st != nil {
		st = x.gotoState(st, mv.target, mv.arg, pos)
	}
	return st
}

// gotoState moves the running machine to target and sends it the goto label, whose entry runs as its own step; a
// spec runs target's entry at once.
func (x *exec) gotoState(st *sstate, target *StateDecl, arg term, pos Pos) *sstate {
	if x.self.Spec {
		st.g.spec[x.self] = con("s", x.self.Name, target.Name)
		enters(st.g.svars[x.self], target)
		return x.specEnter(st, target, arg, pos)
	}
	x.gotos = append(x.gotos, x.label(st, x.this, gotoAct(x.self, target, arg)))
	st.mstate = con("s", x.self.Name, target.Name)
	return st
}

// specEnter runs the spec's entry of target, given arg: the state after it, on whichever path, its own gotos taken.
func (x *exec) specEnter(st *sstate, target *StateDecl, arg term, pos Pos) *sstate {
	f := target.Entry
	if f == nil {
		return st
	}
	if x.entering[target] || x.enough(len(x.entering)) { // entries going round: the spec may end anyhow
		x.endless(st, smtTrue, "the gotos of "+x.self.Name+"'s entries come to an end", pos)
		out := st.clone(x.summarized(st.pc))
		out.g.spec[x.self] = x.q.fresh(sym("S", x.self.Name), "state")
		for _, v := range slices.Sorted(maps.Keys(out.g.svars[x.self])) {
			out.g.svars[x.self][v] = x.anyOf(x.v.varTy(x.self, v), x.v.varSort(x.self, v), v)
		}
		return x.deepEntry(out, target, pos)
	}
	entering := maps.Clone(x.entering)
	if entering == nil {
		entering = map[*StateDecl]bool{}
	}
	entering[target] = true
	e := x.nested(x.self, target, entering)
	var args []term
	if len(f.Params) == 1 {
		args = []term{arg}
	}
	out, _ := e.call(st, f, args, pos, dropped)
	paths := e.ended()
	if out != nil {
		paths = append(paths, out)
	}
	if len(paths) == 0 {
		return nil
	}
	for _, p := range paths { // the handler's locals, dead after its goto
		p.locals, p.lsort = st.locals, st.lsort
	}
	return x.merge(paths)
}

// specHandle runs spec sp's handler for ev in whichever state it is in.
func (x *exec) specHandle(st *sstate, sp *MachineDecl, ev string, pay term, pos Pos) {
	var branches []*sstate
	var handled []term
	for _, s := range sp.States {
		t := s.On[ev]
		in := eq(st.g.spec[sp], con("s", sp.Name, s.Name))
		if t == nil && ev != haltEvent { // the run fails there; the spec stays as it was
			x.q.assertion(not(and(st.pc, in)), neverReceives(sp, s, ev), s.Pos)
		}
		if t == nil || t.Kind == Defer || t.Kind == Ignore {
			continue
		}
		handled = append(handled, in)
		b := st.clone(and(st.pc, in))
		inner := x.nested(sp, s, x.entering)
		if b = inner.trans(b, t, pay, ev, pos); b != nil {
			branches = append(branches, b)
		}
		branches = append(branches, inner.ended()...) // a goto inside the spec's handler only ends that handler
	}
	if len(handled) == 0 {
		return
	}
	branches = append(branches, st.clone(and(st.pc, not(or(handled...)))))
	for _, b := range branches { // the spec ran in its own frame: its locals, of other types, aren't merged
		b.locals, b.lsort, b.mfields, b.mstate = st.locals, st.lsort, st.mfields, st.mstate
	}
	*st = *x.merge(branches)
}

// nullable says whether null is a value of type t: its default is null.
func nullable(t *ty) bool {
	return t.kind == kMachine || t.kind == kEvent || t.kind == kForeign || t.kind == kAny || t.kind == kPerm
}

// as encodes e as type to.
func (x *exec) as(st *sstate, e Expr, to *ty) term {
	return x.convert(st, x.expr(st, e), x.v.prog.tys[e], to, e.pos())
}

// intOp is an integer operator as Go computes it: / and % truncate toward zero, and dividing by zero fails.
func (x *exec) intOp(st *sstate, op string, l, r term, pos Pos) term {
	switch op {
	case "/", "%":
		if n, ok := litInt(r); !ok || n == 0 { // a literal divisor needs no check
			x.q.assertion(implies(st.pc, not(eq(r, atom("0")))), whatDivisor, pos)
		}
		l, r = x.q.define(sortInt, "num", l), x.q.define(sortInt, "den", r)
		q := ite(app(">=", l, atom("0")), app("div", l, r), app("-", app("div", app("-", l), r)))
		if op == "/" {
			return q
		}
		return app("-", l, app("*", r, q))
	}
	return app(op, l, r)
}

var fpOps = map[string]string{"+": "add", "-": "sub", "*": "mul", "/": "div", "<": "lt", "<=": "leq", ">": "gt", ">=": "geq"}

// floatOp is a double operator as Go computes it, rounding to nearest even; % is Go's math.Mod.
func floatOp(op string, l, r term) term {
	switch op {
	case "+", "-", "*", "/":
		return app("fp."+fpOps[op], atom("RNE"), l, r)
	case "<", "<=", ">", ">=":
		return app("fp."+fpOps[op], l, r)
	}
	// x - y*trunc(x/y), exact, so the real result converts back without rounding; it keeps x's sign when zero
	lr, rr := app("fp.to_real", l), app("fp.to_real", r)
	quo := app("/", lr, rr)
	trunc := ite(app(">=", quo, atom("0.0")), app("to_real", app("to_int", quo)),
		app("-", app("to_real", app("to_int", app("-", quo)))))
	rem := app("-", lr, app("*", rr, trunc))
	zero := ite(app("fp.isNegative", l), atom("(_ -zero 11 53)"), atom("(_ +zero 11 53)"))
	finite := ite(eq(rem, atom("0.0")), zero, app("(_ to_fp 11 53)", atom("RNE"), rem))
	nan := or(app("fp.isNaN", l), app("fp.isNaN", r), app("fp.isInfinite", l), app("fp.isZero", r))
	return ite(nan, atom("(_ NaN 11 53)"), ite(app("fp.isInfinite", r), l, finite))
}

// elemOf is what in looks for in a collection of type t: a seq's or set's element, a map's key.
func elemOf(t *ty) *ty {
	if t.kind == kMap {
		return t.key
	}
	return t.elem
}

// key is e as what indexes a collection of type t: a seq's index, a set's element or map's key as an array index.
func (x *exec) key(st *sstate, e Expr, t *ty) term {
	if t.kind == kSeq {
		return x.as(st, e, &ty{kind: kInt})
	}
	return x.v.s.toKey(keyOf(t), x.as(st, e, keyOf(t)), e.pos())
}

// convert is v of type from as type to (nil: as it is), where P assigns one to the other.
func (x *exec) convert(st *sstate, v term, from, to *ty, pos Pos) term {
	if to == nil {
		return v
	}
	val := x.like(v, from, to, pos)
	x.kindly(st, val, from, to, pos)
	return val
}

// like re-encodes v of type from as type to, to compare it with values of that type.
func (x *exec) like(v term, from, to *ty, pos Pos) term {
	if from == to && v != nil { // nil: of a call without a result, which cast makes null
		return v
	}
	_, val := x.v.s.cast(v, from, to, pos)
	return val
}

// to is P's to: an enum's number, or the value itself where the sort doesn't change.
func (x *exec) to(st *sstate, e *CastExpr) term {
	from, to := x.v.prog.tys[e.X], x.v.prog.tys[e]
	v := x.expr(st, e.X)
	switch {
	case x.sortOf(e.X) == x.sortOf(e):
		x.kindly(st, v, from, to, e.Pos)
		return v
	case from.kind == kEnum:
		en := from.enum
		out := intLit(en.Values[len(en.Elems)-1])
		for i := len(en.Elems) - 2; i >= 0; i-- {
			out = ite(eq(v, con("e", en.Name, en.Elems[i])), intLit(en.Values[i]), out)
		}
		return out
	case from.kind == kInt && to.kind == kFloat:
		return app("(_ to_fp 11 53)", atom("RNE"), app("to_real", v))
	case from.kind == kFloat && to.kind == kInt: // Go truncates toward zero
		return app("to_int", app("fp.to_real", app("fp.roundToIntegral", atom("RTZ"), v)))
	}
	panic(unsupported(e.Pos, "%s to %s", from, to))
}

// handlerArgs passes event ev's payload, encoded as pay, to handler f.
func (x *exec) handlerArgs(st *sstate, f *FunDecl, pay term, ev string, pos Pos) []term {
	if len(f.Params) != 1 {
		return nil
	}
	return []term{x.passed(st, pay, ev, x.v.s.ty(f.Params[0].Type), pos)}
}

// call inlines f: its parameters are args, its other locals start as their declarations set them. It returns the state after it and
// its result; use is what the caller does with that, nil inside a larger expression.
func (x *exec) call(st *sstate, f *FunDecl, args []term, pos Pos, use *callUse) (*sstate, term) {
	if x.deep.has(deepCode{self: x.self, code: f}) {
		return x.recurse(st, f, args, pos, use)
	}
	if in := x.inlining(); in.calling[f] > 0 { // recursion: inlined while shallow, as a summary beyond
		if in.calling[f] > x.v.unrolls || in.recursed >= 4*x.v.unrolls {
			return x.recurse(st, f, args, pos, use)
		}
		in.recursed++
	}
	return x.inline(st, f, args, pos, use)
}

// called is st as f's body begins, called with args.
func (x *exec) called(st *sstate, f *FunDecl, args []term, pos Pos) *sstate {
	body := st.clone(st.pc)
	body.locals, body.lsort = map[string]term{}, map[string]string{}
	for i, p := range f.Params {
		body.locals[p.Name] = args[i]
		body.lsort[p.Name] = x.v.s.of(x.v.s.ty(p.Type), pos)
	}
	return body
}

// inline is call without a look at how deep the recursion is.
func (x *exec) inline(st *sstate, f *FunDecl, args []term, pos Pos, use *callUse) (*sstate, term) {
	defer x.enter(f)()
	defer x.pop(len(x.frames))
	caller, callerSort := st.locals, st.lsort
	x.frames = append(x.frames, kont{call: &callFrame{f: f, use: use, locals: caller, lsort: callerSort}})
	body := x.called(st, f, args, pos)
	code := f.Body
	if loop := x.v.s.tailLoop(f); loop != nil && x.v.modified(f.Body).leaves { // inlining it never ends
		code = loop
	}
	x.declare(body, code)
	fall, exits := x.stmt(body, code)
	out, ret := x.returned(f, fall, exits, pos)
	if out != nil {
		out.locals, out.lsort = caller, callerSort
		x.framed(st, out, x.v.modified(f.Body), pos)
	}
	return out, ret
}

// defaultLocal is a fresh local n of type t at its default. An empty set or map is said by a quantifier: as a
// constant array boxed into another collection's keys, it sends cvc5 out of memory.
func (x *exec) defaultLocal(t *ty, n string, pos Pos) term {
	sort := x.v.s.of(t, pos)
	if t.kind != kSet && t.kind != kMap {
		return x.q.define(sort, n, x.v.s.zero(t, pos))
	}
	if c, ok := x.q.empties[sort]; ok {
		return c
	}
	c := x.q.fresh(sort, "empty")
	x.q.assume(isEmpty(c, sort))
	if x.q.empties == nil {
		x.q.empties = map[string]term{}
	}
	x.q.empties[sort] = c
	return c
}

// declare gives the locals body declares arbitrary values, as at its function's entry.
func (x *exec) declare(st *sstate, body Stmt) {
	eachVar(body, func(v *VarStmt) {
		t := x.v.s.ty(v.Type)
		sort := x.v.s.of(t, v.Pos)
		for i, name := range v.Names {
			n := v.local(i)
			st.lsort[n] = sort
			st.locals[n] = x.q.fresh(sort, name)
			x.kinded(t, st.locals[n])
		}
	})
}

// kinded assumes v holds only what a variable of type t can: machines of t's kinds or null, and events that are no
// messages. Nothing for a type holding neither (or t nil).
func (x *exec) kinded(t *ty, v term) {
	if (hasMachine(t) || hasKind(t, kEvent)) && x.self != nil {
		x.q.assume(x.v.typed(t, v, true, x.self.Pos))
	}
}

// returned is how function f's body ended: the paths returning merged, with the value returned; the paths leaving
// the handler go to x.leaves.
func (x *exec) returned(f *FunDecl, fall *sstate, exits []exit, pos Pos) (*sstate, term) {
	var rets []*sstate
	var vals []term
	if fall != nil {
		rets = append(rets, fall)
		vals = append(vals, nil)
	}
	for _, e := range exits {
		if e.leave {
			x.leaves = append(x.leaves, e.st)
			continue
		}
		rets = append(rets, e.st)
		vals = append(vals, e.ret)
	}
	out := x.merge(rets)
	if out == nil || f.Ret == nil {
		return out, nil
	}
	sort := x.v.s.of(x.v.s.ty(f.Ret), pos)
	ret := vals[len(vals)-1]
	if ret == nil {
		ret = x.q.fresh(sort, "noreturn")
	}
	for i := len(rets) - 2; i >= 0; i-- {
		if vals[i] != nil {
			ret = ite(rets[i].pc, vals[i], ret)
		}
	}
	return out, x.q.define(sort, f.Name, ret)
}

// anyOf is any value of type t that a program can hold: a seq well formed, a machine of its kind.
func (x *exec) anyOf(t *ty, sort, hint string) term {
	v := x.q.fresh(sort, hint)
	x.q.assume(x.v.s.wellFormedAs(sort, v))
	x.kinded(t, v)
	return v
}

// havoc is st with everything that code modifying mod may change arbitrary.
func (x *exec) havoc(st *sstate, mod modified) *sstate {
	head := st.clone(x.summarized(st.pc))
	field := func(m *MachineDecl, f string) term { return x.anyOf(x.v.varTy(m, f), x.v.varSort(m, f), f) }
	fields := head.mfields
	if x.self.Spec {
		fields = head.g.svars[x.self]
	}
	for _, n := range slices.Sorted(maps.Keys(mod.locals)) {
		if _, ok := head.locals[n]; ok {
			head.locals[n] = x.anyOf(mod.locals[n], head.lsort[n], n)
		}
	}
	for _, f := range slices.Sorted(maps.Keys(mod.fields)) {
		fields[f] = field(x.self, f)
	}
	if mod.state && !x.self.Spec {
		head.mstate = x.q.fresh(sym("S", x.self.Name), "state")
	}
	if mod.sends {
		if len(x.v.s.specs()) > 0 {
			head.posted = x.q.fresh("Bool", "posted")
		}
		head.g.sent = x.q.fresh(sortLabels, "sent")
		head.g.count = x.q.fresh(sortInt, "count")
		for _, sp := range x.v.s.specs() {
			if !mod.observed(sp) {
				continue
			}
			head.g.spec[sp] = x.q.fresh(sym("S", sp.Name), "spec")
			for _, f := range slices.Sorted(maps.Keys(head.g.svars[sp])) {
				head.g.svars[sp][f] = field(sp, f)
			}
		}
		x.forgets(st, head)
	}
	return head
}

// loop runs a loop the verifier can't unroll as its invariants say. invs(state, progress) holds on entry (at start),
// and after an iteration from an arbitrary head where it holds (at at, then next); test says at the head whether an
// iteration runs (with item set to val) or the loop is done. The loop ends at such a head where it is done, or where
// its iteration breaks; the handler's end asserts that some path ends. A loop without invariants of its own (bare)
// keeps the step's where they held on entry: the havoc forgets the rest.
// mod is what test and body may change.
func (x *exec) loop(st *sstate, body Stmt, mod modified, item *IdentExpr, val term, pos Pos, bare bool,
	invs func(*sstate, term) term, start, at, next term, test func(head *sstate) (more, done term)) (*sstate, []exit) {
	all := func(n *sstate, at term) term {
		t := invs(n, at)
		if mod.sends {
			t = and(t, x.network(n))
		}
		return t
	}
	if t := all(st, start); t != smtTrue {
		x.q.oblige(implies(st.pc, t), "loop invariant on entry", pos, nil)
	}
	var held term // the step's invariants on entry, if kept
	if bare && x.kept != nil {
		x.q.loops = append(x.q.loops, loopAt{pos, len(x.q.obs)})
		if len(x.kept.invs) > 0 {
			held = x.q.define("Bool", "held", and(x.keptAt(st)...))
		}
	}
	head := x.havoc(st, mod)
	if t := all(head, at); t != smtTrue {
		x.q.assume(implies(st.pc, t))
	}
	if held != nil {
		x.q.assume(implies(and(st.pc, held), and(x.keptAt(head)...)))
	}
	from := head.clone(head.pc)
	more, done := test(head)
	iter := head.clone(and(head.pc, more))
	if item != nil {
		x.assign(iter, item, val)
	}
	nexts, breaks, out := x.iteration(iter, body)
	if n := x.merge(nexts); n != nil {
		x.framed(from, n, mod, pos)
		if t := all(n, next); t != smtTrue {
			x.q.oblige(implies(n.pc, t), "loop invariant after an iteration", pos, nil)
		}
		if held != nil {
			from, kept := and(n.pc, held), x.keptAt(n)
			if x.kept.split {
				for i, t := range kept {
					x.q.obligeKeeps(implies(from, t), "invariant "+x.kept.invs[i].Name+" kept by a loop's iteration", pos, int16(i+1))
				}
			} else {
				x.q.obligeKeeps(implies(from, and(kept...)), "the step's invariants kept by a loop's iteration", pos, keepsAll)
			}
		}
	}
	return x.merge(append([]*sstate{head.clone(and(head.pc, done))}, breaks...)), out
}

// framed stops the proof where code that took from to to changed more than mod, which havoc goes by: the proof would go
// on as if that had stayed the same.
func (x *exec) framed(from, to *sstate, mod modified, pos Pos) {
	if x.self == nil {
		return
	}
	same := func(ok bool, what string) {
		if !ok {
			panic(internalAt(pos, "verify missed that %s changes here", what))
		}
	}
	for n, t := range from.locals {
		_, known := mod.locals[n]
		same(to.locals[n] == t || known || strings.HasPrefix(n, tempName), n) // a temporary is set before it is read
	}
	was, is := from.mfields, to.mfields
	if x.self.Spec {
		was, is = from.g.svars[x.self], to.g.svars[x.self]
	}
	for f, t := range was {
		same(is[f] == t || mod.fields[f], f)
	}
	same(to.mstate == from.mstate || mod.state, "the state")
	same(to.g.sent == from.g.sent && to.g.count == from.g.count && to.posted == from.posted || mod.sends, "what is sent")
	same(to.g.known == from.g.known && to.g.past == from.g.past && to.knows == from.knows || mod.sends, "what was sent before what")
	same(to.g.recv == from.g.recv, "what is received")
	for _, sp := range x.v.s.specs() {
		vars := sp == x.self || maps.Equal(to.g.svars[sp], from.g.svars[sp])
		same(vars && to.g.spec[sp] == from.g.spec[sp] || mod.observed(sp), sp.Name)
	}
}

// noInvs is a loop without invariants.
func noInvs(*sstate, term) term { return smtTrue }

// while has no invariants in P: after it, the verifier knows only how it ended.
func (x *exec) while(st *sstate, s *WhileStmt) (*sstate, []exit) {
	defer x.pop(x.push(kont{loop: s}))
	cond := func(head *sstate) (term, term) {
		c := x.q.define("Bool", "cond", x.expr(head, s.Cond))
		return c, not(c)
	}
	// The first iterations run exactly, from st itself: a loop done within them keeps its effect, and a body that
	// waits or leaves needs no invariant to do so.
	least := 0
	if x.v.modified(s).leaves { // its condition's calls too
		least = 1
	}
	n, leave := x.exactly(least, s.Pos)
	defer leave()
	u := unrolled{x: x}
	cur := st
	for range n {
		more, done := cond(cur)
		if cur = u.iterate(cur, more, done, s.Body, nil, nil); cur == nil {
			return u.finish(nil, nil)
		}
	}
	if x.v.short[s.Pos] {
		_, done := cond(cur)
		return u.finish(x.over(cur, done, s.Pos), nil)
	}
	if len(x.q.measures) > 0 {
		more, _ := cond(cur.clone(cur.pc))
		x.endless(cur, more, fmt.Sprintf("this loop is over after %s", plural(n, "iteration")), s.Pos)
	}
	return u.finish(x.loop(cur, s.Body, x.v.modified(s), nil, nil, s.Pos, true, noInvs, nil, nil, nil, cond))
}

// exactly is how many iterations the loop at pos runs exactly, at least least: Unroll, but one of a short loop, and
// fewer inside other loops' exact iterations once their copies multiply past (Unroll+1)^2. leave ends the loop's share.
func (x *exec) exactly(least int, pos Pos) (n int, leave func()) {
	in := x.inlining()
	copies := in.copies
	n = max(least, min(x.v.unrolls, (x.v.unrolls+1)*(x.v.unrolls+1)/copies-1))
	if x.v.short[pos] {
		n = 1
	}
	in.copies = copies * (n + 1)
	return n, func() { in.copies = copies }
}

// over is st past the short loop at pos after its exact iteration; keepLoops proves done.
func (x *exec) over(st *sstate, done term, pos Pos) *sstate {
	x.q.obligeKeeps(implies(st.pc, done), "the loop is over after an iteration", pos, keepsShort)
	return st.clone(and(st.pc, done))
}

// unrolled gathers a loop's exact iterations: the states that leave it and the exits.
type unrolled struct {
	x    *exec
	ends []*sstate
	outs []exit
}

// iterate runs body once from cur under more, with item at val if any; done leaves the loop there. It returns the
// state the next iteration starts from, nil if none.
func (u *unrolled) iterate(cur *sstate, more, done term, body Stmt, item *IdentExpr, val term) *sstate {
	x := u.x
	it := cur.clone(and(cur.pc, more))
	if item != nil {
		x.assign(it, item, val)
	}
	nexts, brk, ex := x.iteration(it, body)
	u.ends, u.outs = append(append(u.ends, cur.clone(and(cur.pc, done))), brk...), append(u.outs, ex...)
	return x.merge(nexts)
}

// finish ends the loop with the rest of it, rest and ex, after the exact iterations.
func (u *unrolled) finish(rest *sstate, ex []exit) (*sstate, []exit) {
	if rest != nil {
		u.ends = append(u.ends, rest)
	}
	return u.x.merge(u.ends), append(u.outs, ex...)
}

// foreach visits each element once; in a finite world, a loop over machines runs exactly.
func (x *exec) foreach(st *sstate, s *ForeachStmt) (*sstate, []exit) {
	coll := eachColl(s)
	val := x.q.define(x.sortOf(coll), "coll", x.expr(st, coll))
	ct, item := x.v.prog.tys[coll], x.v.prog.tys[s.Item]
	taken := *ct // as what the loop's variable takes its elements for
	if ct.kind == kMap {
		taken.key = item
	} else {
		taken.elem = item
	}
	if x.v.recast(ct, &taken) {
		x.convert(st, val, ct, &taken, s.Pos)
	}
	return x.eachFrom(st, s, val, nil)
}

// eachColl is the collection s iterates: a map for its keys.
func eachColl(s *ForeachStmt) Expr {
	if c, ok := s.Coll.(*CallExpr); ok && c.Name == builtinKeys {
		return c.Args[0]
	}
	return s.Coll
}

// progressSort is the sort of how far s's iterations got: an index, or the elements visited.
// noneVisited is set or map foreach s's progress before its first iteration.
func (x *exec) noneVisited(s *ForeachStmt) term {
	return app("(as const "+x.progressSort(s)+")", smtFalse)
}

func (x *exec) progressSort(s *ForeachStmt) string {
	ct := x.v.prog.tys[eachColl(s)]
	if ct.kind == kSeq {
		return sortInt
	}
	return "(Array " + x.v.s.keySort(keyOf(ct), s.Pos) + " Bool)"
}

// eachFrom runs s's iterations over collV from progress start (nil for none yet), unrolled over a finite world's
// machines.
func (x *exec) eachFrom(st *sstate, s *ForeachStmt, collV, start term) (*sstate, []exit) {
	n := x.push(kont{each: s, coll: collV})
	defer x.pop(n)
	ct := x.v.prog.tys[eachColl(s)]
	var entry *sstate // for old(x); resumed, the loop's start is gone
	if s.UsesOld && start == nil {
		entry = st.clone(st.pc)
	}
	own := func(n *sstate, progress term) term {
		saved := x.entry
		x.entry = entry
		defer func() { x.entry = saved }()
		parts := []term{progress}
		for _, inv := range s.Invariants {
			parts = append(parts, x.expr(n, inv))
		}
		return and(parts...)
	}
	// Without invariants of its own, the first iterations run exactly; the rest as the loop the invariants say.
	unrolls, bare := 0, len(s.Invariants) == 0
	if bare {
		var leave func()
		unrolls, leave = x.exactly(0, s.Pos)
		defer leave()
	}
	short := bare && x.v.short[s.Pos]
	u := unrolled{x: x}
	// iterate runs one exact iteration, with progress after: a wait inside goes on from there
	iterate := func(cur *sstate, more, done, val, after term) *sstate {
		x.frames[n].after = after
		return u.iterate(cur, more, done, s.Body, s.Item, val)
	}
	if ct.kind == kSeq { // in order: the first i elements visited
		size := x.v.s.seqLen(ct, collV, s.Pos)
		bounds := func(at term) term { return and(app("<=", atom("0"), at), app("<=", at, size)) }
		invs := func(st *sstate, at term) term { return own(st, bounds(at)) }
		if start == nil {
			start = atom("0")
		} else { // resumed: the progress saved was in bounds, as every iteration keeps it
			x.q.assume(implies(st.pc, bounds(start)))
		}
		cur := st
		for range unrolls {
			more := x.q.define("Bool", "more", app("<", start, size))
			val := x.like(x.v.s.seqAt(ct, collV, start, s.Pos), ct.elem, x.v.prog.tys[s.Item], s.Pos)
			next := x.q.define(sortInt, "index", plus(start, 1))
			if cur = iterate(cur, more, not(more), val, next); cur == nil {
				return u.finish(nil, nil)
			}
			start = next
		}
		if short {
			return u.finish(x.over(cur, not(app("<", start, size)), s.Pos), nil)
		}
		i := x.q.fresh(sortInt, "index")
		more := app("<", i, size)
		val := x.like(x.v.s.seqAt(ct, collV, i, s.Pos), ct.elem, x.v.prog.tys[s.Item], s.Pos)
		x.frames[n].after = plus(i, 1)
		return u.finish(x.loop(cur, s.Body, x.v.modified(s), s.Item, val, s.Pos, bare, invs, start, i, x.frames[n].after,
			func(*sstate) (term, term) { return more, not(more) }))
	}
	var elem string
	switch ct.kind {
	case kSet, kMap:
		elem = x.v.s.keySort(keyOf(ct), s.Pos)
	default:
		panic(unsupported(s.Pos, "foreach over %s", ct))
	}
	inCol := func(c, item term) term { return x.v.s.has(c, ct, item, s.Pos) }
	if dom := x.v.domain(elem); dom != nil {
		return x.unrollForeach(st, s, n, dom, start, func(r term) term { return inCol(collV, r) })
	}
	y := boundVar("x")
	bounds := func(visited term) term { return forall(y, elem, implies(sel(visited, y), inCol(collV, y))) }
	invs := func(n *sstate, visited term) term { // visited: the elements done
		defer n.bind(loopVisited, visited)()
		return own(n, bounds(visited))
	}
	all := collV // every element visited: for a map, visited is its key set
	if ct.kind == kMap {
		all = x.q.fresh(x.progressSort(s), "keys")
		x.q.assume(forall(y, elem, eq(sel(all, y), inCol(collV, y))))
	}
	// step is an iteration from visited: whether every element is visited, whether one, item, is next, its value
	step := func(visited term) (done, more, val, item term) {
		item = x.q.fresh(elem, "item")
		done = x.q.define("Bool", "done", eq(visited, all))
		more = and(not(done), inCol(collV, item), not(sel(visited, item)))
		val = x.like(x.v.s.fromKey(keyOf(ct), item, s.Pos), keyOf(ct), x.v.prog.tys[s.Item], s.Pos)
		x.formed(st, x.v.prog.tys[s.Item], val, s.Pos) // an element, as choose's: proofs don't type sets' elements
		return done, more, val, item
	}
	if start == nil {
		start = x.noneVisited(s)
	} else {
		x.q.assume(implies(st.pc, bounds(start)))
	}
	cur := st
	for range unrolls {
		done, more, val, item := step(start)
		next := x.q.define(x.progressSort(s), "visited", store(start, item, smtTrue))
		if cur = iterate(cur, more, done, val, next); cur == nil {
			return u.finish(nil, nil)
		}
		start = next
	}
	if short {
		return u.finish(x.over(cur, eq(start, all), s.Pos), nil)
	}
	visited := x.q.fresh(x.progressSort(s), "visited")
	done, more, val, item := step(visited)
	x.frames[n].after = store(visited, item, smtTrue)
	return u.finish(x.loop(cur, s.Body, x.v.modified(s), s.Item, val, s.Pos, bare, invs, start, visited, x.frames[n].after,
		func(*sstate) (term, term) { return more, done }))
}

// ---- expressions ----

func (x *exec) expr(st *sstate, e Expr) term {
	v := deeper(&x.depth, func() term { return x.expr1(st, e) })
	switch e.(type) {
	case *IndexExpr, *TupleIdxExpr, *FieldExpr:
		x.formed(st, x.v.prog.tys[e], v, e.pos())
	}
	return v
}

// readAs is a value read, and whether it has events that the program holds: they are no messages, unlike a proof's.
type readAs struct {
	v    term
	held bool
}

// formed assumes v, read out of a collection, tuple or machine, is one a program can hold, which nothing says of a value in a
// map of seqs. After a recast, only on st's paths: one that isn't run may give any machine.
func (x *exec) formed(st *sstate, t *ty, v term, pos Pos) {
	x.formedBy(st, t, v, func(held bool) term { return x.v.typed(t, v, held, pos) })
}

// formedBy is formed with the rule that says so.
func (x *exec) formedBy(st *sstate, t *ty, v term, rule func(held bool) term) {
	if t == nil || x.q.binders > 0 || len(v.free) > 0 {
		return
	}
	on := smtTrue
	if x.q.recast {
		on = st.pc
	}
	read := readAs{v, !x.logical && hasKind(t, kEvent, kAny)}
	if said, ok := x.q.formed[read]; ok && (said == smtTrue || said == on) {
		return
	}
	if f := rule(read.held); f != smtTrue {
		if x.q.formed == nil {
			x.q.formed = map[readAs]term{}
		}
		x.q.formed[read] = on
		x.q.assume(implies(on, f))
	}
}

// typed is sorts.typed; in a finite world, but for seqs and for sets and maps over unbounded sorts, which boundKeys
// types as it spells them out, and with the machines that sets hold and maps are keyed by typed too.
func (v *verifier) typed(t *ty, x term, held bool, pos Pos) term {
	if v.finite == 0 || t.kind == kPerm || t.kind == kEvent {
		return v.s.typed(t, x, held, pos)
	}
	var out []term
	switch t.kind {
	case kTuple, kNamed:
		for i, e := range t.elems {
			out = append(out, v.typed(e, v.s.field(t, i, x, pos), held, pos))
		}
	case kSet, kMap:
		if v.s.keySort(keyOf(t), pos) != sortM {
			break
		}
		for _, r := range v.domain(sortM) {
			is := v.typed(keyOf(t), r, held, pos)
			if t.kind == kMap {
				is = and(is, v.typed(t.elem, optVal(v.s.of(t.elem, pos), sel(x, r), v.s), held, pos))
			}
			if is != smtTrue {
				out = append(out, implies(v.s.has(x, t, r, pos), is))
			}
		}
	case kAny: // the types it wraps are all known once worlds are encoded; of a nested one's, those that boundKeys keeps
		for _, w := range v.s.anys.list {
			if t != tyNested || !w.holdsOthers() {
				out = append(out, v.unwrapped(w, x, held, pos))
			}
		}
	default: // its sort says it all
	}
	return and(out...)
}

// unwrapped says that the value of type t that x, an any, wraps is one a program can hold, and not t's null, as any has its own.
// If x wraps none, that value is arbitrary, so this rules out no x.
func (v *verifier) unwrapped(t *ty, x term, held bool, pos Pos) term {
	_, _, un := v.s.wrap(t, pos)
	val := app(un, x)
	f := v.typed(t, val, held, pos)
	if nullable(t) {
		f = and(f, not(eq(val, v.s.zero(t, pos))))
	}
	return f
}

func (x *exec) expr1(st *sstate, e Expr) term {
	switch e := e.(type) {
	case *LitExpr:
		switch v := e.V.(type) {
		case IntV:
			return intLit(int64(v))
		case BoolV:
			if v {
				return smtTrue
			}
			return smtFalse
		case StrV:
			return strLit(string(v), e.Pos)
		case FloatV:
			return floatLit(float64(v))
		case NullV: // convert makes it the default of the type it stands for
			return x.v.s.zero(&ty{kind: kNull}, e.Pos)
		}
		panic(unsupported(e.Pos, "the literal %s", e.V))
	case *IdentExpr:
		switch e.Kind {
		case Local:
			if v, ok := st.locals[e.local()]; ok {
				return v
			}
		case MachineVar:
			if x.self.Spec {
				return st.g.svars[x.self][e.Name]
			}
			return st.mfields[e.Name]
		case Bound:
			if t, ok := st.bound[e.Name]; ok {
				return t
			}
			panic(internalAt(e.Pos, "%s isn't bound here", e.Name))
		case Constant:
			switch v := e.Const.(type) {
			case EnumV:
				return con("e", v.Enum.Name, v.Enum.Elems[v.I])
			case EventV:
				return x.v.s.eventVal(string(v), e.Pos)
			}
		case GlobalParam: // any value a test may give it
			x.v.s.params.add(e.Name, x.sortOf(e))
			return con("param", e.Name)
		default:
		}
		panic(unsupported(e.Pos, "the name %s here", e.Name))
	case *ThisExpr:
		if x.this == nil {
			panic(unsupported(e.Pos, "this outside a machine"))
		}
		return x.this
	case *NondetExpr:
		return x.choose(st, "Bool", "choice", e.Pos)
	case *TupleExpr:
		t := x.v.prog.tys[e]
		elems := make([]term, len(e.Elems))
		for i, el := range e.Elems {
			elems[i] = x.as(st, el, t.elems[i])
		}
		return x.v.s.mkTuple(t, elems, e.Pos)
	case *FieldExpr:
		return x.field(st, e)
	case *TupleIdxExpr:
		return x.v.s.field(x.v.prog.tys[e.X], e.Idx, x.expr(st, e.X), e.Pos)
	case *IndexExpr:
		switch t := x.v.prog.tys[e.X]; t.kind {
		case kMap:
			m, k := x.expr(st, e.X), x.key(st, e.Idx, t)
			x.must(st, x.v.s.has(m, t, k, e.Pos), whatKey, e.Pos)
			return optVal(x.v.s.of(t.elem, e.Pos), sel(m, k), x.v.s)
		case kSeq:
			i := x.expr(st, e.Idx)
			if ks := x.keysArg(st, e.X, false); ks != nil {
				return nth(ks, x.index(st, i, seqLen(ks), e.Pos))
			}
			q := x.expr(st, e.X)
			return x.v.s.seqAt(t, q, x.index(st, i, x.v.s.seqLen(t, q, e.Pos), e.Pos), e.Pos)
		case kSet: // a set's elements in an order P doesn't fix
			ks := x.keys(x.expr(st, e.X), t, e.Pos, false)
			return nth(ks, x.index(st, x.expr(st, e.Idx), seqLen(ks), e.Pos))
		default:
			panic(unsupported(e.Pos, "indexing %s", t))
		}
	case *UnaryExpr:
		if e.Op == "!" {
			return x.v.folded(not(x.expr(st, e.X)))
		}
		if x.v.prog.tys[e.X].kind == kFloat {
			return app("fp.neg", x.expr(st, e.X))
		}
		return app("-", x.expr(st, e.X))
	case *BinaryExpr:
		return x.binary(st, e)
	case *CallExpr:
		if e.Old {
			if x.entry == nil {
				panic(unsupported(e.Pos, "old() in a foreach a receive inside resumes"))
			}
			entry := *x.entry
			entry.bound = st.bound // what the quantifiers around it bind
			return x.expr(&entry, e.Args[0])
		}
		t := x.v.prog.tys[e]
		return x.like(x.callExpr(st, e, nil), t, t, e.Pos)
	case *DefaultExpr:
		return x.v.s.zero(x.v.prog.tys[e], e.Pos)
	case *CastExpr:
		if e.To {
			return x.to(st, e)
		}
		from, to := x.v.prog.tys[e.X], x.v.prog.tys[e]
		v := x.expr(st, e.X)
		if from.kind != kNull && x.sortOf(e.X) != x.sortOf(e) {
			v = x.q.define(x.sortOf(e.X), "cast", v)
		}
		ok, val := x.v.s.cast(v, from, to, e.Pos)
		if ok != smtTrue {
			x.q.assertion(implies(st.pc, ok), whatCast(to), e.Pos)
		}
		x.kindly(st, val, from, to, e.Pos)
		if from.kind == kAny && x.sortOf(e.X) != x.sortOf(e) {
			t := unkinded(to) // a machine's kind is no fact but obliged above, as P doesn't check it
			x.formedBy(st, t, val, func(held bool) term { return x.v.unwrapped(t, v, held, e.Pos) })
		}
		return val
	case *NewExpr: // every machine exists from the start and runs its own start: a new one is any of its kind
		args := []Expr{e.Payload} // evaluated for what they do; the start's argument is arbitrary
		if t, ok := e.Payload.(*TupleExpr); ok && t.Packed {
			args = t.Elems
		}
		vals := make([]term, len(args))
		for i, a := range args {
			if a != nil {
				vals[i] = x.expr(st, a)
			}
		}
		x.startsKindly(st, e, args, vals)
		r := x.choose(st, sortM, "new", e.Pos)
		if e.M != nil { // through an interface, any machine
			x.q.assume(implies(st.pc, kindIs(r, e.M)))
			pk := &x.q.picks[len(x.q.picks)-1]
			pk.made, pk.count = e.M, st.g.count
			if t := x.v.s.entryArg(e.M.Start); t != nil && len(args) == 1 && args[0] != nil && x.sortOf(args[0]) == x.v.s.of(t, e.Pos) {
				pk.arg = vals[0]
			}
		}
		x.makes(st, r)
		return r
	case *QuantExpr:
		return x.quant(st, e)
	case *TestExpr:
		if e.State != nil && e.StateOf.Spec { // its name has no value
			return eq(st.g.spec[e.StateOf], con("s", e.StateOf.Name, e.State.Name))
		}
		v := x.expr(st, e.X)
		switch {
		case e.Machine != nil:
			if e.Machine.Spec {
				return smtFalse
			}
			return x.v.kindIs(v, e.Machine)
		case e.Event != "":
			return isEvent(v, e.Event)
		default:
			return x.v.folded(and(x.v.kindIs(v, e.StateOf), eq(sel(st.statesAt(e.StateOf), v), con("s", e.StateOf.Name, e.State.Name))))
		}
	case *TakeableExpr:
		return x.takeable(st, e)
	case *TargetsExpr:
		return eq(targetOf(x.expr(st, e.X)), x.expr(st, e.Target))
	case *FlyingExpr:
		l := x.expr(st, e.X)
		if e.Sent {
			return sel(st.g.sent, l)
		}
		return inFlight(st.g, l)
	case *StartedExpr:
		return x.v.started(st.g, x.expr(st, e.X))
	case *WaitingExpr:
		return x.waitsIn(st, e)
	case *BeforeExpr:
		return x.before(st, e)
	}
	panic(unsupported(e.pos(), "this expression"))
}

func (x *exec) field(st *sstate, e *FieldExpr) term {
	switch {
	case e.Spec != nil:
		return st.g.svars[e.Spec][e.Name]
	case e.Machine != nil:
		if e.Machine.Spec {
			panic(unsupported(e.Pos, "a spec's variables through a reference"))
		}
		return sel(st.fieldsAt(e.Machine, e.Name), x.expr(st, e.X))
	case e.Event != "":
		p := x.v.s.payload(e.Event)
		i := slices.Index(p.names, e.Name)
		return x.v.s.field(p, i, payOf(x.v.s, e.Event, x.expr(st, e.X)), e.Pos)
	}
	t := x.v.prog.tys[e.X]
	return x.v.s.field(t, slices.Index(t.names, e.Name), x.expr(st, e.X), e.Pos)
}

func (x *exec) binary(st *sstate, e *BinaryExpr) term {
	if e.Op == "&&" || e.Op == "||" || e.Op == opImplies { // the right side runs only where the left doesn't decide
		l := x.expr(st, e.X)
		calls := callsAny(e.Y)
		if calls {
			l = x.q.define("Bool", "lhs", l)
		}
		runs := l
		if e.Op == "||" {
			runs = not(l)
		}
		var r term
		if calls { // its calls change the state on that path alone
			b, skip := st.clone(and(st.pc, runs)), *st
			skip.pc = and(st.pc, not(runs)) // merge reads only its pc and parts: a shallow copy will do
			r = x.expr(b, e.Y)
			*st = *x.merge([]*sstate{b, &skip})
		} else { // only its checks need the guard: nothing else changes st
			pc := st.pc
			st.pc = and(pc, runs)
			r = x.expr(st, e.Y)
			st.pc = pc
		}
		switch e.Op {
		case "&&":
			return x.v.folded(and(l, r))
		case "||":
			return x.v.folded(or(l, r))
		}
		return x.v.folded(implies(l, r))
	}
	if call, empty := emptied(x.v.prog, e); call != nil { // no keys seq to describe, which quantified init needs
		c := call.Args[0]
		same := eq(x.expr(st, c), x.v.s.zero(x.v.prog.tys[c], e.Pos))
		if !empty {
			same = not(same)
		}
		return same
	}
	if c := keysCall(e.Y); c != nil && e.Op == "in" {
		ct := x.v.prog.tys[c.Args[0]] // a key of c: no P seq of them needed
		return x.v.s.has(x.expr(st, c.Args[0]), ct, x.key(st, e.X, ct), e.Pos)
	}
	tl, tr := x.v.prog.tys[e.X], x.v.prog.tys[e.Y]
	var l, r term
	switch {
	case e.Op == "in":
		l, r = x.like(x.expr(st, e.X), tl, elemOf(tr), e.X.pos()), x.expr(st, e.Y)
	case (e.Op == "==" || e.Op == "!=") && assignable(tr, tl): // compared as the wider side's type
		l, r = x.like(x.expr(st, e.X), tl, tr, e.X.pos()), x.expr(st, e.Y)
	case e.Op == "==" || e.Op == "!=":
		l, r = x.expr(st, e.X), x.like(x.expr(st, e.Y), tr, tl, e.Y.pos())
	default:
		l, r = x.expr(st, e.X), x.expr(st, e.Y)
	}
	switch e.Op {
	case "&&":
		return and(l, r)
	case "||":
		return or(l, r)
	case opImplies:
		return implies(l, r)
	case "<==>", "==", "!=":
		same := eq(l, r)
		if tl.kind == kFloat && tr.kind == kFloat { // as Go compares doubles: NaN differs from itself, -0 is 0
			same = app("fp.eq", l, r)
		}
		same = x.v.folded(same)
		if e.Op == "!=" {
			return x.v.folded(not(same))
		}
		return same
	case "+", "-", "*", "/", "%", "<", "<=", ">", ">=":
		switch tl.kind {
		case kInt:
			return x.intOp(st, e.Op, l, r, e.Pos)
		case kFloat:
			return floatOp(e.Op, l, r)
		case kString:
			switch e.Op {
			case "+":
				return app("str.++", l, r)
			case "<", "<=":
				return app("str."+e.Op, l, r)
			case ">", ">=":
				return app("str."+strings.Replace(e.Op, ">", "<", 1), r, l)
			}
		default:
		}
		panic(unsupported(e.Pos, "%s on %s", e.Op, tl))
	case "in":
		t := x.v.prog.tys[e.Y]
		switch t.kind {
		case kSet, kMap:
			return x.v.folded(x.v.s.has(r, t, x.v.s.toKey(keyOf(t), l, e.Pos), e.Pos))
		case kSeq:
			return x.v.s.seqHas(t, r, l, e.Pos)
		default:
			panic(unsupported(e.Pos, "in on %s", t))
		}
	}
	panic(unsupported(e.Pos, "operator %s", e.Op))
}

// asUsed is e as type to (nil: its own), telling a call at its top how its result is used.
func (x *exec) asUsed(st *sstate, e Expr, to *ty, kind useKind, lhs Expr) term {
	c, ok := e.(*CallExpr)
	if !ok {
		return x.as(st, e, to)
	}
	v := deeper(&x.depth, func() term { return x.callExpr(st, c, &callUse{kind: kind, call: c, lhs: lhs}) })
	return x.convert(st, v, x.v.prog.tys[e], to, e.pos())
}

func (x *exec) callExpr(st *sstate, e *CallExpr, use *callUse) term {
	if sizeofCall(e) != nil {
		if ks := x.keysArg(st, e.Args[0], true); ks != nil {
			return seqLen(ks)
		}
	}
	if builtinCall(e, builtinChoose) != nil || builtinOf(e, builtinChoose, 2) != nil { // fairness breaks no invariant
		a := e.Args[0]
		if k := keysCall(a); k != nil { // a key of the map, which one not the empty map has
			a = k.Args[0]
		}
		return x.chooseIn(st, e, x.expr(st, a), x.v.prog.tys[a])
	}
	var params []Param
	switch {
	case e.Pure != nil:
		params = e.Pure.Params
	case e.Fun != nil:
		params = e.Fun.Params
	}
	args := make([]term, len(e.Args))
	for i, a := range e.Args {
		if i < len(params) {
			args[i] = x.as(st, a, x.v.s.ty(params[i].Type))
		} else {
			args[i] = x.expr(st, a)
		}
	}
	switch {
	case e.Pure != nil && e.Pure.Body != nil: // expanded in the current state, which its body may read
		again := x.unfolds[e.Pure] > 0 // recursion, direct or mutual
		if again && x.reunfolds == maxUnfold {
			return x.unknown(e, args)
		}
		if x.unfolds == nil {
			x.unfolds = map[*PureDecl]int{}
		}
		x.unfolds[e.Pure]++
		if again {
			x.reunfolds++
		}
		vars := make([]term, len(e.Pure.Params))
		for i, p := range e.Pure.Params { // its parameters, bound by the let below, shadow any outer variable
			vars[i] = sortedVar(sym("b", p.Name), x.v.s.of(x.v.s.ty(p.Type), e.Pos))
			defer st.bind(p.Name, vars[i])()
		}
		body := x.bound(st, e.Pure.Body)
		x.unfolds[e.Pure]--
		if again {
			x.reunfolds--
		}
		if len(args) > 0 {
			body = let(vars, args, body)
		}
		if x.v.recasts(e.Pure) {
			x.kindly(st, body, nil, x.v.prog.tys[e], e.Pos)
		}
		return body
	case e.Pure != nil:
		return x.v.pureTerm(e.Pure, args)
	case e.Fun != nil && e.Fun.Foreign != "":
		return x.foreign(st, e.Fun, args, e.Pos)
	case e.Fun != nil:
		after, ret := x.call(st, e.Fun, args, e.Pos, use)
		if after == nil { // every path left the handler (x.leaves has them): what follows runs on none
			st.pc = smtFalse
			if e.Fun.Ret == nil {
				return nil
			}
			return x.q.fresh(x.sortOf(e), "left")
		}
		*st = *after
		return ret
	}
	switch e.Name {
	case builtinChoose: // a bool: with an argument, above
		return x.choose(st, x.sortOf(e), "chosen", e.Pos)
	case "format":
		return x.choose(st, sortStr, "format", e.Pos)
	case builtinSizeof, builtinKeys, builtinValues:
		t := x.v.prog.tys[e.Args[0]]
		if t.kind == kSeq {
			return x.v.s.seqLen(t, args[0], e.Pos)
		}
		if x.v.finite > 0 && e.Name == builtinSizeof && x.v.s.keySort(keyOf(t), e.Pos) == sortM {
			return x.v.machinesIn(args[0], t, e.Pos)
		}
		ks := x.keys(args[0], t, e.Pos, e.Name == builtinSizeof)
		switch e.Name {
		case builtinSizeof:
			return seqLen(ks)
		case builtinKeys:
			return x.seqOfKeys(ks, keyOf(t), e.Pos)
		}
		v, vt := x.v.s.of(t.elem, e.Pos), x.v.prog.tys[e]
		vs := x.q.fresh(x.sortOf(e), "values")
		x.q.assume(eq(x.v.s.seqLen(vt, vs, e.Pos), seqLen(ks)))
		i := boundVar("i")
		at := x.v.s.seqAt(vt, vs, i, e.Pos)
		val := optVal(v, sel(args[0], x.v.s.toKey(t.key, nth(ks, i), e.Pos)), x.v.s)
		x.q.assume(quantPat([]term{i}, []string{sortInt}, eq(at, ite(inRange(i, seqLen(ks)), val, x.v.s.zero(t.elem, e.Pos))), at))
		return vs
	}
	panic(unsupported(e.Pos, "%s", e.Name))
}

// chooseIn is choose(coll), for e, with coll of type t.
func (x *exec) chooseIn(st *sstate, e *CallExpr, coll term, t *ty) term {
	c := x.choose(st, x.sortOf(e), "chosen", e.Pos)
	switch t.kind {
	case kSeq: // an element at an index the solver picks
		i := x.q.fresh(sortInt, "index")
		n := x.v.s.seqLen(t, coll, e.Pos)
		x.must(st, and(app(">", n, intLit(0)), app("<=", n, intLit(maxChoices))), whatChoose, e.Pos)
		x.q.assume(implies(st.pc, implies(app(">", n, atom("0")), and(inRange(i, n), eq(c, x.v.s.seqAt(t, coll, i, e.Pos))))))
	case kSet, kMap:
		has := func(k term) term { return x.v.s.has(coll, t, x.v.s.toKey(keyOf(t), k, e.Pos), e.Pos) }
		y := boundVar("y")
		some := quant("exists", []term{y}, []string{x.sortOf(e)}, has(y))
		// valid on every path: one not the empty one has an element (sizeof(c) == 0 says, without extensionality)
		x.q.assume(or(eq(coll, x.v.s.zero(t, e.Pos)), some))
		x.must(st, some, whatChoose, e.Pos) // past maxChoices elements too, which P fails on, isn't checked
		x.q.assume(implies(st.pc, implies(some, has(c))))
	case kInt: // choose(0) is 0
		if ob := x.must(st, and(app(">=", coll, intLit(0)), app("<=", coll, intLit(maxChoices))), whatChoose, e.Pos); ob != nil {
			ob.hint = func() string { return chooseHint(e.Args[0]) }
		}
		x.q.assume(implies(st.pc, implies(app(">", coll, atom("0")), inRange(c, coll))))
	default:
	}
	x.formed(st, x.v.prog.tys[e], c, e.Pos) // an element, typed as one a program holds: proofs don't type sets' elements
	return c
}

// chooseHint names the bound choose(n) needs: an init condition for a constant (a body-less pure without arguments).
func chooseHint(n Expr) string {
	w := cmp.Or(written(n), "its argument")
	fix := "an invariant or requires bounding " + w + " where this runs"
	if c, ok := n.(*CallExpr); ok && c.Pure != nil && c.Pure.Body == nil && len(c.Args) == 0 {
		fix = fmt.Sprintf("`init-condition 0 <= %s && %s <= %d;` (or a tighter bound)", w, w, maxChoices)
	}
	return fmt.Sprintf("needs 0 <= %s <= %d: add %s", w, maxChoices, fix)
}

// seqInsert is seq c, of type t, with v inserted at k: an append stores past the end, an insert elsewhere shifts
// the elements from k on. An index out of range leaves c, keeping the form canonical.
func (x *exec) seqInsert(st *sstate, t *ty, c, k, v term, pos Pos) term {
	s := x.v.s
	appends := k == s.seqLen(t, c, pos)
	c = x.q.define(s.of(t, pos), "seq", c)
	n, a := s.seqLen(t, c, pos), s.seqArr(t, c, pos)
	x.must(st, inRange(k, plus(n, 1)), whatInsertAt, pos)
	if appends && x.v.finite == 0 {
		return s.mkSeq(t, plus(n, 1), store(a, n, v), pos)
	}
	if appends { // a search's arrays store at literal indexes only, which cvc5 tells apart at once
		return s.mkSeq(t, plus(n, 1), x.shifted(st, t, a, n, func(j term) term {
			return ite(less(j, n), sel(a, j), ite(sameInt(j, n), v, s.zero(t.elem, pos)))
		}, pos), pos)
	}
	k = x.q.define(sortInt, "index", k)
	return ite(and(app("<=", atom("0"), k), app("<=", k, n)),
		s.mkSeq(t, plus(n, 1), x.shifted(st, t, a, n, func(j term) term {
			return ite(less(j, k), sel(a, j), ite(sameInt(j, k), v, sel(a, plus(j, -1))))
		}, pos), pos), c)
}

// seqPut is seq c, of type t, with element i replaced by v; c itself when i is out of range, keeping the form
// canonical.
func (x *exec) seqPut(st *sstate, t *ty, c, i, v term, pos Pos) term {
	s := x.v.s
	c, i = x.q.define(s.of(t, pos), "seq", c), x.q.define(sortInt, "index", i)
	n, a := s.seqLen(t, c, pos), s.seqArr(t, c, pos)
	x.must(st, inRange(i, n), whatIndex, pos)
	arr := store(a, i, v)
	if _, lit := litInt(i); !lit && x.v.finite > 0 {
		arr = x.shifted(st, t, a, n, func(j term) term { return ite(sameInt(j, i), v, sel(a, j)) }, pos)
	}
	return ite(inRange(i, n), s.mkSeq(t, n, arr, pos), c)
}

// seqRemove is seq c, of type t, without its element k: the elements past k shift down.
func (x *exec) seqRemove(st *sstate, t *ty, c, k term, pos Pos) term {
	s := x.v.s
	c, k = x.q.define(s.of(t, pos), "seq", c), x.q.define(sortInt, "index", k)
	n, a := s.seqLen(t, c, pos), s.seqArr(t, c, pos)
	x.must(st, inRange(k, n), whatIndex, pos)
	return ite(inRange(k, n), s.mkSeq(t, plus(n, -1), x.shifted(st, t, a, n, func(j term) term {
		return ite(less(j, k), sel(a, j), sel(a, plus(j, 1)))
	}, pos), pos), c)
}

// shifted is an array holding at(j) at each index j, from a seq's array a and length n. A search (finite world)
// stores into a at literal indexes, dropping longer seqs: cvc5 finds no models past a quantified definition.
func (x *exec) shifted(st *sstate, t *ty, a, n term, at func(j term) term, pos Pos) term {
	if x.v.finite > 0 {
		b := x.v.keys + shiftBound
		if x.v.capped != nil {
			x.v.capped.Store(true)
		}
		x.q.assume(implies(st.pc, app("<=", n, intLit(int64(b)))))
		arr := a // not a constant array: cvc5 can't relate write chains over two of them
		for j := range b + 1 {
			arr = store(arr, intLit(int64(j)), at(intLit(int64(j))))
		}
		return x.q.define(x.v.s.arrOf(t.elem, pos), "elems", arr)
	}
	arr := x.q.fresh(x.v.s.arrOf(t.elem, pos), "elems")
	j := boundVar("j")
	// only on this path: elsewhere cvc5 would instantiate it for nothing, to the end of its time
	def := implies(st.pc, quantPat([]term{j}, []string{sortInt}, eq(sel(arr, j), at(j)), sel(arr, j)))
	x.q.defs = append(x.q.defs, x.q.assert(def, pos))
	return arr
}

// keysArg is the SMT seq of keys when e is keys(c); else nil. Read straight from it, sizeof(keys(c)) and keys(c)[i]
// need no P seq, whose definition alone leaves cvc5 unsure.
func (x *exec) keysArg(st *sstate, e Expr, counted bool) term {
	c := keysCall(e)
	if c == nil {
		return nil
	}
	return x.keys(x.expr(st, c.Args[0]), x.v.prog.tys[c.Args[0]], c.Pos, counted)
}

// seqOfKeys is the P seq of the keys in SMT seq ks, of keys of type k: in order, then defaults.
func (x *exec) seqOfKeys(ks term, k *ty, pos Pos) term {
	s, t := x.v.s, &ty{kind: kSeq, elem: k}
	out := app(s.seqOf(k, pos), ks)
	if x.q.keyed[out] {
		return out
	}
	addTerm(&x.q.keyed, out)
	i := boundVar("i")
	at := s.seqAt(t, out, i, pos)
	def := and(eq(s.seqLen(t, out, pos), seqLen(ks)), quantPat([]term{i}, []string{sortInt},
		eq(at, ite(inRange(i, seqLen(ks)), nth(ks, i), s.zero(k, pos))), at))
	var sorts []string
	for _, v := range ks.free {
		if len(v.sorts) == 0 {
			panic(unsupported(pos, "keys of a collection bound here as a seq"))
		}
		sorts = append(sorts, v.sorts[0])
	}
	if len(ks.free) > 0 {
		def = quantPat(ks.free, sorts, def, out)
	}
	x.q.defs = append(x.q.defs, x.q.assert(def, pos))
	return out
}

// shiftBound is how much longer than the search's bound on keys its seqs may grow, where elements shift.
const shiftBound = 10

// keys is the seq of set or map c's keys, in an order P doesn't fix: each key once. counted: a count reads it.
func (x *exec) keys(c term, t *ty, pos Pos, counted bool) term {
	k, cs := x.v.s.of(keyOf(t), pos), x.v.s.of(t, pos)
	keysOf := x.v.s.keysFn(cs, k)
	ks := app(keysOf, c)
	out := ks
	// c has variables bound around it: describe its keys for every value of them, or failing their sorts, the keys
	// of every collection of its sort (true only of finite ones)
	var sorts []string
	for _, v := range c.free {
		if len(v.sorts) == 0 {
			sorts = nil
			break
		}
		sorts = append(sorts, v.sorts[0])
	}
	all := len(c.free) > 0 && sorts == nil
	if all {
		c = atom("kc")
		ks = app(keysOf, c)
	}
	// def asserts f of ks, for every value of c's variables: true on every path, so the search's handlers share it
	def := func(f term) {
		switch {
		case all:
			x.q.defs = append(x.q.defs, "(assert (forall ((kc "+cs+")) (! "+x.q.print(f, pos)+" :pattern ("+ks.String()+"))))")
		case len(c.free) > 0:
			x.q.defs = append(x.q.defs, x.q.assert(quantPat(c.free, sorts, f, ks), pos))
		default:
			x.q.defs = append(x.q.defs, x.q.assert(f, pos))
		}
	}
	if counted && !x.q.counted[ks] { // keyed implies it, but cvc5 derives it slowly: only counts pay for it
		addTerm(&x.q.counted, ks)
		def(implies(eq(c, x.v.s.zero(t, pos)), eq(seqLen(ks), intLit(0))))
	}
	if x.q.keyed[ks] {
		return out
	}
	addTerm(&x.q.keyed, ks)
	y, i, j := boundVar("y"), boundVar("i"), boundVar("j")
	has := x.v.s.has(c, t, x.v.s.toKey(keyOf(t), y, pos), pos)
	keyed := forall(y, k, eq(has, seqHas(ks, y)))
	distinct := quant("forall", []term{i, j}, []string{sortInt, sortInt},
		implies(and(app("<=", atom("0"), i), app("<", i, j), app("<", j, seqLen(ks))), not(eq(nth(ks, i), nth(ks, j)))))
	if all || len(c.free) > 0 {
		def(and(keyed, distinct))
	} else {
		def(keyed)
		def(distinct)
		// their ground instances for the first keys: a small sizeof bound then names that many distinct members,
		// which cvc5 seldom instantiates the quantifiers for
		var nths [groundKeys]term
		for a := range groundKeys {
			nths[a] = nth(ks, intLit(int64(a)))
			in := app("<", intLit(int64(a)), seqLen(ks))
			x.q.defs = append(x.q.defs, x.q.assert(implies(in, x.v.s.has(c, t, x.v.s.toKey(keyOf(t), nths[a], pos), pos)), pos))
			for b := range a {
				x.q.defs = append(x.q.defs, x.q.assert(implies(in, not(eq(nths[b], nths[a]))), pos))
			}
		}
	}
	return out
}

// addTerm adds t to the set at m, made on first use.
func addTerm(m *map[term]bool, t term) {
	if *m == nil {
		*m = map[term]bool{}
	}
	(*m)[t] = true
}

// groundKeys is how many of a collection's first keys keys spells out as members, distinct.
const groundKeys = 4

// emptied is sizeof(c) when e only tests whether set or map c is empty (against 0 by ==, !=, >, <=, or 1 by >=, <,
// either way round): equality with the empty collection then says it, no count needed. empty: e holds when c is.
func emptied(prog *Program, e *BinaryExpr) (call *CallExpr, empty bool) {
	for i, sides := range [][2]Expr{{e.X, e.Y}, {e.Y, e.X}} {
		call := sizeofCall(sides[0])
		n, isLit := litIntExpr(sides[1])
		if call == nil || !isLit {
			continue
		}
		if k := prog.tys[call.Args[0]]; k == nil || k.kind != kSet && k.kind != kMap {
			continue
		}
		op := e.Op
		if i == 1 {
			op = cmp.Or(flipped[op], op)
		}
		switch {
		case op == "==" && n == 0, op == "<=" && n == 0, op == "<" && n == 1:
			return call, true
		case op == "!=" && n == 0, op == ">" && n == 0, op == ">=" && n == 1:
			return call, false
		}
	}
	return nil, false
}

// sizedColl is a variable holding a set or map: a machine's or spec's (m), or a local (m nil).
type sizedColl struct {
	m    *MachineDecl
	name string
}

// sizedColls are the variables whose size a proof expression or an assert counts: only writes to them get size
// facts, which cost too much on every collection. A sizeof that only tests emptiness (emptied) doesn't count.
func sizedColls(prog *Program) map[sizedColl]bool {
	out := map[sizedColl]bool{}
	note := func(m *MachineDecl, e Expr) {
		tests := map[*CallExpr]bool{}
		inspect(e, func(e Expr) { // parents first: a test is seen before its sizeof
			if b, ok := e.(*BinaryExpr); ok {
				if call, _ := emptied(prog, b); call != nil {
					tests[call] = true
				}
			}
			c := sizeofCall(e)
			if c == nil || tests[c] {
				return
			}
			if k := prog.tys[c.Args[0]]; k == nil || k.kind != kSet && k.kind != kMap {
				return
			}
			switch a := c.Args[0].(type) {
			case *IdentExpr:
				switch a.Kind {
				case Local:
					out[sizedColl{nil, a.Name}] = true
				case MachineVar:
					out[sizedColl{m, a.Name}] = true
				default: // no variable
				}
			case *FieldExpr:
				if d := cmp.Or(a.Machine, a.Spec); d != nil {
					out[sizedColl{d, a.Name}] = true
				}
			}
		})
	}
	pf := prog.Proofs
	exprs := slices.Concat(pf.Axioms, pf.Inits)
	for _, inv := range pf.Invariants {
		exprs = append(exprs, inv.reads()...)
	}
	for _, d := range pf.Pures {
		exprs = append(exprs, d.Body)
	}
	for _, e := range exprs {
		if e != nil {
			note(nil, e)
		}
	}
	asserts := func(m *MachineDecl, fs []*FunDecl) {
		for _, f := range withReceives(fs) {
			if f == nil || f.Body == nil {
				continue
			}
			eachStmt(f.Body, func(s Stmt) {
				if a, ok := s.(*AssertStmt); ok {
					note(m, a.Cond)
				}
			})
		}
	}
	asserts(nil, byName(prog.Funs))
	for _, d := range prog.Machines {
		asserts(d, d.code())
	}
	return out
}

// put assigns lv, set or map c of type t, with key k stored as v (present: the key is then in it). A sized
// collection's new value is tied to c by size facts: |keys| changes by one exactly when k's membership does, and
// each is empty iff it has no keys. A search's world needs none: its collections are concrete.
func (x *exec) put(st *sstate, lv Expr, t *ty, c, k, v term, present bool, pos Pos) {
	next := store(c, k, v)
	id, ok := lv.(*IdentExpr)
	m := x.self
	if ok && id.Kind == Local {
		m = nil
	}
	// c and k bound by a quantifier can't be named
	if !ok || x.v.finite > 0 || !x.v.sized[sizedColl{m, id.Name}] || len(c.free) > 0 || len(k.free) > 0 {
		x.assign(st, lv, next)
		return
	}
	s, cs := x.v.s, x.v.s.of(t, pos)
	next = x.q.define(cs, "coll", next)
	n := func(a term) term { return seqLen(app(s.keysFn(cs, s.of(keyOf(t), pos)), a)) }
	fact := func(f term) { x.q.defs = append(x.q.defs, x.q.assert(f, pos)) }
	after := intLit(0)
	if present {
		after = intLit(1)
	}
	fact(eq(n(next), app("+", app("-", n(c), ite(s.has(c, t, k, pos), intLit(1), intLit(0))), after)))
	for _, a := range []term{c, next} {
		if !x.q.sized[a] {
			addTerm(&x.q.sized, a)
			fact(eq(eq(a, s.zero(t, pos)), eq(n(a), intLit(0))))
		}
	}
	x.assign(st, lv, next)
}

// callsAny says whether e calls a function (not a pure one).
func callsAny(e Expr) bool {
	found := false
	inspect(e, func(e Expr) {
		if c, ok := e.(*CallExpr); ok && c.Fun != nil {
			found = true
		}
	})
	return found
}

// escapes leaves the handler from st every way code changing what mod says may, each on a path of its own: each
// goto and each raise, run once the handler ends (runEscapes). It returns st on the rest.
func (x *exec) escapes(st *sstate, mod modified, pos Pos) *sstate {
	if !mod.exits() {
		return st
	}
	which := x.q.fresh(sortInt, "escape")
	k := 0
	path := func(e escape) {
		k++
		b := st.clone(and(st.pc, eq(which, intLit(int64(k)))))
		if x.escaping[e] || x.enough(len(x.escaping)) { // reached again from its own run: the machine may end anyhow
			x.leaves = append(x.leaves, x.deepEscape(x.anything(b), e, pos))
			return
		}
		if x.escaped == nil {
			x.escaped = map[escape]*pending{}
		}
		p := x.escaped[e]
		if p == nil {
			p = &pending{pos: pos, from: map[escape]bool{}}
			x.escaped[e] = p
		}
		p.paths = append(p.paths, b)
		maps.Copy(p.from, x.escaping)
	}
	var es []escape
	for t := range mod.gotos {
		es = append(es, escape{to: t})
	}
	for ev := range mod.raises {
		es = append(es, escape{ev: ev})
	}
	slices.SortFunc(es, escape.cmp) // the same paths, the same query text, on every run
	for _, e := range es {
		path(e)
	}
	return st.clone(and(st.pc, eq(which, intLit(0))))
}

// escape is a goto's target, or a raise's event.
type escape struct {
	to *StateDecl
	ev string
}

// pending is an escape's paths, and the escapes whose runs reached it.
type pending struct {
	pos   Pos
	paths []*sstate
	from  map[escape]bool
}

// ended are the paths that left the handler, once the escapes pending ran.
func (x *exec) ended() []*sstate {
	x.runEscapes()
	return x.leaves
}

// runEscapes takes the escapes pending, each once over its paths merged, its entry's argument or payload arbitrary.
func (x *exec) runEscapes() {
	for len(x.escaped) > 0 {
		round := x.escaped
		x.escaped = nil
		for _, e := range slices.SortedFunc(maps.Keys(round), escape.cmp) {
			x.runEscape(e, round[e])
		}
	}
	x.escaping = nil
}

// runEscape takes escape e on its paths merged.
func (x *exec) runEscape(e escape, p *pending) {
	x.escaping, p.from[e] = p.from, true
	x.escape(x.merge(p.paths), e, p.pos)
}

// escape takes e from st, with any argument or payload.
func (x *exec) escape(st *sstate, e escape, pos Pos) {
	if e.to != nil {
		var arg term
		if a := x.v.s.entryArg(e.to); a != nil {
			arg = x.anyOf(a, x.v.s.of(a, pos), "arg")
		}
		st = x.transfer(st, &move{target: e.to, arg: arg}, pos)
	} else {
		var pay term
		if t := x.v.s.payload(e.ev); t != nil {
			pay = x.anyOf(t, x.v.s.of(t, pos), "pay")
		}
		st = x.raise(st, e.ev, pay, pos)
	}
	if st != nil {
		x.leaves = append(x.leaves, st)
	}
}

func (e escape) cmp(o escape) int {
	name := func(s *StateDecl) string {
		if s == nil {
			return ""
		}
		return s.Name
	}
	return cmp.Or(cmp.Compare(e.ev, o.ev), strings.Compare(name(e.to), name(o.to)))
}

// anything is st with its machine's state, variables and wait, the specs and the network arbitrary. Specs' start entries run
// before anything is sent.
func (x *exec) anything(st *sstate) *sstate {
	mod := modified{fields: map[string]bool{}, state: true, sends: x.pre != nil, events: map[string]bool{}}
	fields := st.mfields
	if x.self.Spec {
		fields = st.g.svars[x.self]
	}
	for f := range fields {
		mod.fields[f] = true
	}
	for _, e := range x.v.s.events() {
		mod.events[e] = true
	}
	out := x.havoc(st, mod)
	if r := st.run; r != nil && x.self.Spec { // told at any point of a handler, whose machine its rules may read
		out.mstate = x.q.fresh(sym("S", r.m.Name), "state")
		for _, f := range slices.Sorted(maps.Keys(out.mfields)) {
			out.mfields[f] = x.anyOf(x.v.varTy(r.m, f), x.v.varSort(r.m, f), f)
		}
	}
	x.keepNetwork(out, mod)
	return out
}

// network says n's network is sane and keeps everything sent when the handler began, so also the event taken. The received
// ones are from then too: with that event among them cvc5 loses proofs.
func (x *exec) network(n *sstate) term {
	a := boundVar("a")
	t := and(x.v.sanity(n.g.sent, n.g.count, x.pre.recv), forall(a, sortLabel, implies(sel(x.pre.sent, a), sel(n.g.sent, a))), orderly(n.g))
	if n.knows != nil {
		t = and(t, forall(a, sortLabel, implies(sel(n.knows, a), sel(n.g.sent, a))))
	}
	return t
}

// keepNetwork assumes n's network stays sane after code that changed it as mod says.
func (x *exec) keepNetwork(n *sstate, mod modified) {
	if mod.sends {
		x.q.assume(implies(n.pc, x.network(n)))
	}
}

// tailCall is a call of the function running as the last thing it does. In a tail-recursive function run as a loop
// it starts the next iteration, its parameters the arguments and its other locals arbitrary.
type tailCall struct{ *CallExpr }

func (*tailCall) stmt() {}

// tailLoop is f's body as a loop whose iterations are its tail calls of itself; nil if it makes none.
func (s *sorts) tailLoop(f *FunDecl) *Block {
	if b, ok := s.tails[f]; ok {
		return b
	}
	var b *Block
	if body, ok := tailCalls(f, f.Body, true); ok {
		loop := &WhileStmt{Pos: f.Body.pos(), Cond: &LitExpr{Pos: f.Body.pos(), V: BoolV(true)},
			Body: &Block{Pos: f.Body.pos(), Stmts: []Stmt{body, &BreakStmt{Pos: f.Body.pos()}}}}
		b = &Block{Pos: f.Body.pos(), Stmts: []Stmt{loop}}
	}
	if s.tails == nil {
		s.tails = map[*FunDecl]*Block{}
	}
	s.tails[f] = b
	return b
}

// tailCalls is s with f's tail calls of itself made tailCalls, outside loops; tail says s is the last thing f does.
func tailCalls(f *FunDecl, s Stmt, tail bool) (Stmt, bool) {
	self := func(e Expr) *CallExpr {
		if c, ok := e.(*CallExpr); ok && c.Fun == f {
			return c
		}
		return nil
	}
	switch s := s.(type) {
	case *Block:
		out, changed := &Block{Pos: s.Pos, Stmts: slices.Clone(s.Stmts)}, false
		for i, x := range s.Stmts {
			var ch bool
			out.Stmts[i], ch = tailCalls(f, x, tail && i == len(s.Stmts)-1)
			changed = changed || ch
		}
		return out, changed
	case *IfStmt:
		out := *s
		var ch1, ch2 bool
		out.Then, ch1 = tailCalls(f, s.Then, tail)
		if s.Else != nil {
			out.Else, ch2 = tailCalls(f, s.Else, tail)
		}
		return &out, ch1 || ch2
	case *ExprStmt:
		if c := self(s.X); c != nil && tail {
			return &tailCall{c}, true
		}
	case *ReturnStmt:
		if c := self(s.X); c != nil {
			return &tailCall{c}, true
		}
	}
	return s, false
}

// summary runs a recursive function as whatever it may change, mod, gotos and raises on paths of their own; out goes on,
// waits (nil when it never receives) waits in a receive somewhere inside.
func (x *exec) summary(st *sstate, mod modified, pos Pos) (out, waits *sstate) {
	mod.locals = nil // its own, not the caller's
	out = x.havoc(st, mod)
	x.keepNetwork(out, mod)
	if !x.inner {
		out = x.escapes(out, mod, pos)
	}
	if len(mod.takes) == 0 {
		return out, nil
	}
	w := x.q.fresh("Bool", "waits")
	return out.clone(and(out.pc, not(w))), out.clone(and(out.pc, w))
}

// recurse is a recursive call, as inlining it never ends: whatever it may change becomes arbitrary, its result too. What f
// asserts first holds at this call, as at every other.
func (x *exec) recurse(st *sstate, f *FunDecl, args []term, pos Pos, use *callUse) (*sstate, term) {
	x.endless(st, smtTrue, cmp.Or(f.Name, "the handler")+" doesn't call itself deeper than the proof follows", pos)
	in := x.called(st, f, args, pos)
	for _, a := range leading(f) {
		x.assert(in, a)
	}
	out, waits := x.summary(st, x.v.modified(f.Body), pos)
	out = x.deepCall(out, f, pos)
	if waits != nil { // it may wait somewhere inside: the machine waits, a later step going on from there
		if use == nil {
			panic(unsupported(pos, "recursion through %s, which may wait, inside an expression", f.Name))
		}
		waits.locals, waits.lsort = map[string]term{}, map[string]string{} // the callee's, arbitrary
		n := x.push(kont{call: &callFrame{f: f, use: use, locals: st.locals, lsort: st.lsort, summary: true}})
		takes := x.v.modifiedIn(f.Body, true).takes // a case's own receives too
		evs := slices.Sorted(maps.Keys(takes))
		some := slices.DeleteFunc(slices.Clone(evs), func(ev string) bool { return takes[ev] })
		x.leaves = append(x.leaves, x.wait(waits, recvPoint{rec: f, pos: pos, takes: evs, some: some}))
		x.pop(n)
	}
	if f.Ret == nil {
		return out, nil
	}
	return out, x.q.fresh(x.v.s.of(x.v.s.ty(f.Ret), pos), f.Name)
}

// foreign calls a function with no body: its result is arbitrary but for its ensures, and its requires must hold.
func (x *exec) foreign(st *sstate, f *FunDecl, args []term, pos Pos) term {
	if len(f.Requires)+len(f.Ensures) == 0 && f.Ret == nil {
		return nil
	}
	frame := st.clone(st.pc)
	frame.locals = map[string]term{}
	for i, p := range f.Params {
		frame.locals[p.Name] = args[i]
	}
	var ret term
	if f.Ret != nil {
		t := x.v.s.ty(f.Ret)
		ret = x.choose(st, x.v.s.of(t, pos), f.Name, pos)
		if t.kind == kEvent { // the interpreter checks that a result is an event, but not a machine's kind
			x.formed(st, t, ret, pos)
		}
		if f.RetName != "" {
			frame.locals[f.RetName] = ret
		}
	}
	for _, r := range f.Requires {
		x.q.assertion(implies(st.pc, x.expr(frame, r)), "requires of "+f.Name, pos)
	}
	for _, en := range f.Ensures {
		x.q.assume(implies(st.pc, x.expr(frame, en)))
	}
	return ret
}

// bound is the body e of a quantifier or pure function. A call in it leaves its variables in st's path condition: they can't leave e.
func (x *exec) bound(st *sstate, e Expr) term {
	pc := st.pc
	x.q.binders++
	t := x.expr(st, e)
	x.q.binders--
	st.pc = pc
	return t
}

func (x *exec) quant(st *sstate, e *QuantExpr) term {
	var vars []term
	var sorts []string
	// In a finite world, variables over machines (or sets of them, or limited ints) take each value in turn: the solver
	// finds models for the conjunction far more easily. The rest stay quantified.
	doms := make([][]term, len(e.Bound))
	for i, b := range e.Bound {
		ty := x.v.s.ty(b.Type)
		sort := x.v.s.of(ty, e.Pos)
		doms[i] = x.v.domainOf(ty, sort)
		if ty.kind == kInt {
			for _, n := range x.v.limit.values(e) {
				doms[i] = append(doms[i], intLit(int64(n.(IntV))))
			}
		}
		switch {
		case ty.kind == kForeign && x.v.finite > 0: // null aside: the solver then tries the sort's values
			sort = sym("value", ty.name)
			bv := sortedVar(sym("b", b.Name), sort)
			doms[i] = []term{x.v.s.zero(ty, e.Pos), app(sym("val", "F", ty.name), bv)}
			vars, sorts = append(vars, bv), append(sorts, sort)
		case doms[i] == nil:
			bv := sortedVar(sym("b", b.Name), sort)
			doms[i] = []term{bv}
			vars, sorts = append(vars, bv), append(sorts, sort)
		case ty.kind == kPerm && x.v.prog.MachineByID[ty.name] != nil: // null is no machine of the kind
			doms[i] = x.v.refs()
		}
	}
	var terms []term                         // but those that can't matter: true under forall, false under exists
	var each func(i int, guards []term) bool // whether one value alone decided it, so the rest don't matter
	each = func(i int, guards []term) bool {
		if i == len(e.Bound) {
			body := x.bound(st, e.Body)
			t, decides, idle := implies(and(guards...), body), smtFalse, smtTrue
			if e.Exists {
				t, decides, idle = and(append(guards, body)...), smtTrue, smtFalse
			}
			switch t = x.v.folded(t); t {
			case decides:
				terms = []term{t}
				return true
			case idle:
			default:
				terms = append(terms, t)
			}
			return false
		}
		b := e.Bound[i]
		for _, val := range doms[i] {
			of := x.guards(st, e, b, val)
			if x.v.finite > 0 && slices.Contains(of, smtFalse) { // a machine of another kind
				continue
			}
			restore := st.bind(b.Name, val)
			decided := each(i+1, append(slices.Clone(guards), of...))
			restore()
			if decided {
				return true
			}
		}
		return false
	}
	each(0, nil)
	out, q := and(terms...), "forall"
	if e.Exists {
		out, q = or(terms...), "exists"
	}
	if out = x.v.folded(out); len(vars) == 0 {
		return out
	}
	return quant(q, vars, sorts, out)
}

// kindIs is kindIs, decided for one of the machines of a finite world whose kinds are known, and for its null.
func (v *verifier) kindIs(r term, m *MachineDecl) term {
	if v.kinds != nil {
		if j, ok := v.machineOf(r); ok {
			return boolLit(j < v.finite && v.kinds[j] == m)
		}
	}
	return kindIs(r, m)
}

// machineOf is j when t is a finite world's machine j, its number of machines when t is null.
func (v *verifier) machineOf(t term) (int, bool) {
	if t == nullM {
		return v.finite, true
	}
	return numbered(t, "|m.")
}

// folded is t decided where its constants decide it, in a finite world only: whether one of its machines is in one of
// its sets is known, so most of what a quantifier over sets spells out falls away.
func (v *verifier) folded(t term) term {
	if v.finite == 0 || t.kind != appNode {
		return t
	}
	switch a := t.args; t.text {
	case fSelect:
		set, isSet := numbered(a[0], "|set.")
		m, isM := v.machineOf(a[1])
		if isSet && isM {
			return boolLit(set>>m&1 != 0)
		}
	case "=":
		l, isL := v.machineOf(a[0])
		r, isR := v.machineOf(a[1])
		if isL && isR {
			return boolLit(l == r)
		}
	case "not":
		if a[0] == smtTrue || a[0] == smtFalse {
			return boolLit(a[0] == smtFalse)
		}
	case "and":
		if slices.Contains(a, smtFalse) {
			return smtFalse
		}
	case "or":
		if slices.Contains(a, smtTrue) {
			return smtTrue
		}
		if slices.Contains(a, smtFalse) {
			return or(slices.DeleteFunc(slices.Clone(a), func(x term) bool { return x == smtFalse })...)
		}
	case "=>":
		switch {
		case a[0] == smtFalse || a[1] == smtTrue:
			return smtTrue
		case a[1] == smtFalse:
			return not(a[0])
		}
	}
	return t
}

// machinesIn is how many of a finite world's machines, and null, are in set or map c, counted one by one: the solver
// is slow to count by a seq of keys.
func (v *verifier) machinesIn(c term, t *ty, pos Pos) term {
	n := 0
	var unsure []term
	for _, r := range v.domain(sortM) {
		switch in := v.folded(v.s.has(c, t, r, pos)); in {
		case smtTrue:
			n++
		case smtFalse:
		default:
			unsure = append(unsure, ite(in, intLit(1), intLit(0)))
		}
	}
	if unsure == nil {
		return intLit(int64(n))
	}
	return app("+", append(unsure, intLit(int64(n)))...)
}

// guards are what bound variable b's type, standing for term, requires of it.
func (x *exec) guards(st *sstate, e *QuantExpr, b Param, t term) []term {
	var out []term
	switch ty := x.v.s.ty(b.Type); {
	case ty.kind == kPerm && x.v.prog.MachineByID[ty.name] != nil:
		out = append(out, x.v.kindIs(t, x.v.prog.MachineByID[ty.name]))
	case ty.kind == kEvent && ty.name != "":
		out = append(out, isEvent(t, ty.name))
	case ty.kind == kSeq:
		out = append(out, x.v.s.wellFormed(ty, t, e.Pos))
	default:
	}
	if e.New {
		if x.pre == nil {
			panic(unsupported(e.Pos, "forall new outside a handler"))
		}
		out = append(out, sel(st.g.sent, t), not(sel(x.pre.sent, t)))
	}
	return out
}

// refs are a finite world's machines, without null.
func (v *verifier) refs() []term {
	out := make([]term, v.finite, v.finite+1)
	for j := range out {
		out[j] = mref(j)
	}
	return out
}

// domainOf is domain for values of type t: in a world of known kinds, a set of machines of one kind takes only the sets
// of them, null in or out; spelling out sets holding another kind doubles the instances per such machine.
func (v *verifier) domainOf(t *ty, sort string) []term {
	if t.kind == kSet && v.kinds != nil && v.isMachine(t.elem) {
		return v.subsetsOf(t.elem)
	}
	return v.domain(sort)
}

// subsetsOf are a finite world's sets of machines of type elem, null in or out.
func (v *verifier) subsetsOf(elem *ty) []term {
	others := 0
	for j, k := range v.kinds {
		if !isOf(k, elem) {
			others |= 1 << j
		}
	}
	var out []term
	for bits := range 1 << (v.finite + 1) {
		if bits&others == 0 {
			out = append(out, subset(bits))
		}
	}
	return out
}

// domain is every value of sort in a finite world, for machines (its own, then null) and sets of them; nil otherwise.
func (v *verifier) domain(sort string) []term {
	var out []term
	switch {
	case v.finite == 0:
	case sort == sortM:
		out = append(v.refs(), nullM)
	case sort == sortMs:
		for bits := range 1 << (v.finite + 1) {
			out = append(out, subset(bits))
		}
	}
	return out
}
