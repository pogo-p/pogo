package p

import (
	"cmp"
	"context"
	"errors"
	"fmt"
	"maps"
	"math"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"golang.org/x/sync/errgroup"

	"github.com/pogo-p/pogo/internal/smt"
)

// The counterexample search unrolls the program from its initial states one step at a time, as TLC explores a
// model: in a world of n machines the machine sort is finite, so the solver can answer sat with a model, and the
// model is the trace. Invariants proved by induction need no search; the search runs on those that weren't.

// Counterexample is a trace from an initial state to one where What fails, or with Induction set, one step from a
// state where the proof's invariants hold to one where What fails: the invariants aren't inductive, though What may
// hold in every reachable state.
type Counterexample struct {
	What      string // "invariant X", an assertion in a handler, or "spec X", which ends in a hot state
	At        Pos
	Hot       string   `json:",omitempty"` // that state: nothing is left to do after the steps
	Induction string   `json:",omitempty"` // the step that breaks the induction, as in Obligation.Step
	Machines  int      // machines in the world searched
	Witness   []string `json:",omitempty"` // for an invariant forall (x...) :: P, the x where P fails
	Steps     []Step   // Steps[0] is the initial state
	Abstract  bool     // a step ran a loop as its invariants say, not iteration by iteration: it may not be reachable
	Replayed  bool     // the interpreter ran the steps and reached the model's every state, or failed in the last step
	Unplayed  string   `json:",omitempty"` // when not, why: where the interpreter and the model part, or what it can't run
	Broken    bool     // replayed, the interpreter evaluates the invariant in the last state and finds it fails
	Explicit  bool     // found by the explicit search: the interpreter's own steps, not a model's
	Unbroken  string   `json:",omitempty"` // replayed, why it doesn't
	Hint      string   `json:",omitempty"` // for a state before an induction step, the invariant it may lack
	overtakes bool     // it takes a message before one that P takes first: no run takes these steps
}

// World is the counterexample's world: "1 machine", "3 machines".
func (c Counterexample) World() string { return machines(c.Machines) }

// After counts the steps to where it breaks.
func (c Counterexample) After() string { return plural(len(c.Steps)-1, "step") }

func (c Counterexample) key() string { return c.What + "@" + c.At.String() }

// confirmed says that a run from an initial state breaks it.
func (c Counterexample) confirmed() bool { return c.Broken && c.Induction == "" }

func machines(n int) string { return plural(n, "machine") }

// plural is n what, with an s unless n is 1.
func plural(n int, what string) string {
	if n == 1 {
		return "1 " + what
	}
	return strconv.Itoa(n) + " " + what + "s"
}

// Step is one step of a trace: what ran, and the machines and specs it changed (in the first state, all, and the
// messages in flight).
type Step struct {
	Action   string   `json:",omitempty"`
	Sends    []string `json:",omitempty"`
	State    []string
	InFlight []string `json:",omitempty"`
}

// Search reports what the search covered.
type Search struct {
	Depth, Machines, Messages int
	Keys                      int // most keys of a set or map over an unbounded sort in a starting state
	// Reached is, per world of 1, 2... machines, the steps searched without the solver giving up; -1: none, or cut
	// short, as smaller worlds had every trace
	Reached    []int
	Empty      []int    `json:",omitempty"` // machine counts whose every world has no initial state: nothing to search
	Induction  int      // steps searched for a counterexample to the induction
	Unstarted  []string `json:",omitempty"` // steps no state where the invariants hold runs: their induction wasn't searched
	Unknown    []string `json:",omitempty"` // where the solver gave up
	Untraced   []string `json:",omitempty"` // invariants searched for with no counterexample found
	Explored   int      // concrete states the explicit search visited
	Unexplored []string `json:",omitempty"` // worlds the explicit search didn't finish, and why
	// Exhausted: the explicit search visited every state reachable in every world of up to Machines machines, from
	// every initial state (with Bounded, those whose sets, maps and seqs hold up to Keys elements), checking each step and state
	Exhausted, Bounded bool
	Flat               bool     `json:",omitempty"` // with Bounded, an any inside an any's value holds no collection or tuple either
	Reduced            []string `json:",omitempty"` // worlds SymmetryAuto's probe reduced, with its states per state up to renaming
	SeqCap             int      `json:",omitempty"` // the trace search skipped runs where a seq outgrew this many elements
}

// worlds are those searched.
func (s Search) worlds() string {
	if s.Machines > 1 {
		return fmt.Sprintf("worlds of 1 to %s", machines(s.Machines))
	}
	return "worlds of " + machines(1)
}

// ends says where no run that ends in a hot state was found, if the search looked for one, and what looks further.
func (s Search) ends(looked bool) string {
	if !looked {
		return "pogo check looks at that"
	}
	return fmt.Sprintf("no run ends in one in the %d states explored in %s; pogo check looks further, and at runs that never end",
		s.Explored, s.worlds())
}

// Covered says what an exhausted explicit search covered: the states, the worlds and the initial states.
func (s Search) Covered() string {
	out := fmt.Sprintf("all %d states reachable in %s", s.Explored, s.worlds())
	if s.Bounded {
		out += fmt.Sprintf(" from initial states whose sets, maps and seqs hold up to %d elements", s.Keys)
	}
	return out + s.flat()
}

// flat says what Flat leaves out.
func (s Search) flat() string {
	if !s.Flat {
		return ""
	}
	return ", with no collection or tuple in an any inside another any"
}

// Nothing says no world had an initial state, so finding no trace means nothing.
func (s Search) Nothing() bool { return s.Machines > 0 && len(s.Empty) == s.Machines }

// Uninhabited says which worlds have no initial state, with Nothing: all of them.
func (s Search) Uninhabited() string {
	worlds := "a world of " + machines(1)
	if s.Machines > 1 {
		worlds = fmt.Sprintf("any world of 1 to %s", machines(s.Machines))
	}
	out := "the init conditions leave no initial state in " + worlds
	if s.Bounded {
		out += fmt.Sprintf(" with up to %d elements in sets, maps and seqs", s.Keys)
	}
	return out + s.flat()
}

// Inductive says which steps the search for a counterexample to the induction took, and from what states.
func (s Search) Inductive() (steps, from string) {
	return plural(s.Induction, "step"), fmt.Sprintf("up to %s and %s", machines(s.Machines), plural(s.Messages, "message"))
}

// Traces says how deep the search for traces went in each world.
func (s Search) Traces() string {
	var parts []string
	for i, d := range s.Reached {
		switch {
		case slices.Contains(s.Empty, i+1):
			parts = append(parts, machines(i+1)+": no initial state")
		case d < 0:
			parts = append(parts, machines(i+1)+": none")
		default:
			parts = append(parts, machines(i+1)+": "+plural(d, "step"))
		}
	}
	if len(parts) == 0 {
		return "not searched"
	}
	out := fmt.Sprintf("searched %s; sets, maps and seqs start with up to %d elements", strings.Join(parts, ", "), s.Keys)
	if s.SeqCap > 0 {
		out += fmt.Sprintf("; runs where a seq outgrew %d elements not searched", s.SeqCap)
	}
	if s.Explored > 0 {
		out += fmt.Sprintf("; explicit search: %d states", s.Explored)
	}
	return out
}

// target is something the search tries to break at one depth: an invariant, or an assertion of the step before.
type target struct {
	what      string
	at        Pos
	viol      term // holds in a state where it is broken
	witnesses []witness
	spec      *MachineDecl // the one whose start entry it is in
	inv       *Invariant   // nil: an assertion, and a run that fails it comes to none of the step's later ones
}

func (t target) key() string { return Counterexample{What: t.what, At: t.at}.key() }

// witness is a constant standing for one bound variable of an invariant forall (...) :: P; for a label, sent and flying
// say whether it was sent and is in flight.
type witness struct {
	name            string
	c, sent, flying term
}

// choice is one handler a step can run, and whether it ran a loop as its invariants say.
type choice struct {
	handler
	looped bool
}

// unrolling is a program unrolled from its initial states in a finite world: of the given kinds, or with kinds nil,
// any.
type unrolling struct {
	v           *verifier
	q           *query
	kinds       []*MachineDecl
	plain       bool       // solved without model-based instantiation, after cvc5 rejected a query with it
	named       bool       // explored without symmetry, after a value that no table has was read
	relaxed     bool       // its initial states skip the quantified init conditions, for refine to add instances of
	quantified  []int      // relaxed, the init conditions skipped
	keys        []keyConst // the initial state's key constants, which instances of the init conditions may take
	gs          []*globals // the state after each step
	unstarted   *globals   // the one before the specs' start entries, if any has one
	startLooped bool       // those ran a loop as its invariants say
	started     term       // where they end, if that isn't assumed (query.ended)
	choices     []term     // which handler each step runs
	labels      []term     // the label it takes
	hs          []choice
	targets     [][]target // per depth
	marks       []mark     // per depth: q's declarations, definitions and assumptions so far, and its size
	sent        []term     // every label sent so far, on whichever path: what each step can take
	gotos       [][]term   // of them, the gotos into each machine
	halted      []term     // whether each machine has stopped
	posts       [][]term   // per step, the labels of the events it may send
	ordered     bool       // a trace took a message before one that P takes first: the search goes by P's order from then on
	width       []int      // per step, the most labels one handler sends
	began       []term     // inOrder's: when each step began
	sentAt      string     // and when each label was sent, by its count
	picks       [][][]pick // per step and handler, what the solver chose in it
	induction   bool       // its first state is any where the invariants hold, not an initial one
}

type mark struct{ decls, defs, hyps, size int }

func (q *query) mark() mark { return mark{len(q.decls), len(q.defs), len(q.hyps), q.size} }

// between are the commands q gained from mark from to mark to.
func (q *query) between(from, to mark) []string {
	cmds := slices.Concat(q.decls[from.decls:to.decls], q.defs[from.defs:to.defs])
	for _, h := range q.hyps[from.hyps:to.hyps] {
		cmds = append(cmds, q.assert(h, Pos{}))
	}
	return cmds
}

// printer prints model values in a world of kinds, numbering its machines from first.
func (s *sorts) printer(kinds []*MachineDecl, first int) printer {
	p := printer{ctors: s.ctors, finite: s.finite, machines: map[string]MachineV{}}
	for j, m := range kinds {
		p.machines[bare(mref(j).text)] = MachineV{ID: j + first, Name: m.Name}
	}
	return p
}

// isTrue and isFalse read a Bool from a model.
func isTrue(v smt.Sexp) bool  { return !v.IsList && v.Atom == "true" }
func isFalse(v smt.Sexp) bool { return !v.IsList && v.Atom == "false" }

// mref is machine j of a finite world.
func mref(j int) term { return con("m", strconv.Itoa(j)) }

// subset is the set of machines whose bits are set, in a finite world; the bit past its machines' is null's.
func subset(bits int) term { return con("set", strconv.Itoa(bits)) }

// numbered is n when t is the symbol prefix followed by n, as mref ("|m.") and subset ("|set.") name theirs.
func numbered(t term, prefix string) (int, bool) {
	s, ok := strings.CutPrefix(t.text, prefix)
	if !ok || t.kind != atomNode {
		return 0, false
	}
	n, err := strconv.Atoi(strings.TrimSuffix(s, "|"))
	return n, err == nil
}

// prelude is the prelude in v's finite world, its machines of the given kinds unless kinds is nil. It declares the
// machine sort as the world's machines and null, and each set of them as a constant: the solver's arrays can't relate
// stores over different constant arrays.
func (v *verifier) prelude(kinds []*MachineDecl) []string {
	sets := make([]int, 1<<(v.finite+1))
	for bits := range sets {
		sets[bits] = bits
	}
	pures, axioms := v.globalDefs()
	return v.preludeOf(kinds, sets, pures, axioms)
}

// setName matches the names subset gives.
var setName = regexp.MustCompile(`\|set\.(\d+)\|`)

// setsIn are the sets script names, as subset numbers them.
func setsIn(script []string) []int {
	named := map[int]bool{}
	for _, c := range script {
		for _, m := range setName.FindAllStringSubmatch(c, -1) {
			bits, _ := strconv.Atoi(m[1]) // digits
			named[bits] = true
		}
	}
	return slices.Sorted(maps.Keys(named))
}

// preludeOf is prelude with these sets alone declared, which must be all that the script names, pures and axioms.
func (v *verifier) preludeOf(kinds []*MachineDecl, sets []int, pures []string, axioms []term) []string {
	var cs []string
	machines := v.domain(sortM)
	for _, r := range machines {
		cs = append(cs, "("+r.text+")")
	}
	if len(cs) == 0 { // a world of no machines (main created none): null alone
		cs = []string{"(" + nullM.text + ")"}
	}
	out := []string{"(declare-datatypes ((" + sortM + " 0)) ((" + strings.Join(cs, " ") + ")))"}
	for _, bits := range sets {
		set := subset(bits)
		out = append(out, "(declare-const "+set.text+" "+sortMs+")")
		for j, r := range machines {
			in := sel(set, r)
			if bits>>j&1 == 0 {
				in = not(in)
			}
			out = append(out, "(assert "+in.String()+")")
		}
	}
	out = append(out, v.s.prelude(pures, axioms, true)...)
	out = append(out, assertAll(v.s.nullKind())...)
	for j, m := range kinds {
		out = append(out, "(assert "+kindIs(mref(j), m).String()+")")
	}
	if kinds == nil && len(v.s.machines()) > 0 { // kinds unknown, but none null
		for _, r := range v.refs() {
			out = append(out, "(assert "+not(kindIsNull(r)).String()+")")
		}
	}
	return out
}

// unrolling is an empty one in v's world. Searches run side by side, so what they read of the program is worked out here, before.
func (v *verifier) unrolling(q *query) *unrolling {
	v.sent()
	return &unrolling{v: v, q: q, kinds: v.kinds}
}

// unroll builds depth steps from the initial states of a world of machines of these kinds, with invs as the targets
// at every depth.
func (v *verifier) unroll(kinds []*MachineDecl, depth int, invs []*Invariant) *unrolling {
	w := v.among(kinds)
	u := w.unrolling(searchQuery(len(kinds)))
	g := w.initialWorld(u)
	var asserts []target
	ends := smtTrue
	if len(w.starting()) > 0 {
		u.unstarted = g
		if g, asserts, ends = w.startSpecs(u.q, g); ends != smtTrue {
			u.started = ends
		}
		u.q.obs, u.startLooped = nil, u.q.looped
	}
	for i := 0; ; i++ {
		u.gs = append(u.gs, g)
		goes := []term{ends} // the run comes to g: a failed assertion stops it, and so does an assume, maybe behind one
		for _, a := range asserts {
			goes = append(goes, not(a.viol))
		}
		past := u.q.define("Bool", "past", and(goes...))
		broken := u.targetsAt(g, invs)
		for j := range broken {
			broken[j].viol = and(past, broken[j].viol)
		}
		u.targets = append(u.targets, append(broken, asserts...))
		u.marks = append(u.marks, u.q.mark())
		if i == depth {
			return u
		}
		u.q.assume(past)
		g, asserts, ends = w.transition(u, g)
	}
}

// targetKeys are the targets of u at any depth, by Counterexample.key, but for the failures that never happen.
func (u *unrolling) targetKeys(never map[failing]bool) []string {
	var out []string
	for _, ts := range u.targets {
		for _, t := range ts {
			if k := t.key(); !never[failing{t.at, t.what}] && !slices.Contains(out, k) {
				out = append(out, k)
			}
		}
	}
	return out
}

// targetsAt are invs as targets in state g. For an invariant forall (x...) :: P, fresh constants stand for the x (and
// for those of foralls under P's ==>), so a model shows where P fails.
func (u *unrolling) targetsAt(g *globals, invs []*Invariant) []target {
	var out []target
	for _, inv := range invs {
		t := target{what: inv.title(), at: inv.Pos, inv: inv}
		if bound, quants, _, _ := peel(inv.Body); len(bound) > 0 {
			guards, core := u.instantiate(g, inv.Body, func(i int) term {
				sort := u.v.s.of(u.v.s.ty(bound[i].Type), quants[i].Pos)
				w := witness{name: bound[i].Name, c: u.q.fresh(sort, "witness."+bound[i].Name)}
				if sort == sortLabel {
					w.sent, w.flying = sel(g.sent, w.c), inFlight(g, w.c)
				}
				t.witnesses = append(t.witnesses, w)
				return w.c
			})
			t.viol = and(append(guards, not(core))...)
		} else {
			t.viol = not(u.v.holds(u.q, g, inv.Body))
		}
		out = append(out, t)
	}
	return out
}

// instantiate is forall e's guards (its bounds and premises) and core in state g, its i-th bound variable at at(i).
func (u *unrolling) instantiate(g *globals, e Expr, at func(i int) term) ([]term, term) {
	bound, quants, premises, core := peel(e)
	x := &exec{v: u.v, q: u.q, logical: true}
	st := &sstate{g: g, pc: smtTrue}
	var guards []term
	for i, b := range bound {
		t := at(i)
		st.bind(b.Name, t)
		guards = append(guards, x.guards(st, quants[i], b, t)...)
	}
	for _, p := range premises {
		guards = append(guards, x.expr(st, p))
	}
	return guards, x.expr(st, core)
}

// initialWorld is an initial state of the world's machines: each in its start state with the goto into it in
// flight, nothing received, and the init conditions holding.
func (v *verifier) initialWorld(u *unrolling) *globals {
	q := u.q
	g := v.fresh(q)
	sent := noLabels
	for j, m := range u.kinds {
		r := mref(j)
		var arg term
		if a := v.s.entryArg(m.Start); a != nil {
			arg = q.fresh(v.s.of(a, m.Pos), "startArg")
			q.assume(v.typed(a, arg, true, m.Pos))
		}
		q.assume(eq(sel(g.st[m], r), con("s", m.Name, m.Start.Name)))
		q.assume(notWaiting(g, m, r))
		l := label(r, gotoAct(m, m.Start, arg), intLit(int64(j)))
		u.sent, u.gotos = append(u.sent, l), append(u.gotos, []term{l})
		u.halted = append(u.halted, smtFalse)
		sent = store(sent, l, smtTrue)
	}
	for _, sp := range v.s.specs() {
		q.assume(eq(g.spec[sp], con("s", sp.Name, sp.Start.Name)))
	}
	q.assume(eq(g.recv, noLabels))
	q.assume(eq(g.sent, sent))
	g.count = intLit(int64(len(u.kinds)))
	q.labels = u.sent
	v.unordered(q, g)
	var quants []int // the init conditions a relaxed world leaves out: their quantifiers are over more than its machines and abstract types
	for i, e := range v.prog.Proofs.Inits {
		if scratch := (&query{name: q.name}); !v.onAbstract(e) && quantified(scratch, v.holds(scratch, g, e)) {
			quants = append(quants, i)
		}
	}
	u.keys = v.bounded(q, g, u.kinds, len(quants) > 0)
	for i, e := range v.prog.Proofs.Inits {
		if u.relaxed && slices.Contains(quants, i) {
			continue
		}
		q.assume(v.holds(q, g, e))
	}
	if u.relaxed {
		u.quantified = quants
	}
	return g
}

// finiteKeys bounds the keys of each set and map over an unbounded sort in a searched state, unless the init
// conditions need more (fitKeys).
const finiteKeys = 3

// fitKeys raises v.keys until every machine's initial states have sets and maps that small, up to 8 times
// finiteKeys: a smaller bound leaves the search no initial state, so it would find nothing.
func (v *verifier) fitKeys(ctx context.Context, bin string, timeout time.Duration) error {
	if _, some := v.keyBounds(); !some { // no bound to fit
		return nil
	}
	for k := finiteKeys; k <= 8*finiteKeys; k *= 2 {
		v.keys = k
		fits := true
		for _, kinds := range kindings(v.s.machines(), 1) {
			res, err := v.worldOf(kinds, 0, nil).initial(ctx, bin, timeout)
			if err != nil {
				return err
			}
			if res == smt.Unsat {
				fits = false
				break
			}
		}
		if fits {
			return nil
		}
	}
	v.keys = finiteKeys // no bound fits: the init conditions contradict themselves, which the proof reports
	return nil
}

// initial checks that w has an initial state; model-based instantiation, or cvc5 answers unknown to quantified init
// conditions either way.
func (w world) initial(ctx context.Context, bin string, timeout time.Duration) (smt.Result, error) {
	w.unstepped = true
	var asserts []string
	if w.u.started != nil {
		asserts = []string{w.u.q.assert(w.u.started, Pos{})}
	}
	return w.sat(ctx, bin, timeout, true, asserts...)
}

// sat is once without a model to read; Unknown where the solver fails.
func (w world) sat(ctx context.Context, bin string, timeout time.Duration, mbqi bool, asserts ...string) (smt.Result, error) {
	s, res, err := w.once(ctx, bin, timeout, mbqi, asserts...)
	if s != nil {
		_ = s.Close()
	}
	if _, failed := solverFailed(ctx, err); failed || errors.Is(err, smt.ErrOverdue) {
		return smt.Unknown, nil // the solver can't say: the search finds out
	}
	return res, err
}

// start starts an incremental solver on w's initial states, with model-based instantiation if mbqi.
func (w world) start(ctx context.Context, bin string, timeout time.Duration, mbqi bool) (*smt.Solver, error) {
	s, err := smt.Start(ctx, bin)
	if err != nil {
		return nil, err
	}
	if err := w.load(s, timeout, mbqi); err != nil {
		_ = s.Close()
		return nil, err
	}
	return s, nil
}

// once checks w's initial states with asserts on a solver of its own, with model-based instantiation if mbqi; the
// caller reads the model from it, and closes it. Outside incremental mode cvc5 solves some of these many times
// faster, and answers some it gives up on incrementally.
func (w world) once(ctx context.Context, bin string, timeout time.Duration, mbqi bool, asserts ...string) (
	*smt.Solver, smt.Result, error) {
	s, err := smt.StartOnce(ctx, bin)
	if err != nil {
		return nil, smt.Unknown, err
	}
	if err := w.load(s, timeout, mbqi, asserts...); err != nil {
		_ = s.Close()
		return nil, smt.Unknown, err
	}
	res, err := s.Check()
	return s, res, err
}

// load sends s w's initial states and asserts.
func (w world) load(s *smt.Solver, timeout time.Duration, mbqi bool, asserts ...string) error {
	to := w.u.q.mark()
	if w.unstepped {
		to = w.u.marks[0]
	}
	if w.hyps != nil {
		to.hyps = *w.hyps
	}
	cmds := slices.Concat(smt.Tuning(), w.u.v.s.searchTuning(mbqi), []string{setLogic}, w.prelude, w.u.q.between(mark{}, to), asserts)
	if err := s.Do(cmds...); err != nil {
		return err
	}
	if timeout > 0 {
		return s.SetTimeout(timeout)
	}
	return nil
}

// searchQuery is a search's query over n machines: it looks for runs failing an assert.
func searchQuery(n int) *query {
	return &query{name: fmt.Sprintf("search %d machines", n), seeking: true}
}

// solverFailed is err's solver error, when the solver rejected a query rather than the run being cancelled.
func solverFailed(ctx context.Context, err error) (*smt.Error, bool) {
	se := (*smt.Error)(nil)
	return se, errors.As(err, &se) && ctx.Err() == nil
}

// keyBounds are the variables of each machine holding seqs, or sets or maps over unbounded sorts, nested or not, and
// whether there are any.
func (v *verifier) keyBounds() (map[*MachineDecl]map[string]*ty, bool) {
	bounds, some := map[*MachineDecl]map[string]*ty{}, false
	for _, m := range v.prog.Machines {
		bounds[m] = map[string]*ty{}
		for _, vs := range m.Vars {
			if t := v.s.ty(vs.Type); v.unbounded(t, vs.Pos) {
				for _, n := range vs.Names {
					bounds[m][n] = t
					some = true
				}
			}
		}
	}
	return bounds, some
}

// unbounded says t holds a seq, a set or map over an unbounded sort, or an any that may hold a collection or tuple, but in a
// set's or map's key.
func (v *verifier) unbounded(t *ty, pos Pos) bool {
	switch t.kind {
	case kSet, kMap:
		if v.s.keySort(keyOf(t), pos) != sortM {
			return true
		}
		return t.kind == kMap && v.unbounded(t.elem, pos)
	case kTuple, kNamed:
		return slices.ContainsFunc(t.elems, func(e *ty) bool { return v.unbounded(e, pos) })
	case kSeq:
		return true
	case kAny:
		return slices.ContainsFunc(v.s.anys.list, (*ty).holdsOthers)
	default:
		return false
	}
}

// bounded keeps g's sets and maps over unbounded sorts to v.keys keys, nested ones too, as P's are finite: a trace
// then starts from a state a program can be in. kinds are the world's machines, or nil for any. With ascending, int
// keys ascend: a set of up to v.keys ints then has one encoding, not many, which the solver needs to settle quantified
// init conditions, though elsewhere it only makes the first initial states larger. It returns the keys' constants.
func (v *verifier) bounded(q *query, g *globals, kinds []*MachineDecl, ascending bool) []keyConst {
	bounds, _ := v.keyBounds()
	var keys []keyConst
	for j := range v.finite {
		for _, m := range v.prog.Machines {
			if !m.Spec && (kinds == nil || kinds[j] == m) {
				for _, n := range slices.Sorted(maps.Keys(bounds[m])) {
					v.boundKeys(q, bounds[m][n], sel(g.fields[m][n], mref(j)), m.Pos, n, ascending, &keys)
				}
			}
		}
	}
	for _, sp := range v.prog.Machines {
		if vars, ok := g.svars[sp]; ok {
			for _, n := range slices.Sorted(maps.Keys(bounds[sp])) {
				v.boundKeys(q, bounds[sp][n], vars[n], sp.Pos, n, ascending, &keys)
			}
		}
	}
	return keys
}

// keyConst is a constant standing for a key of a bounded set or map coll, its sort, and coll's path: the variable,
// then ".field" into a tuple and "[]" into a map's values; base is what coll holds at other keys.
type keyConst struct {
	sort, path string
	t, coll    term
	base       string
}

// boundKeys keeps x, of type t at path, to v.keys keys in each set or map over an unbounded sort it holds, adding the
// keys' constants to keys; int keys ascend if asked.
func (v *verifier) boundKeys(q *query, t *ty, x term, pos Pos, path string, ascending bool, keys *[]keyConst) {
	switch t.kind {
	case kSet, kMap:
		key := v.s.keySort(keyOf(t), pos)
		elem, deep := "", false // deep: a map's values need bounds too
		if t.kind == kMap {
			elem, deep = v.s.of(t.elem, pos), v.unbounded(t.elem, pos)
		}
		if key == sortM { // the world's machines are finite: only a map's values may need bounds
			if deep {
				for _, r := range v.domain(sortM) {
					e := q.fresh(elem, "val")
					v.boundKeys(q, t.elem, e, pos, path+"[]", ascending, keys)
					// the whole option: with only a present key's value said, cvc5 gives up on blocked states
					q.assume(eq(sel(x, r), ite(q.fresh("Bool", "in"), some(elem, e, v.s), none(elem, v.s))))
				}
			}
			return
		}
		c, last := v.s.zero(t, pos), term(nil)
		base := "false"
		if elem != "" {
			base = bare(none(elem, v.s).String())
		}
		for range v.keys {
			val := q.fresh("Bool", "in") // a set may hold fewer keys, or none
			if elem != "" {
				val = q.fresh(v.s.option(elem), "val")
				if deep {
					e := q.fresh(elem, "val")
					v.boundKeys(q, t.elem, e, pos, path+"[]", ascending, keys)
					val = ite(q.fresh("Bool", "in"), some(elem, e, v.s), none(elem, v.s))
				}
				if f := v.typed(t.elem, optVal(elem, val, v.s), true, pos); f != smtTrue {
					q.assume(implies(isSome(elem, val, v.s), f))
				}
			}
			k := q.fresh(key, "key")
			q.assume(v.typed(keyOf(t), v.s.fromKey(keyOf(t), k, pos), true, pos))
			if ascending && keyOf(t).kind == kInt && last != nil {
				q.assume(app("<", last, k))
			}
			last = k
			*keys = append(*keys, keyConst{key, path, k, x, base})
			c = store(c, k, val)
		}
		q.assume(eq(x, c))
	case kTuple, kNamed:
		for i, e := range t.elems {
			v.boundKeys(q, e, v.s.field(t, i, x, pos), pos, path+"."+fieldName(t, i), ascending, keys)
		}
	case kSeq: // up to v.keys elements, defaults past them
		n, zero := q.fresh(sortInt, "len"), v.s.zero(t.elem, pos)
		q.assume(and(app("<=", atom("0"), n), app("<=", n, intLit(int64(v.keys)))))
		arr, elem, deep := v.s.emptyArr(t.elem, pos), v.s.of(t.elem, pos), v.unbounded(t.elem, pos)
		for i := range v.keys {
			e := q.fresh(elem, "elem")
			if deep {
				v.boundKeys(q, t.elem, e, pos, path+"[]", ascending, keys)
			}
			q.assume(v.typed(t.elem, e, true, pos))
			arr = store(arr, intLit(int64(i)), ite(app("<", intLit(int64(i)), n), e, zero))
		}
		q.assume(eq(x, v.s.mkSeq(t, n, arr, pos)))
	case kAny: // the whole value, as for an option: told only what it holds, cvc5 gives up on blocked states
		val := anyNull
		for _, w := range v.s.anys.list {
			if t == tyNested && w.holdsOthers() { // or this wouldn't end
				continue
			}
			mk, _, _ := v.s.wrap(w, pos)
			e := q.fresh(v.s.of(w, pos), "held")
			v.boundKeys(q, w, e, pos, path, ascending, keys)
			val = ite(q.fresh("Bool", "in"), app(mk, e), val)
		}
		q.assume(eq(x, ite(q.fresh("Bool", "none"), anyNull, val))) // null outermost: the solver tries it early
	default:
	}
}

// fieldName is a tuple's i-th field's name, or its index.
func fieldName(t *ty, i int) string {
	if i < len(t.names) && t.names[i] != "" {
		return t.names[i]
	}
	return strconv.Itoa(i)
}

// keyOf is a set's element or a map's key; nil for anything else.
func keyOf(t *ty) *ty {
	if t.kind == kSet {
		return t.elem
	}
	if t.kind == kMap {
		return t.key
	}
	return nil
}

// held is what `in` looks up in collection t: a seq's elements, a set's, a map's keys; nil otherwise.
func held(t *ty) *ty {
	if t.kind == kSeq {
		return t.elem
	}
	return keyOf(t)
}

// transition adds one step from pre: some machine takes an enabled label. It returns the state after, the step's
// assertions as targets, and where its handlers end (query.ended).
func (v *verifier) transition(u *unrolling, pre *globals) (*globals, []target, term) {
	q := u.q
	q.labels = u.sent
	l := q.fresh(sortLabel, "label")
	c := q.fresh(sortInt, "step")
	u.labels, u.choices = append(u.labels, l), append(u.choices, c)
	type taken struct {
		chosen term
		post   *globals
	}
	var posts []taken
	first, width := len(u.hs) == 0, 0
	var opts, sent []term
	var picks [][]pick
	gotos := make([][]term, len(u.kinds))
	var asserts []target
	ends, halts := smtTrue, v.sends(haltEvent)
	i := 0
	for j, m := range u.kinds {
		r := mref(j)
		if u.halted[j] != smtFalse {
			q.assume(implies(u.halted[j], not(eq(targetOf(l), r))))
		}
		idle := q.define("Bool", "idle", not(entering(pre, m, r, u.gotos[j])))
		var hs []handler
		var stops []term
		for _, s := range m.States {
			hs = append(hs, handler{m: m, s: s})
			for _, ev := range append(v.s.events(), nullEvent) {
				if t := s.on(ev); t != nil && t.Kind != Defer {
					hs = append(hs, handler{m: m, s: s, ev: ev})
				} else if t == nil && ev == haltEvent && halts {
					hs = append(hs, handler{m: m, s: s, ev: ev, halt: true})
				}
			}
		}
		seen := 0
		for k := 0; ; k++ {
			if k == len(hs) { // then resumes at the receives m's handlers, and these resumes, wait in
				for ; seen < len(v.s.recvs.list); seen++ {
					if p := v.s.recvs.list[seen]; p.m == m && p.world == len(v.domain(sortM)) {
						hs = append(hs, p.resumes()...)
						if halts && !p.always(haltEvent) {
							hs = append(hs, handler{m: m, s: p.state, ev: haltEvent, wait: p, halt: true})
						}
					}
				}
				if k == len(hs) {
					break
				}
			}
			h := hs[k]
			s, ev := h.s, h.ev
			chosen := eq(c, intLit(int64(i)))
			i++
			q.assume(implies(chosen, v.firstTaken(q, pre, h, l, r)))
			hn, on := len(q.hyps), len(q.obs)
			var t took
			if h.halt || h.wait == nil && ev != "" && s.on(ev).Kind == Ignore {
				t.post, t.ends = v.dropping(q, pre, m, l, r, h.wait != nil), smtTrue
				if h.halt {
					t.halts = []term{smtTrue}
				}
			} else {
				t = v.take(q, pre, h, l, r, nil, false)
				sent, gotos[j], width = append(sent, t.sends...), append(gotos[j], t.gotos...), max(width, len(t.sends))
			}
			for _, pc := range t.halts {
				stops = append(stops, and(chosen, pc))
			}
			if first {
				u.hs = append(u.hs, choice{h, t.looped})
			}
			picks = append(picks, t.picks)
			for k := hn; k < len(q.hyps); k++ {
				q.hyps[k] = implies(chosen, q.hyps[k])
			}
			for _, ob := range q.obs[on:] {
				if ob.program {
					asserts = append(asserts, target{what: ob.what, at: ob.at, viol: and(chosen, not(ob.term))})
				}
			}
			q.obs = q.obs[:on]
			if t.post == nil { // it never ends: no step follows, but an assertion in it may fail
				t.post = pre
			}
			ends = and(ends, implies(chosen, t.ends))
			var guard term
			switch {
			case h.wait != nil:
				guard = and(eq(targetOf(l), r), h.waiting(pre, l))
			case ev == nullEvent: // any label to r will do: its start goto is always one
				guard = and(eq(targetOf(l), r), rests(pre, m, s, r), idle)
			default:
				guard = and(eq(targetOf(l), r), ready(pre, m, s, l, labelKind(m, s, ev, l)))
				if ev != "" {
					guard = and(guard, idle)
				}
			}
			q.assume(implies(chosen, guard))
			opts = append(opts, chosen)
			posts = append(posts, taken{chosen, t.post})
		}
		if len(stops) > 0 {
			u.halted[j] = q.define("Bool", "halted", or(append(stops, u.halted[j])...))
		}
	}
	q.assume(or(opts...))
	u.picks = append(u.picks, picks)
	var known []term
	for _, k := range u.sent {
		known = append(known, eq(l, k))
	}
	q.assume(or(known...)) // the label taken is one sent before
	u.sent, u.width = append(u.sent, sent...), append(u.width, width)
	u.posts = append(u.posts, slices.DeleteFunc(slices.Clone(sent), func(l term) bool {
		return slices.ContainsFunc(gotos, func(ls []term) bool { return slices.Contains(ls, l) })
	}))
	for j := range gotos {
		u.gotos[j] = append(u.gotos[j], gotos[j]...)
	}
	// The state after is whichever the chosen handler leaves, as an ite over the handlers that change each part.
	pick := func(sort, hint string, get func(*globals) term) term {
		t := get(pre)
		for i := len(posts) - 1; i >= 0; i-- {
			if x := get(posts[i].post); x != get(pre) {
				t = ite(posts[i].chosen, x, t)
			}
		}
		return q.define(sort, hint, t)
	}
	next := pre.clone()
	for _, m := range v.s.machines() {
		next.st[m] = pick("(Array "+sortM+" "+sym("S", m.Name)+")", m.Name, func(g *globals) term { return g.st[m] })
		for _, f := range slices.Sorted(maps.Keys(pre.fields[m])) {
			next.fields[m][f] = pick("(Array "+sortM+" "+v.varSort(m, f)+")", m.Name+"."+f, func(g *globals) term { return g.fields[m][f] })
		}
	}
	for _, sp := range v.s.specs() {
		next.spec[sp] = pick(sym("S", sp.Name), sp.Name, func(g *globals) term { return g.spec[sp] })
		for _, f := range slices.Sorted(maps.Keys(pre.svars[sp])) {
			next.svars[sp][f] = pick(v.varSort(sp, f), sp.Name+"."+f, func(g *globals) term { return g.svars[sp][f] })
		}
	}
	next.sent = pick(sortLabels, "sent", func(g *globals) term { return g.sent })
	next.recv = pick(sortLabels, "recv", func(g *globals) term { return g.recv })
	if pre.known != nil {
		next.known = pick(sortKnown, "known", func(g *globals) term { return g.known })
		next.past = pick(sortPast, "past", func(g *globals) term { return g.past })
	}
	// Each step's labels count from where the last step's could have reached, so labels of different steps have
	// different concrete counts.
	next.count = plus(pre.count, len(sent))
	return next, asserts, q.define("Bool", "ends", ends)
}

// stuckStep is a step a command couldn't prove invariants invs after.
type stuckStep struct {
	c    vcmd
	h    handler
	invs []*Invariant
	step string
}

// world is an encoding ready to solve, and where it searches.
type world struct {
	u       *unrolling
	prelude []string
	where   string
	hyps    *int // loaded, only the first hyps of u's query: a refiner's world, without its instances
	// unstepped: loaded, only the initial states of an unrolling, without its steps
	unstepped bool
}

// solve searches w: the counterexamples found, the steps searched without the solver giving up (-1: none), and
// where it gave up.
func (w world) solve(ctx context.Context, bin string, o VerifyOptions) ([]Counterexample, int, []string, error) {
	dump := ""
	if o.Dump != "" && w.u.kinds != nil {
		dump = filepath.Join(o.Dump, "search-"+strings.ReplaceAll(kindNames(w.u.kinds), ", ", "-")+".smt2")
	}
	found, gaveUp, err := w.u.run(ctx, bin, w.prelude, o.SearchTimeout, dump, o.FailFast && !w.u.induction)
	if se, failed := solverFailed(ctx, err); failed {
		if !w.u.plain { // cvc5 rejected a query with model-based instantiation: again without
			w.u.plain = true
			return w.solve(ctx, bin, o)
		}
		return nil, -1, []string{w.where + " (" + se.Msg + ")"}, nil
	}
	if err != nil || gaveUp < 0 {
		return found, len(w.u.targets) - 1, nil, err
	}
	where := w.where
	if w.u.kinds != nil {
		where += ", " + plural(gaveUp, "step")
	}
	return found, gaveUp - 1, []string{where}, nil
}

// worldRace stops the search of each world beaten: smaller worlds have a trace for its every target, and theirs are
// the ones kept. Which worlds are beaten in the end depends on the traces, not on which solver was first.
type worldRace struct {
	mu     sync.Mutex
	traced map[string]int // per target, the machines of the smallest world with a trace
	worlds []*searching
}

// searching is a world of n machines being searched for targets, by Counterexample.key.
type searching struct {
	n       int
	targets []string
	stop    context.CancelFunc
}

// start is ctx for searching w, cancelled once w is beaten.
func (s *worldRace) start(ctx context.Context, w *searching) context.Context {
	ctx, w.stop = context.WithCancel(ctx)
	s.mu.Lock()
	s.worlds = append(s.worlds, w)
	s.mu.Unlock()
	s.found(nil)
	return ctx
}

// found records traces and stops the worlds they beat.
func (s *worldRace) found(cs []Counterexample) {
	s.mu.Lock()
	defer s.mu.Unlock()
	for _, c := range cs {
		if n, ok := s.traced[c.key()]; !ok || c.Machines < n {
			s.traced[c.key()] = c.Machines
		}
	}
	for _, w := range s.worlds {
		if s.beaten(w) {
			w.stop()
		}
	}
}

func (s *worldRace) beaten(w *searching) bool {
	return len(w.targets) > 0 && !slices.ContainsFunc(w.targets, func(t string) bool {
		n, ok := s.traced[t]
		return !ok || n >= w.n
	})
}

// search looks for traces breaking invs in worlds of 1 to o.Machines machines, up to o.Depth steps, and for
// counterexamples to the induction at each stuck step, on up to o.Workers solvers at once. For each target it keeps
// the trace in the smallest world, then the shortest; a step's induction counterexample only for an invariant
// without a trace. A world stops deepening where the solver first gives up, and altogether once smaller worlds have
// traces for all its targets; an induction world no smaller, in machines and messages, than one the solver gave up in
// is skipped.
func (v *verifier) search(ctx context.Context, bin string, invs []*Invariant, stuck []stuckStep, asserts bool,
	never map[failing]bool, o VerifyOptions, xs []explored, b board) (out []Counterexample, sr Search, err error) {
	_, bounded := v.keyBounds()
	sr = Search{Depth: o.Depth, Machines: o.Machines, Messages: o.Messages, Keys: v.keys, Bounded: bounded,
		Flat: bounded && slices.ContainsFunc(v.s.anys.list, func(t *ty) bool { return hasKind(t, kAny) })}
	type result struct {
		found    []Counterexample
		unknown  []string
		world    int // the world's machines; 0 for an induction or explicit search
		reached  int // for a world, the steps searched
		explicit bool
		explored int  // for an explicit search, the states visited
		empty    bool // the world has no initial state
		// unstarted: an induction search's step, when no world has a state it runs from
		unstarted string
		in        *searching // the world, unless it was searched explicitly
	}
	race := worldRace{traced: map[string]int{}}
	var pre []result // the explicit search's, run beside the proof
	done := map[string]explored{}
	for _, x := range xs {
		done[x.where] = x
		race.found(x.found)
		r := result{found: x.found, explicit: true, explored: x.states}
		if x.reduced > 0 {
			sr.Reduced = append(sr.Reduced, fmt.Sprintf("%s (%.1fx)", x.where, x.reduced))
		}
		if x.why != "" {
			r.unknown = []string{x.where + " (" + x.why + ")"}
		}
		pre = append(pre, r)
	}
	sr.Exhausted = len(xs) > 0
	for n := 1; n <= o.Machines; n++ {
		for _, kinds := range kindings(v.s.machines(), n) {
			sr.Exhausted = sr.Exhausted && done[kindNames(kinds)].full
		}
	}
	open := slices.DeleteFunc(slices.Clone(invs), refutedIn(b)) // what no trace settled yet
	if b.stopped() {
		open, stuck, asserts = nil, nil, false
	}
	var tasks []func(ctx context.Context) (result, error)
	inhabited := map[int]int{} // per machine count searched, its worlds not found empty
	// the largest worlds take longest: started first, they don't finish last
	for n := o.Machines; n >= 1 && (len(open) > 0 || asserts); n-- {
		worlds := kindings(v.s.machines(), n)
		inhabited[n] = len(worlds)
		for _, kinds := range worlds {
			x := done[kindNames(kinds)]
			none := result{world: n, reached: o.Depth, empty: true}
			if x.empty {
				pre = append(pre, none)
				continue
			}
			// every reachable state checked, or nothing left to look for: unrolling it finds nothing more
			if x.why == "" && x.states > 0 {
				continue
			}
			w := v.worldOf(kinds, o.Depth, open)
			in := &searching{n: n, targets: w.u.targetKeys(never)}
			solve := func(ctx context.Context) (result, error) {
				if x.states == 0 { // not known to have an initial state: without one, no trace means nothing
					res, err := w.initial(ctx, bin, o.SearchTimeout)
					if err == nil && res == smt.Unsat && w.u.started != nil { // an assert may fail before the assume: no step follows
						u := *w.u
						u.targets, u.marks = u.targets[:1], u.marks[:1]
						none.found, _, _, err = world{u: &u, prelude: w.prelude, where: w.where}.solve(ctx, bin, o)
					}
					if err != nil || res == smt.Unsat {
						return none, err
					}
				}
				found, reached, unknown, err := w.solve(ctx, bin, o)
				return result{found: found, unknown: unknown, world: n, reached: reached}, err
			}
			tasks = append(tasks, func(all context.Context) (result, error) {
				ctx := race.start(all, in)
				defer in.stop()
				r, err := solve(ctx)
				if err != nil && ctx.Err() != nil && all.Err() == nil { // stopped: beaten
					r, err = result{world: n}, nil
				}
				r.in = in
				race.found(r.found)
				return r, err
			})
		}
	}
	if o.FailFast { // the smallest worlds have the shortest traces
		slices.Reverse(tasks)
	}
	for _, st := range byStep(stuck) {
		if st.invs = slices.DeleteFunc(st.invs, refutedIn(b)); len(st.invs) == 0 {
			continue
		}
		worlds := v.inductionWorlds(st, o)
		if worlds == nil {
			continue
		}
		sr.Induction++
		tasks = append(tasks, func(ctx context.Context) (result, error) {
			var r result
			started := false            // a world has, or may have, a state the step runs from
			var gaveUp []inductionWorld // a world as large in both machines and messages gives up too: skipped
			for _, w := range worlds {
				if slices.ContainsFunc(gaveUp, func(g inductionWorld) bool { return w.n >= g.n && w.k >= g.k }) {
					continue
				}
				found, _, unknown, err := w.solve(ctx, bin, o)
				if len(unknown) > 0 {
					gaveUp, started = append(gaveUp, w), true // the worlds skipped may have one
				}
				r.unknown = append(r.unknown, unknown...)
				if err != nil || len(found) > 0 {
					for i := range found {
						found[i].Induction = st.step
					}
					r.found = found
					return r, err
				}
				if !started {
					res, err := w.initial(ctx, bin, o.SearchTimeout)
					if err != nil {
						return r, err
					}
					started = res != smt.Unsat
				}
			}
			if !started {
				r.unstarted = st.step
			}
			return r, nil
		})
	}
	results := make([]result, len(tasks))
	eg, ctx := errgroup.WithContext(ctx)
	eg.SetLimit(max(1, o.Workers))
	hunt, end := b.until(ctx)
	defer end()
	for i, t := range tasks {
		eg.Go(func() error {
			r, err := t(hunt)
			if b.beaten(ctx, err) {
				return nil
			}
			if results[i] = r; slices.ContainsFunc(r.found, Counterexample.confirmed) {
				b.traced()
			}
			return err
		})
	}
	if err := eg.Wait(); err != nil {
		return nil, sr, err
	}
	results = append(pre, results...)
	best := map[string]int{}
	for _, r := range results {
		if r.in != nil && race.beaten(r.in) { // stopped or not: the report doesn't depend on the solvers' speed
			r = result{world: r.world, reached: -1}
		}
		sr.Explored += r.explored
		if r.empty {
			inhabited[r.world]--
		}
		if r.unstarted != "" {
			sr.Induction--
			sr.Unstarted = append(sr.Unstarted, r.unstarted)
		}
		if r.explicit {
			sr.Unexplored = append(sr.Unexplored, r.unknown...)
		} else {
			sr.Unknown = append(sr.Unknown, r.unknown...)
		}
		if r.world > 0 {
			for len(sr.Reached) < r.world {
				sr.Reached = append(sr.Reached, o.Depth)
			}
			sr.Reached[r.world-1] = min(sr.Reached[r.world-1], r.reached)
		}
		for _, c := range r.found {
			if c.Induction != "" {
				continue
			}
			if i, ok := best[c.key()]; !ok {
				best[c.key()] = len(out)
				out = append(out, c)
			} else if c.Machines < out[i].Machines || c.Machines == out[i].Machines && len(c.Steps) < len(out[i].Steps) {
				out[i] = c
			}
		}
	}
	for _, r := range results {
		for _, c := range r.found {
			if _, traced := best[c.key()]; c.Induction != "" && !traced {
				out = append(out, c)
			}
		}
	}
	if b.stopped() { // nothing was searched to its end
		return out, Search{Depth: sr.Depth, Machines: sr.Machines, Messages: sr.Messages, Keys: sr.Keys, Bounded: sr.Bounded, Flat: sr.Flat,
			Explored: sr.Explored}, nil
	}
	for i := range sr.Reached {
		if inhabited[i+1] == 0 { // no steps searched, whatever the depth
			sr.Empty, sr.Reached[i] = append(sr.Empty, i+1), -1
		}
	}
	for _, inv := range invs {
		what := inv.title()
		if !slices.ContainsFunc(out, func(c Counterexample) bool { return c.What == what }) {
			sr.Untraced = append(sr.Untraced, what)
		}
	}
	if v.capped != nil && v.capped.Load() {
		sr.SeqCap = v.keys + shiftBound
	}
	return out, sr, nil
}

// byStep merges the stuck invariants of each command's step, so one encoding of the step searches for all of them.
func byStep(stuck []stuckStep) []stuckStep {
	var out []stuckStep
	at := map[string]int{}
	for _, st := range stuck {
		key := st.c.name + "/" + st.step
		i, ok := at[key]
		if !ok {
			at[key], i = len(out), len(out)
			out = append(out, stuckStep{st.c, st.h, nil, st.step})
		}
		for _, inv := range st.invs {
			if !slices.Contains(out[i].invs, inv) {
				out[i].invs = append(out[i].invs, inv)
			}
		}
	}
	return out
}

// kindings are the worlds of n machines: each multiset of machine kinds once, as kinds in declaration order.
func kindings(ms []*MachineDecl, n int) [][]*MachineDecl {
	if n == 0 {
		return [][]*MachineDecl{nil}
	}
	var out [][]*MachineDecl
	for i, m := range ms {
		for _, rest := range kindings(ms[i:], n-1) {
			out = append(out, append([]*MachineDecl{m}, rest...))
		}
	}
	return out
}

// inductionWorlds encodes the step of st in worlds of 1 to o.Machines machines with 1 to o.Messages labels sent,
// smallest first; nil when every path of the step aborts.
func (v *verifier) inductionWorlds(st stuckStep, o VerifyOptions) []inductionWorld {
	var out []inductionWorld
	for n := 1; n <= o.Machines; n++ {
		for k := 1; k <= o.Messages; k++ {
			u := v.inductive(n, k, st)
			if u == nil {
				return nil
			}
			out = append(out, inductionWorld{world{u: u, prelude: u.v.prelude(nil),
				where: fmt.Sprintf("%s, %s, %s", st.step, machines(n), plural(k, "message"))}, n, k})
		}
	}
	return out
}

// inductionWorld is a world of n machines and k labels sent, for a counterexample to induction.
type inductionWorld struct {
	world
	n, k int
}

// inductive builds the step of st from a state of an n-machine world with k labels sent where the command's
// premises and goals hold; its targets are st.invs afterwards. Nil when every path of the step aborts.
func (v *verifier) inductive(n, k int, st stuckStep) *unrolling {
	w := v.world(n)
	u := w.unrolling(&query{name: "induction " + st.step})
	u.induction = true
	q := u.q
	pre := w.fresh(q)
	var ls []term
	sent, recv := noLabels, noLabels
	for range k {
		l := q.fresh(sortLabel, "msg")
		ls = append(ls, l)
		sent = store(sent, l, smtTrue)
		recv = store(recv, l, q.fresh("Bool", "received"))
	}
	q.assume(eq(pre.sent, sent))
	q.assume(eq(pre.recv, recv))
	for i, a := range ls {
		q.assume(app("<", countOf(a), pre.count))
		for _, b := range ls[i+1:] {
			q.assume(implies(not(eq(a, b)), not(eq(countOf(a), countOf(b)))))
		}
	}
	q.labels = ls
	w.someOrder(q, pre)
	w.assumeAll(q, pre, st.c.premises, premiseBefore)
	w.assumeAll(q, pre, st.c.goals, goalBefore)
	w.bounded(q, pre, nil, false)
	h, l := st.h, ls[0]
	q.assume(h.guard(pre, l, ls))
	this := q.define(sortM, "this", targetOf(l))
	q.assume(w.firstTaken(q, pre, h, l, this))
	t := w.take(q, pre, h, l, this, nil, false)
	if t.post == nil {
		return nil
	}
	w.assumeAll(q, t.post, st.c.premises, premiseAfter)
	q.obs = nil // the step's assertions were assumed where they stand
	u.gs = []*globals{pre, t.post}
	u.labels, u.choices = []term{l}, []term{atom("0")}
	u.hs = []choice{{h, t.looped}}
	u.picks = [][][]pick{{t.picks}}
	u.marks = []mark{q.mark()}
	u.targets = [][]target{nil, u.targetsAt(t.post, st.invs)}
	u.marks = append(u.marks, q.mark())
	return u
}

// run checks the unrolling depth by depth on one solver: at each depth, whether some target can break there. It
// returns the depth where the solver gave up (-1: it never did). With dump set, it writes what it sent there. With
// first, a confirmed trace ends it.
func (u *unrolling) run(ctx context.Context, bin string, prelude []string, timeout time.Duration, dump string, first bool) ([]Counterexample, int, error) {
	s, err := smt.Start(ctx, bin)
	if err != nil {
		return nil, -1, err
	}
	defer func() { _ = s.Close() }()
	sent := smt.StartOptions()
	do := func(cmds ...string) error {
		if dump != "" {
			sent = append(sent, cmds...)
		}
		return s.Do(cmds...)
	}
	if dump != "" {
		defer func() { _ = os.WriteFile(dump, []byte(strings.Join(sent, "\n")+"\n"), 0o600) }()
	}
	if err := do(slices.Concat(smt.Tuning(), u.v.s.searchTuning(!u.plain), []string{setLogic}, prelude)...); err != nil {
		return nil, -1, err
	}
	if timeout > 0 {
		if err := s.SetTimeout(timeout); err != nil {
			return nil, -1, err
		}
		sent = append(sent, smt.TimeoutCmd(timeout))
	}
	q := u.q
	var out []Counterexample
	found := map[string]bool{}
	var at mark
	u.began = nil
	for d, ts := range u.targets {
		to := u.marks[d]
		cmds := q.between(at, to)
		at = to
		for {
			for u.ordered && len(u.began) < d {
				cmds = append(cmds, u.inOrder(len(u.began))...)
			}
			if err := do(cmds...); err != nil {
				return nil, -1, err
			}
			cmds = nil
			var open []target
			var viols []term
			past := smtTrue // the run passes the assertions already found to fail
			for _, t := range ts {
				if !found[t.key()] {
					open, viols = append(open, t), append(viols, and(past, t.viol))
				} else if t.inv == nil {
					past = and(past, not(t.viol))
				}
			}
			if len(open) == 0 {
				break
			}
			if dump != "" {
				sent = append(sent, fmt.Sprintf("; depth %d", d))
			}
			if err := do("(push 1)", q.assert(or(viols...), Pos{})); err != nil {
				return nil, -1, err
			}
			r, err := s.Check()
			if errors.Is(err, smt.ErrOverdue) { // the solver gave up, and is gone
				return out, d, nil
			}
			if err != nil {
				return nil, -1, err
			}
			if dump != "" {
				sent = append(sent, "(check-sat)")
			}
			var broken []Counterexample
			if r == smt.Sat {
				if broken, err = u.trace(s, d, open); err != nil {
					return nil, -1, err
				}
			}
			if len(broken) > 0 && !broken[0].Replayed {
				again, err := u.withNews(s, d, open, do)
				if errors.Is(err, smt.ErrOverdue) {
					return append(out, broken...), d, nil
				}
				if err != nil {
					return nil, -1, err
				}
				if len(again) > 0 && again[0].Replayed {
					broken = again
				}
			}
			if err := do("(pop 1)"); err != nil {
				return nil, -1, err
			}
			if r == smt.Unsat {
				break
			}
			if len(broken) > 0 && broken[0].overtakes && !u.ordered {
				u.ordered = true
				continue
			}
			// a model under quantifiers can be partial: one that breaks nothing is no answer
			if r == smt.Unknown || len(broken) == 0 || broken[0].overtakes {
				return out, d, nil
			}
			for _, c := range broken {
				out = append(out, c)
				found[c.key()] = true
			}
			if first && slices.ContainsFunc(broken, Counterexample.confirmed) {
				return out, -1, nil
			}
		}
	}
	return out, -1, nil
}

// withNews asks for a trace again, one where each new gives a machine a run could have made there; none where nothing
// is new.
func (u *unrolling) withNews(s *smt.Solver, d int, open []target, do func(...string) error) ([]Counterexample, error) {
	want := u.news(d)
	if len(want) == 0 {
		return nil, nil
	}
	if err := do(u.q.assert(and(want...), Pos{})); err != nil {
		return nil, err
	}
	if r, err := s.Check(); err != nil || r != smt.Sat {
		return nil, err
	}
	return u.trace(s, d, open)
}

// news says each new of the first d steps gives a machine that no earlier step ran and no other new gave, and that it
// starts with the new's payload.
func (u *unrolling) news(d int) []term {
	type birth struct{ on, m term }
	var want []term
	var before []birth
	for i := range d {
		for hi, picks := range u.picks[i] {
			for _, pk := range picks {
				if pk.made == nil {
					continue
				}
				on := and(eq(u.choices[i], intLit(int64(hi))), pk.pc)
				for _, l := range u.labels[:i+1] {
					want = append(want, implies(on, not(eq(targetOf(l), pk.term))))
				}
				for _, b := range before {
					want = append(want, implies(and(on, b.on), not(eq(b.m, pk.term))))
				}
				before = append(before, birth{on, pk.term})
				if pk.arg == nil {
					continue
				}
				start := pk.made.Start
				for _, l := range u.labels[i+1 : d] {
					starts := and(on, eq(targetOf(l), pk.term), isGoto(l, pk.made, start))
					want = append(want, implies(starts, eq(actionOf(l), gotoAct(pk.made, start, pk.arg))))
				}
			}
		}
	}
	return want
}

// trace reads the model: the targets broken at depth d, each with the steps that got there.
func (u *unrolling) trace(s *smt.Solver, d int, open []target) ([]Counterexample, error) {
	n := u.v.finite
	var terms []term
	for _, t := range open {
		terms = append(terms, t.viol)
	}
	for i := range d {
		terms = append(terms, u.choices[i], u.labels[i])
	}
	if u.kinds == nil {
		for j := range n {
			terms = append(terms, app("|kind|", mref(j)))
		}
	}
	vals, err := s.Values(texts(terms))
	if err != nil {
		return nil, err
	}
	kinds := u.kinds
	if kinds == nil {
		for _, k := range vals[len(open)+2*d:] {
			kinds = append(kinds, u.v.s.ctors[bare(k.Atom)].machine)
		}
	}
	p := u.v.s.printer(kinds, 1) // as the interpreter numbers them
	hs := make([]int, d)
	labels := make([]smt.Sexp, d)
	looped := u.startLooped
	for i := range d {
		hs[i], _ = strconv.Atoi(vals[len(open)+2*i].String())
		labels[i] = vals[len(open)+2*i+1]
		looped = looped || u.hs[hs[i]].looped
	}
	var steps []Step
	raws := make([]*rawState, d+1)
	prev, prevSent := map[string]string{}, map[string]bool{}
	for i := range raws {
		if raws[i], err = u.rawState(s, u.gs[i], kinds); err != nil {
			return nil, err
		}
		lines, flying := raws[i].lines(p)
		st := Step{}
		if i == 0 {
			st.InFlight = flying
		}
		for _, k := range slices.Sorted(maps.Keys(lines)) {
			if prev[k] != lines[k] {
				st.State = append(st.State, lines[k])
			}
		}
		prev = lines
		if i > 0 {
			h, lab := u.hs[hs[i-1]], labels[i-1]
			who := p.print(lab.List[1])
			switch {
			case h.wait != nil:
				st.Action = who + " in " + h.s.Name + " receives " + p.print(lab.List[2])
			case h.ev == "":
				st.Action = entersLine(who, h.s, p.arg(lab))
			case h.ev == nullEvent:
				st.Action = nullLine(who, h.s)
			default:
				st.Action = who + " in " + h.s.Name + " takes " + p.print(lab.List[2])
			}
		}
		for _, l := range raws[i].sent {
			k := l.String()
			if prevSent[k] {
				continue
			}
			prevSent[k] = true
			if msg := p.message(l); msg != "" && i > 0 {
				st.Sends = append(st.Sends, msg)
			}
		}
		steps = append(steps, st)
	}
	var unstarted *rawState
	if u.unstarted != nil {
		if unstarted, err = u.rawState(s, u.unstarted, kinds); err != nil {
			return nil, err
		}
	}
	played, unplayed, err := u.replay(s, kinds, hs, labels, unstarted, raws)
	if err != nil {
		return nil, err
	}
	hint := ""
	if u.induction {
		hint = u.nullHint(p, raws[0])
	}
	var out []Counterexample
	for i, t := range open {
		if !isTrue(vals[i]) {
			continue
		}
		c := Counterexample{What: t.what, At: t.at, Machines: n, Steps: steps, Replayed: unplayed == "", Unplayed: unplayed, Hint: hint}
		if t.inv != nil {
			c.Hint = cmp.Or(t.inv.Measure.broken(), hint)
		}
		if t.spec != nil {
			lines, flying := unstarted.lines(p)
			before := Step{InFlight: flying}
			for _, k := range slices.Sorted(maps.Keys(lines)) {
				before.State = append(before.State, lines[k])
			}
			c.Steps = []Step{before, startsBy(t.spec)}
		}
		if played != nil {
			c.overtakes = played.replay.early
		}
		bound := map[string]Value{}
		for _, w := range t.witnesses {
			wt := []term{w.c}
			if w.sent != nil {
				wt = append(wt, w.sent, w.flying)
			}
			wv, err := s.Values(texts(wt))
			if err != nil {
				return nil, err
			}
			line := w.name + " = " + p.print(wv[0])
			if w.sent != nil && !isTrue(wv[1]) {
				line += ", never sent"
			}
			c.Witness = append(c.Witness, line)
			if played != nil {
				bound[w.name] = played.replay.p.value(wv[0])
				if w.sent != nil {
					msg, _ := played.replay.p.labelMessage(wv[0]) // no event's if it is a goto
					bound[w.name] = labelV{msg, isTrue(wv[1]), isTrue(wv[2])}
				}
			}
		}
		switch {
		case played == nil:
		case t.inv == nil && played.replay.fault == "":
			if text := played.replay.text; text != "" {
				c.Replayed, c.Unplayed = false, text
			} else {
				c.Unbroken = "the interpreter runs the last step without failing there, so its encoding may be wrong"
			}
		case t.inv == nil && strings.HasPrefix(played.replay.fault, t.at.String()+": "):
			c.Replayed, c.Unplayed, c.Broken = true, "", true // the run fails where the trace says
		case t.inv != nil && played.replay.fault != "":
			c.Replayed, c.Unplayed, c.Unbroken = true, "", "the last one fails before the invariant can: "+played.replay.fault
		case t.inv != nil && unplayed == "":
			c.Unbroken = broken(played, t.inv, bound)
			c.Broken = c.Unbroken == ""
		}
		if looped && !c.Broken && (t.inv == nil || !c.Replayed) { // a loop's rest is as its invariants say, not as it runs
			c.Abstract, c.Replayed, c.Unplayed, c.Unbroken = true, false, "a step runs a loop as its invariants say", ""
		}
		if out = append(out, c); t.inv == nil {
			break
		}
	}
	return out, nil
}

// nullHint names the first machine variable of rs whose set, seq or map keys hold null, with the invariant ruling
// that out: a state before an induction step often breaks it only so, as quantifiers over a machine kind skip null.
func (u *unrolling) nullHint(p printer, rs *rawState) string {
	for n, m := range rs.decls {
		if m.Spec {
			continue
		}
		for fi, f := range rs.names[n] {
			vs := m.varDecl(f)
			if vs == nil { // the wait field
				continue
			}
			var holds bool
			switch v := p.value(rs.vals[n][1+fi]).(type) {
			case *SetV:
				holds = v.Has(Null)
			case *MapV:
				_, holds = v.Get(Null)
			case *SeqV:
				holds = slices.Contains(v.Elems, Null)
			}
			if holds {
				return fmt.Sprintf("%s.%s holds null; if it never does, add invariant %s;", p.print(smt.Sexp{Atom: mref(n).text}), f, nullFree(m, f, held(u.v.s.ty(vs.Type))))
			}
		}
	}
	return ""
}

// rawState is state i as the solver gives it: for each machine of the world, then each spec, its state and its
// variables (names sorted); the labels sent so far, and of them those in flight.
type rawState struct {
	decls        []*MachineDecl
	count        smt.Sexp // the next label's action count
	names        [][]string
	vals         [][]smt.Sexp // per decl: its state, then each variable
	waits        [][]string   // per machine: the events its receive takes; nil for one in none
	sent, flying []smt.Sexp   // in the order sent
	before       [][]int64    // before an induction step, where rules use before: for each of flying, the counts of those sent before
	known        [][]int64    // likewise, and for each machine those sent before all that it sends from now on
}

func (u *unrolling) rawState(s *smt.Solver, g *globals, kinds []*MachineDecl) (*rawState, error) {
	rs := &rawState{decls: slices.Concat(kinds, u.v.s.specs())}
	terms, names := g.stateTerms(rs.decls)
	rs.names = names
	terms = append(terms, g.sent, g.recv, g.count)
	var waits []int // the machines with a wait field
	for n, m := range kinds {
		if w, ok := g.fields[m][waitField]; ok {
			waits, terms = append(waits, n), append(terms, sel(w, mref(n)))
		}
	}
	vs, err := s.Values(texts(terms))
	if err != nil {
		return nil, err
	}
	rs.waits = make([][]string, len(kinds))
	for j, n := range waits {
		rs.waits[n] = u.v.s.waitsFor(kinds[n], vs[len(vs)-len(waits)+j])
	}
	k := 0
	for _, names := range rs.names {
		rs.vals = append(rs.vals, vs[k:k+1+len(names)])
		k += 1 + len(names)
	}
	rs.count = vs[k+2]
	recv := map[string]bool{}
	for _, l := range set(vs[k+1]) {
		recv[l.String()] = true
	}
	for _, l := range set(vs[k]) {
		if l.IsList && len(l.List) == 4 {
			rs.sent = append(rs.sent, l)
		}
	}
	slices.SortFunc(rs.sent, func(a, b smt.Sexp) int { return cmp.Compare(printer{}.count(a), printer{}.count(b)) })
	rs.flying = slices.DeleteFunc(slices.Clone(rs.sent), func(l smt.Sexp) bool { return recv[l.String()] })
	if u.induction && g.known != nil && g == u.gs[0] {
		err = u.readOrder(s, g, rs, len(kinds))
	}
	return rs, err
}

const waitingMark = ", waiting" // after the state of a machine in a receive, in a trace

// lines prints rs: each machine's line keyed by reference and each spec's by name, and the messages in flight.
func (rs *rawState) lines(p printer) (map[string]string, []string) {
	out := map[string]string{}
	for n, m := range rs.decls {
		key, label := fmt.Sprintf("m%04d", n), p.print(smt.Sexp{Atom: mref(n).text})
		if m.Spec {
			key, label = "s"+m.Name, m.Name
		}
		line := label + " " + p.print(rs.vals[n][0])
		if !m.Spec && rs.waits[n] != nil {
			line += waitingMark
		}
		for fi, f := range rs.names[n] {
			line += fmt.Sprintf(", %s = %s", f, p.print(rs.vals[n][1+fi]))
		}
		out[key] = line
	}
	var flying []string
	for _, l := range rs.flying {
		if msg := p.message(l); msg != "" {
			flying = append(flying, msg+rs.sentBefore(p, l))
		}
	}
	return out, flying
}

// printer reads model values back as P values, printed as the checker prints them.
type printer struct {
	ctors    map[string]ctor
	finite   map[string][]string
	machines map[string]MachineV // the world's machines, by reference
}

func (p printer) print(v smt.Sexp) string { return p.value(v).String() }

func (p printer) value(v smt.Sexp) Value {
	if !v.IsList {
		a := bare(v.Atom)
		if m, ok := p.machines[a]; ok {
			return m
		}
		if c, ok := p.ctors[a]; ok {
			switch {
			case c.none:
				return Null
			case c.tuple != nil:
				return &TupleV{Names: c.tuple.names}
			}
			return c.val
		}
		if n, err := strconv.ParseInt(a, 10, 64); err == nil {
			return IntV(n)
		}
		if b, err := strconv.ParseBool(a); err == nil {
			return BoolV(b)
		}
		if s, ok := smt.Unquote(v.Atom); ok {
			return StrV(s)
		}
		return StrV(a)
	}
	if f, ok := floatOf(v); ok {
		return FloatV(f)
	}
	l := v.List
	if len(l) == 2 && l[0].Atom == "-" {
		if n, ok := p.value(l[1]).(IntV); ok {
			return -n
		}
	}
	if a, ok := stores(v); ok {
		every := true // keys few enough to spell out: the world's machines, false and true, or constants
		switch k := bare(a.key.Atom); {
		case k == bare(sortM):
			p.every(&a, append(slices.Sorted(maps.Keys(p.machines)), bare(nullM.text)))
		case k == "Bool":
			p.every(&a, []string{"false", "true"})
		case p.finite[k] != nil:
			p.every(&a, p.finite[k])
		default:
			every = false
		}
		return p.array(a, every)
	}
	head := bare(l[0].Atom)
	if head == "label" && len(l) == 4 {
		return p.event(v)
	}
	c, ok := p.ctors[head]
	switch {
	case !ok:
		return StrV(v.String())
	case c.seq && len(l) == 3:
		if q, ok := p.seq(l[1], l[2]); ok {
			return q
		}
		return StrV(v.String())
	case c.some:
		return p.value(l[1])
	case c.tuple != nil:
		t := &TupleV{Names: c.tuple.names}
		for _, e := range l[1:] {
			t.Elems = append(t.Elems, p.value(e))
		}
		return t
	default: // an action with its payload
		return StrV(evString(event{name: c.val.String(), payload: p.value(l[1])}))
	}
}

// seq reads a seq of length n with elements arr; not one when n is negative or past maxSeqModel.
func (p printer) seq(n, arr smt.Sexp) (*SeqV, bool) {
	k, ok := p.value(n).(IntV)
	a, isArr := stores(arr)
	if !ok || !isArr || k < 0 || k > maxSeqModel {
		return nil, false
	}
	at := map[int64]smt.Sexp{}
	for i, key := range a.keys {
		if j, ok := p.value(key).(IntV); ok {
			at[int64(j)] = a.vals[i]
		}
	}
	out := &SeqV{}
	var other Value // read once: a long seq holds it at most indexes
	for i := range int64(k) {
		e, ok := at[i]
		switch {
		case ok:
			out.Elems = append(out.Elems, p.value(e))
		case other == nil:
			other = p.value(a.other)
			out.Elems = append(out.Elems, other)
		default:
			out.Elems = append(out.Elems, Copy(other))
		}
	}
	return out, true
}

// maxSeqModel is the longest seq a model's value is read as.
const maxSeqModel = 1 << 16

// floatOf reads a double: (fp sign exponent significand) in bits, or a named constant.
func floatOf(v smt.Sexp) (float64, bool) {
	l := v.List
	if len(l) == 5 && l[0].Atom == "_" && l[3].Atom == "11" && l[4].Atom == "53" {
		f, ok := map[string]float64{"+zero": 0, "-zero": math.Copysign(0, -1), "+oo": math.Inf(1), "-oo": math.Inf(-1),
			"NaN": math.NaN()}[l[1].Atom]
		return f, ok
	}
	if len(l) != 4 || l[0].Atom != "fp" {
		return 0, false
	}
	var bits uint64
	for _, part := range l[1:] {
		a := part.Atom
		base, width := 2, len(a)-2
		if strings.HasPrefix(a, "#x") {
			base, width = 16, 4*(len(a)-2)
		} else if !strings.HasPrefix(a, "#b") {
			return 0, false
		}
		n, err := strconv.ParseUint(a[2:], base, 64)
		if err != nil {
			return 0, false
		}
		bits = bits<<width | n
	}
	return math.Float64frombits(bits), true
}

// array reads a set (an array to Bool) or a map (an array to options); when every other key holds something but
// false or none, it isn't one, and prints with "any other". With every, a's keys are every key there is.
func (p printer) array(a array, every bool) Value {
	keys, vals, other := a.keys, a.vals, a.other
	isBool := isTrue(other) || isFalse(other)
	switch {
	case isFalse(other), every && isBool:
		s := &SetV{}
		for i, k := range keys {
			if isTrue(vals[i]) {
				s.Add(p.value(k))
			}
		}
		return s
	case every, p.ctors[bare(other.Atom)].none:
		m := &MapV{}
		for i, k := range keys {
			if vals[i].IsList || !p.ctors[bare(vals[i].Atom)].none { // a null value is a value, not a key missing
				m.Put(p.value(k), p.value(vals[i]))
			}
		}
		return m
	}
	t := totalV{other: p.value(other)}
	for i, k := range keys {
		t.keys, t.vals = append(t.keys, p.value(k)), append(t.vals, p.value(vals[i]))
	}
	return t
}

// totalV is an array that holds something at every key: the solver's model of a map or set, not a P value.
type totalV struct {
	keys, vals []Value
	other      Value
}

func (totalV) value() {}

func (t totalV) String() string {
	var b strings.Builder
	b.WriteByte('{')
	for i, k := range t.keys {
		write(&b, k, true)
		b.WriteString(": ")
		write(&b, t.vals[i], true)
		b.WriteString(", ")
	}
	b.WriteString("any other: ")
	write(&b, t.other, true)
	b.WriteByte('}')
	return b.String()
}

// label prints a label: its action, target and count.
func (p printer) label(l smt.Sexp) string {
	return p.print(l.List[2]) + " to " + p.print(l.List[1]) + " (label " + p.print(l.List[3]) + ")"
}

// event is label l as a value of type event: null, an event's name (as eventVal has them), or a message.
func (p printer) event(l smt.Sexp) Value {
	act := l.List[2]
	if p.value(l.List[1]) == Null {
		pay := Null
		if act.IsList {
			act, pay = act.List[0], p.value(act.List[1])
		}
		c := p.ctors[bare(act.Atom)]
		switch n := p.value(l.List[3]); {
		case n == IntV(1) && c.val == EventV(haltEvent):
			return Null
		case n == IntV(0) && c.payload != nil && Equal(pay, c.payload):
			return c.val
		}
	}
	return StrV(p.label(l))
}

// message prints a sent label as "event payload to target", or "" for a goto, which isn't a message.
func (p printer) message(l smt.Sexp) string {
	if !l.IsList || len(l.List) != 4 {
		return ""
	}
	head := l.List[2]
	if head.IsList {
		head = head.List[0]
	}
	if p.ctors[bare(head.Atom)].goTo {
		return ""
	}
	return p.print(l.List[2]) + " to " + p.print(l.List[1])
}

// array is a model's array value: each key stored, oldest first, what it holds, what every other key holds, and the
// key sort.
type array struct {
	keys, vals []smt.Sexp
	other, key smt.Sexp
}

// stores reads a model's array, a constant array under stores.
func stores(v smt.Sexp) (array, bool) {
	var a array
	seen := map[string]bool{}
	for v.IsList && len(v.List) == 4 && v.List[0].Atom == "store" {
		if k := v.List[2]; !seen[k.String()] {
			seen[k.String()] = true
			a.keys, a.vals = append(a.keys, k), append(a.vals, v.List[3])
		}
		v = v.List[1]
	}
	if !v.IsList || len(v.List) != 2 || !v.List[0].IsList || len(v.List[0].List) == 0 || v.List[0].List[0].Atom != "as" {
		return array{}, false
	}
	if as := v.List[0].List; len(as) == 3 && as[2].IsList && len(as[2].List) == 3 { // (as const (Array K V))
		a.key = as[2].List[1]
	}
	slices.Reverse(a.keys)
	slices.Reverse(a.vals)
	a.other = v.List[1]
	return a, true
}

// every spells out an array over a finite key sort key by key: what it holds at "any other" key, it holds at each of
// keys not stored.
func (p printer) every(a *array, keys []string) {
	stored := map[string]bool{}
	for _, k := range a.keys {
		stored[bare(k.Atom)] = true
	}
	for _, r := range keys {
		if !stored[r] {
			a.keys, a.vals = append(a.keys, smt.Sexp{Atom: r}), append(a.vals, a.other)
		}
	}
}

// set is the keys an array of Bool maps to true, when every other key maps to false.
func set(v smt.Sexp) []smt.Sexp {
	a, ok := stores(v)
	if !ok || !isFalse(a.other) {
		return nil
	}
	var out []smt.Sexp
	for i, k := range a.keys {
		if isTrue(a.vals[i]) {
			out = append(out, k)
		}
	}
	return out
}
