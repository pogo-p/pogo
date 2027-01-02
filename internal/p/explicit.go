package p

import (
	"cmp"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"hash/maphash"
	"iter"
	"maps"
	"runtime"
	"runtime/metrics"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"golang.org/x/sync/errgroup"

	"github.com/pogo-p/pogo/internal/smt"
)

// The explicit search explores concrete states as TLC does: from initial states the solver picks, every step the
// interpreter can take (each message in flight, each choice a handler makes), breadth first, checking the invariants
// in each new state. It reaches traces too deep for the solver's unrolling, in worlds small enough to enumerate.

// DefaultInitial bounds the initial states one world's explicit search starts from, without VerifyOptions.Initial:
// each costs a solver query (~10 ms), and a spec whose init conditions leave a variable free has endless ones.
const DefaultInitial = 1024

// xmachine is a machine's or monitor's part of a concrete state.
type xmachine struct {
	state *StateDecl
	vals  []Value  // its variables, by slot
	hs    []uint64 // each variable's hash in add, nil if the state wasn't added
	wait  waiting  // in a receive
}

// waiting is what a machine in a receive goes on with; no frames: it isn't in one.
type waiting struct {
	frames []*frame
	move   crossing
}

func (w *waiting) in() bool { return len(w.frames) > 0 }

// takes says the receive takes event ev.
func (w *waiting) takes(ev string) bool { return w.frames[len(w.frames)-1].takes(ev) }

// xstate is a concrete state. The search holds the initial one and those being expanded; a level's are encoded.
type xstate struct {
	ms           []xmachine // machines, then monitors
	sent, flying []message
	pending      map[int]goingTo
	count        int64
	flown        []int // sent[i] is flying[flown[i]], for i < len(flown): encoded once; snapshot's only
	order        arrivals
	vals         []Value // the arrays of ms' vals and hs, each machine's a part: a scratch state reuses them
	hs           []uint64
}

// node is a state reached, kept small as TLC keeps it: the state before and the step to take again from it, so a
// trace is rebuilt only for a counterexample. No pointers, so the collector skips the nodes.
type node struct {
	parent      int32 // -1 for the initial state
	id, at      int32 // the action
	pick, picks int32 // the choices its handler made: picks[pick:pick+picks] of its nodeChunk
}

// nodeList is a search's nodes by number, in the workers' own lists: one for all would hold each twice while it's made.
type nodeList struct {
	chunks []nodeChunk
	n      int
}

type nodeChunk struct {
	first int // its first node's number
	nodes []node
	picks []int32
}

// smallChunk is how many nodes share a chunk when workers find few at a time.
const smallChunk = 1 << 12

func (l *nodeList) add(nodes []node, picks []int32) {
	if k := len(l.chunks) - 1; k >= 0 && len(l.chunks[k].nodes)+len(nodes) <= smallChunk {
		c := &l.chunks[k]
		for _, n := range nodes {
			n.pick += int32(len(c.picks)) //nolint:gosec // picks fit
			c.nodes = append(c.nodes, n)
		}
		c.picks = append(c.picks, picks...)
	} else if len(nodes) > 0 {
		l.chunks = append(l.chunks, nodeChunk{l.n, nodes, picks})
	}
	l.n += len(nodes)
}

// at is node i and the choices its handler made.
func (l *nodeList) at(i int) (node, []int32) {
	k, found := slices.BinarySearchFunc(l.chunks, i, func(c nodeChunk, i int) int { return cmp.Compare(c.first, i) })
	if !found {
		k-- // the chunk it's in starts before it
	}
	c := &l.chunks[k]
	n := c.nodes[i-c.first]
	return n, c.picks[n.pick : n.pick+n.picks]
}

// explorer is one world's explicit search.
type explorer struct {
	v         *verifier
	kinds     []*MachineDecl
	r         *run
	rp        *replaying
	pures     *pureWorlds // the world's pure functions without a body: their applications, no tables
	world     *pureWorlds // with the initial state's table of their values; nil: none
	params    uint64      // hash of the initial state's params, a part of its states' hashes
	given     uint64      // hash of the params and the table: of a state not renamed
	nodes     nodeList    // the states reached from root
	root      *xstate     // the initial state being searched from
	seen      *seenShards
	seed      maphash.Seed
	bounds    bounds
	added     int             // states this worker added: its first and every 4096th after check memory
	ws        []*explorer     // the workers expanding a level, ws[0] this one: each its own run, sharing seen
	b         board           // what the race settled: those invariants leave the search
	unchecked string          // why the world isn't covered: something the search can't evaluate or vary
	failure   *failing        // the last step's, if it failed
	live      []int           // the monitors whose hot states no run may end in
	reported  map[string]bool // the failures found, by Counterexample.key
	fp        fingerprinting
	reads     map[*MachineDecl]*deadVars // what machines in a receive still read
	codec     *stateCodec
	enc, dec  xstate    // expandPart's scratch: the new state being encoded, the one being expanded
	sym       *symmetry // the machines renaming may swap; nil: none
	probe     *probe    // SymmetryAuto's, until it decides
	reduced   float64   // symmetry on by the probe: its states per state up to renaming
	overtaken bool      // a trace took a message before one that P takes first: the search starts again, keeping the order
}

// fingerprinting is add's scratch space, reused across states.
type fingerprinting struct {
	b, msg []byte
	mb     []byte // canonical's, for a variable
	ids    []int
	hs     []uint64
	vh     [][]uint64 // each machine's variables' hashes, by slot
	rn     renaming
	order  ordering
}

// bounds stop the explicit search: most states, initial states and memory (live heap; 0: none), its workers, the
// solver's timeout per initial state, also the most time spent finding them, and the most time the world's search
// takes (0: none), ending at until.
type bounds struct {
	states, initials, workers int
	memory                    uint64
	timeout, explore          time.Duration
	until                     time.Time
}

// late is why the world's search stops past verify.explore-timeout; "" before it.
func (b bounds) late() string {
	if b.until.IsZero() || time.Now().Before(b.until) {
		return ""
	}
	return fmt.Sprintf("more than %s exploring (verify.explore-timeout)", b.explore)
}

// explore searches the world of kinds for states breaking invs, and while hunting, for steps that fail, within bnd.
// It returns the counterexamples, the states visited, why it stopped early, and whether it visited every state
// reachable from every initial state, checking each.
func (v *verifier) explore(ctx context.Context, bin string, w world, invs []*Invariant, bnd bounds, b board) (
	explored, error) {
	u, kinds := w.u, w.u.kinds
	v = u.v // the world's
	inc, err := w.start(ctx, bin, bnd.timeout, !u.plain)
	if err != nil {
		return explored{}, err
	}
	s := inc            // the solver whose model is the next initial state
	var blocks []string // the initial states searched so far, excluded
	at, sentBlocks := u.q.mark(), 0
	closeAll := func() {
		if inc != nil {
			_ = inc.Close()
		}
		if s != nil && s != inc {
			_ = s.Close()
		}
		inc, s = nil, nil
	}
	defer closeAll()
	// check asks the incremental solver for an initial state not searched yet; where it gives up, a solver outside
	// incremental mode, which often doesn't, for the rest of the world
	check := func() (smt.Result, error) {
		if inc != nil {
			to := u.q.mark()
			cmds := append(u.q.between(at, to), blocks[sentBlocks:]...)
			at, sentBlocks = to, len(blocks)
			res, err := smt.Unknown, inc.Do(cmds...)
			if err == nil {
				res, err = inc.Check()
			}
			if _, failed := solverFailed(ctx, err); failed || err == nil && res != smt.Unknown {
				return res, err
			}
			closeAll() // s is inc
		}
		if s != nil {
			_ = s.Close()
		}
		var res smt.Result
		var err error
		s, res, err = w.once(ctx, bin, bnd.timeout, !u.plain, blocks...)
		return res, err
	}
	x := &explorer{v: v, kinds: kinds, seen: &seenShards{}, ws: make([]*explorer, bnd.workers), seed: maphash.MakeSeed(), bounds: bnd, b: b,
		codec:    newStateCodec(&stateRefs{ids: map[any]uint64{}}),
		reported: map[string]bool{}, reads: map[*MachineDecl]*deadVars{}}
	ints := IntRange{0, len(kinds) - 1}
	apps, unlisted := v.pureApps(kinds, ints.Lo, ints.Hi, false) // an unsupported type: values read one by one
	x.pures = v.newPureWorlds(apps, kinds, ints, 1)              // the same applications for every initial state
	if v.symmetry != SymmetryOff && !u.named && (unlisted == nil || !v.prog.tablesName) {
		if x.sym = newSymmetry(kinds); x.sym != nil && v.symmetry == SymmetryAuto {
			if x.sym.gain() < v.threshold { // too few machines of a kind to pay
				x.sym = nil
			} else {
				x.probe = &probe{alt: &seenShards{}}
			}
		}
	}
	var r *refiner
	if len(u.quantified) > 0 {
		r = newRefiner(w)
	}
	pureConds := v.prog.conditions(callsBodyless) // what the values a model gives pure functions without a body must meet
	open := slices.Clone(invs)
	var out []Counterexample
	why, drained := "", false            // drained: the solver has no initial state left
	empty := false                       // it never had one
	var finding time.Duration            // finding initial states: past the search's timeout, a puzzle's billions stop
	crowded := func(why string) string { // why the initial states stop, with what makes so many
		if free := v.freeVars(kinds); len(free) > 0 {
			why += "; no init condition mentions " + strings.Join(free, ", ") + ": each value is another initial state"
		}
		if open := v.openPures(); len(open) > 0 {
			why += "; pure functions without a body take any value in each: " + strings.Join(open, ", ")
		}
		return why
	}
	for initial := 0; ; {
		if initial > 0 && bnd.timeout > 0 && finding > bnd.timeout {
			why = crowded(fmt.Sprintf("more initial states than the %d found in %s (verify.search-timeout)", initial, bnd.timeout))
			break
		}
		if why = bnd.late(); why != "" {
			break
		}
		began := time.Now()
		res, err := check()
		if se, failed := solverFailed(ctx, err); failed {
			if !u.plain && x.seen.len() == 0 {
				u.plain = true
				closeAll() // before the retry takes a slot
				return v.explore(ctx, bin, w, invs, bnd, b)
			}
			why = "the solver failed on an initial state: " + se.Msg
			break
		}
		if err != nil && !errors.Is(err, smt.ErrOverdue) { // overdue: unknown, the solver gone
			return x.result(w, nil, "", false), err
		}
		if res == smt.Unsat {
			drained, empty = true, initial == 0
			break
		}
		if res != smt.Sat {
			why = "the solver gave up on an initial state"
			break
		}
		state, skip, err := x.start(s, u)
		if err != nil {
			return x.result(w, nil, "", false), err
		}
		if r != nil { // a state of the relaxed world: an initial state only if it meets what was relaxed
			res, err := r.check(smt.Riding(ctx), bin, bnd.timeout, !u.plain, s, *state) // s holds this world's slot
			if err != nil {
				return x.result(w, nil, "", false), err
			}
			if res == smt.Unsat {
				finding += time.Since(began)
				continue
			}
			if res == smt.Unknown {
				why = "the solver gave up on an initial state, checking the init conditions"
				break
			}
		}
		finding += time.Since(began)
		if initial == bnd.initials {
			why = crowded(fmt.Sprintf("more than %d initial states (verify.initial)", bnd.initials))
			break
		}
		initial++
		if !skip && len(pureConds) > 0 { // a model may give a set of ints a sizeof its members don't have
			if why := firstBroken(x.r.machines[0], pureConds); why != "" { // a trace from these values could be no run's
				x.unchecked, skip = cmp.Or(x.unchecked, "the model's values of pure functions without a body: "+why), true
			}
		}
		if !skip {
			c, runs, why := x.startSpecs()
			if c != nil && !x.reported[c.key()] {
				x.reported[c.key()] = true
				if out = append(out, *c); b.traced() {
					return x.result(w, out, "", false), nil
				}
			}
			x.unchecked, skip = cmp.Or(x.unchecked, why), !runs
		}
		if !skip { // skipped: no P state, or none runs from it
			found, stop := x.bfs(ctx, &open)
			out = append(out, found...)
			if b.stopped() {
				return x.result(w, out, "", false), nil
			}
			again := func() (explored, error) {
				closeAll()
				res, err := v.explore(ctx, bin, w, open, bnd, b)
				res.found = append(out, res.found...)
				return res, err
			}
			if x.overtaken {
				u.ordered = true
				return again()
			}
			if len(x.rp.pures) > 0 && x.unchecked == "" { // other values of a pure without a body go unsearched
				x.unchecked = "a pure function without a body takes one model's values"
			}
			if stop != "" || len(open) == 0 && !b.hunting() { // stopped early, or nothing left to look for
				return x.result(w, out, cmp.Or(stop, x.unchecked), false), nil
			}
			if x.sym != nil && v.prog.tablesName && len(x.rp.pures) > 0 { // those of null may name machines and are in no table
				u.named = true
				return again()
			}
		}
		blocks = append(blocks, "(assert "+not(state.term()).String()+")")
	}
	why = cmp.Or(why, x.unchecked)
	res := x.result(w, out, why, drained && why == "" && x.seen.len() > 0)
	res.empty = empty
	return res, nil
}

// freeVars are the variables of kinds and the specs that no init condition mentions, as Machine.var.
func (v *verifier) freeVars(kinds []*MachineDecl) []string {
	named := map[string]bool{} // by Machine.var: the verifier's declarations may be copies of the typed ones
	for _, e := range v.prog.Proofs.Inits {
		inspect(e, func(e Expr) {
			if f, ok := e.(*FieldExpr); ok {
				if d := cmp.Or(f.Machine, f.Spec); d != nil {
					named[d.Name+"."+f.Name] = true
				}
			}
		})
	}
	var out []string
	for _, m := range slices.Concat(kinds, v.s.specs()) {
		for _, vs := range m.Vars {
			for _, n := range vs.Names {
				if k := m.Name + "." + n; !named[k] {
					named[k] = true
					out = append(out, k)
				}
			}
		}
	}
	return out
}

// openPures are the pure functions without a body.
func (v *verifier) openPures() []string {
	var out []string
	for _, n := range slices.Sorted(maps.Keys(v.prog.Proofs.Pures)) {
		if v.prog.Proofs.Pures[n].Body == nil {
			out = append(out, n)
		}
	}
	return out
}

// start loads the solver's initial state into a fresh run, and returns what it is; skip when the
// model holds a value no P value is (an infinite set or map).
func (x *explorer) start(s *smt.Solver, u *unrolling) (state *pins, skip bool, err error) {
	p := x.v.s.printer(x.kinds, 1)
	raw, err := u.rawState(s, u.gs[0], x.kinds)
	if err != nil {
		return nil, false, err
	}
	terms, _ := u.gs[0].stateTerms(slices.Concat(x.kinds, x.v.s.specs()))
	state = &pins{v: x.v}
	k := 0
	for _, vals := range raw.vals {
		for _, val := range vals {
			state.add(terms[k], val, u.keys)
			k++
		}
	}
	params, terms, vals, err := x.v.testParams(s, p)
	if err != nil {
		return nil, false, err
	}
	for i, t := range terms {
		state.add(t, vals[i], nil) // no bound on a param's or a pure function's keys
	}
	table, raws, err := x.modelPures(s, p)
	if err != nil {
		return nil, false, err
	}
	var lookup func(string, []Value) (Value, bool)
	var b []byte
	for _, v := range params {
		b = appendValue(b, v)
	}
	paramsID := maphash.Bytes(x.seed, b)
	if table != nil { // the pures join the state: blocking it lists every table too
		for i, a := range table.apps {
			state.add(a.t, raws[i], nil)
			b = appendValue(b, table.tables[0][i])
		}
		lookup = func(name string, args []Value) (Value, bool) { return table.value(0, name, args) }
	}
	given := maphash.Bytes(x.seed, b)
	var mu sync.Mutex // the workers share the pures the solver gives
	pures := map[string]Value{}
	for i := range x.ws {
		w := x
		if i > 0 {
			w = &explorer{v: x.v, kinds: x.kinds, seen: x.seen, seed: x.seed, bounds: x.bounds, b: x.b, codec: newStateCodec(x.codec.all),
				sym: x.sym, probe: x.probe, reads: map[*MachineDecl]*deadVars{}}
		}
		tys := map[Type]*ty{} // quantifier domains look types up on every evaluation
		tyOf := func(t Type) *ty {
			if c, ok := tys[t]; ok {
				return c
			}
			c := x.v.s.ty(t)
			tys[t] = c
			return c
		}
		w.rp = &replaying{v: x.v, s: s, p: p, ty: tyOf, pures: pures, mu: &mu, lookup: lookup, skipIdle: true}
		w.r = w.rp.newRun(x.v.prog, params)
		for _, m := range x.kinds {
			w.r.create(m, Null)
		}
		w.live = w.live[:0]
		for k, sp := range x.v.s.specs() {
			w.r.monitor(sp)
			if sp.live() {
				w.live = append(w.live, k)
			}
		}
		model := raw.model(p, x.kinds)
		if why := model.load(w.r); why != "" {
			return state, true, nil
		}
		w.rp.sent, w.rp.flying, w.rp.pending, w.rp.count = model.sent, model.flying, model.pending, model.count
		if u.ordered {
			w.rp.order = x.v.arrivals(len(w.rp.flying), len(w.r.machines))
			w.codec.ordered = w.rp.order.events
		}
		w.world, w.params, w.given = table, paramsID, given
		x.ws[i] = w
	}
	return state, false, nil
}

// startSpecs runs the specs' start entries from the initial state loaded: whether a run goes on from there, and if not, the
// counterexample of one that fails or why one can't be run; neither past an assume that doesn't hold.
func (x *explorer) startSpecs() (c *Counterexample, runs bool, why string) {
	if len(x.v.starting()) == 0 {
		return nil, true, ""
	}
	before := Step{State: x.lines(nil)}
	mon, bug, why := x.r.startSpecs()
	if bug == nil || bug.assumed {
		return nil, bug == nil && why == "", why
	}
	f := bug.failing()
	x.b.broken(f)
	return &Counterexample{What: f.what, At: f.at, Machines: len(x.kinds), Replayed: true, Broken: true, Explicit: true,
		Steps: []Step{before, startsBy(mon.decl)}}, false, ""
}

// failing is the verifier's obligation that b breaks.
func (b *bugError) failing() failing {
	return failing{b.pos, cmp.Or(b.what, "runtime error: "+strings.TrimPrefix(b.msg, b.pos.String()+": "))}
}

// testParams are the test params' values in s's model, with the terms read and their raw values; params no query
// reads keep their defaults.
func (v *verifier) testParams(s *smt.Solver, p printer) (params []Value, terms []term, vals []smt.Sexp, err error) {
	params = make([]Value, len(v.prog.Params))
	var idx []int
	for _, n := range slices.Sorted(maps.Keys(v.prog.Params)) {
		d := v.prog.Params[n]
		params[d.Index] = Default(d.Type)
		if _, used := v.s.params.idx[n]; used {
			terms, idx = append(terms, con("param", n)), append(idx, d.Index)
		}
	}
	if len(terms) == 0 {
		return params, nil, nil, nil
	}
	if vals, err = s.Values(texts(terms)); err != nil {
		return nil, nil, nil, err
	}
	for i, val := range vals {
		params[idx[i]] = p.value(val)
	}
	return params, terms, vals, nil
}

// sameAs says t has model value val. An array is compared key by key, as cvc5 can't equate arrays over different
// constant arrays: at the keys the model stores, and at every other key, with the constant array's value. keys are the
// key constants of the bounded sets and maps t may hold: one holding its base at other keys differs from it only at
// its own constants, so no quantifier is needed.
func (v *verifier) sameAs(t term, val smt.Sexp, keys []keyConst) term {
	return v.sameAt(t, val, 0, keys, false)
}

// sameAt is sameAs at depth; seq says t is a seq's array, which no key constants bound.
func (v *verifier) sameAt(t term, val smt.Sexp, depth int, keys []keyConst, seq bool) term {
	a, ok := stores(val)
	if !ok || a.key.String() == "" {
		return v.sameIn(t, val, depth, keys)
	}
	var at []term
	for i, key := range a.keys {
		at = append(at, v.sameAt(sel(t, atom(key.String())), a.vals[i], depth+1, keys, false))
	}
	if bare(a.key.String()) == bare(sortM) { // few enough to spell out: no quantifier
		for _, r := range v.domain(sortM) {
			if !slices.ContainsFunc(a.keys, func(k smt.Sexp) bool { return bare(k.String()) == bare(r.text) }) {
				at = append(at, v.sameAt(sel(t, r), a.other, depth+1, keys, false))
			}
		}
		return and(at...)
	}
	unstored := func(k term) term {
		var other []term
		for _, key := range a.keys {
			other = append(other, not(eq(k, atom(key.String()))))
		}
		return and(other...)
	}
	if bound := boundingKeys(t, a, keys); bound != nil && !seq {
		for _, k := range bound {
			at = append(at, implies(unstored(k), eq(sel(t, k), atom(a.other.String()))))
		}
		return and(at...)
	}
	k := sortedVar(fmt.Sprintf("k%d", depth), a.key.String())
	return and(append(at, quant("forall", []*tnode{k}, []string{a.key.String()},
		implies(unstored(k), v.sameAt(sel(t, k), a.other, depth+1, keys, false))))...)
}

// boundingKeys are those of keys that set or map t, with model value a, may hold: its own, or for one nested in
// another collection, all of its sort, as it is one of those they bound. None unless a has its base at other keys.
func boundingKeys(t term, a array, keys []keyConst) []term {
	var own, alike []term
	for _, k := range keys {
		if bare(a.other.String()) != k.base || strings.ReplaceAll(k.sort, "|", "") != strings.ReplaceAll(a.key.String(), "|", "") {
			continue
		}
		if alike = append(alike, k.t); k.coll == t {
			own = append(own, k.t)
		}
	}
	if own != nil {
		return own
	}
	return alike
}

// sameIn says t has model value val, comparing the arrays in a seq, option or tuple by sameAt.
func (v *verifier) sameIn(t term, val smt.Sexp, depth int, keys []keyConst) term {
	if !val.IsList || len(val.List) < 2 || val.List[0].IsList || !byParts(val) {
		return eq(t, atom(val.String()))
	}
	c := v.s.ctors[bare(val.List[0].Atom)]
	if len(c.sels) != len(val.List)-1 {
		return eq(t, atom(val.String()))
	}
	var out []term
	if c.is != "" {
		out = append(out, app("(_ is "+c.is+")", t))
	}
	for i, e := range val.List[1:] {
		out = append(out, v.sameAt(app(c.sels[i], t), e, depth+1, keys, c.seq))
	}
	return and(out...)
}

// byParts says model value v is compared part by part: it holds a constant array, (as const ...), which cvc5 can't equate whole, or
// a variable of pins, whose value it finds only where one is equated alone.
func byParts(v smt.Sexp) bool {
	if !v.IsList {
		return strings.HasPrefix(v.Atom, foreignPrefix)
	}
	if l := v.List; len(l) >= 2 && l[0].IsList && len(l[0].List) >= 2 && l[0].List[0].Atom == "as" && l[0].List[1].Atom == "const" {
		return true
	}
	return slices.ContainsFunc(v.List, byParts)
}

// stateTerms are the terms for g's machines and specs: each one's state, then its variables, whose names are per machine
// or spec.
func (g *globals) stateTerms(decls []*MachineDecl) (terms []term, names [][]string) {
	for n, m := range decls {
		st, vars, at := g.spec[m], g.svars[m], func(t term) term { return t }
		if !m.Spec {
			st, vars, at = g.st[m], g.fields[m], func(t term) term { return sel(t, mref(n)) }
		}
		vs := varNames(vars)
		names = append(names, vs)
		terms = append(terms, at(st))
		for _, f := range vs {
			terms = append(terms, at(vars[f]))
		}
	}
	return terms, names
}

// bfs explores from the run's current state, breadth first; invariants broken are taken out of open, and while
// hunting, each step that fails is a counterexample. It says why it stopped early, if it did: with nothing open
// either, it visited every state reachable. Only the current and next levels are held, encoded.
func (x *explorer) bfs(ctx context.Context, open *[]*Invariant) ([]Counterexample, string) {
	if !x.add(nil) {
		return nil, ""
	}
	x.root, x.nodes = x.snapshot(true), nodeList{}
	root := &expansion{nodes: []node{{parent: -1}}}
	x.violations(0, *open, make([]atomic.Bool, len(*open)), root)
	cur := &level{}
	defer func() { cur.close() }()
	cur.put(block{n: 1, data: x.codec.append(nil, x.root)})
	out, bases, _ := x.merge(open, []*expansion{root})
	cur.seal(bases)
	for cur.n > 0 && (len(*open) > 0 || x.b.hunting()) {
		next := &level{}
		exps := x.expand(ctx, cur, next, *open)
		cur.close()
		cur = next
		found, bases, why := x.merge(open, exps)
		cur.seal(bases)
		out = append(out, found...)
		if x.probe != nil && x.probe.state.Load() != probing {
			x.endProbe()
		}
		if why != "" || x.overtaken {
			return out, why
		}
	}
	return out, ""
}

// merge adds the workers' new states to the nodes, worker k's from bases[k], and makes counterexamples of what they
// found, taking the invariants broken, unevaluable or settled out of open; why says why the search stops.
func (x *explorer) merge(open *[]*Invariant, exps []*expansion) (out []Counterexample, bases []int, why string) {
	bases = make([]int, len(exps))
	for k, e := range exps {
		bases[k] = x.nodes.n
		x.nodes.add(e.nodes, e.picks)
	}
	skip := map[*Invariant]bool{} // unevaluable
	for k, e := range exps {      // after every worker's nodes are in: traces read them
		for _, f := range e.failed {
			c := Counterexample{What: f.what, At: f.at, Hot: f.hot, Machines: len(x.kinds), Replayed: true, Broken: true, Explicit: true}
			if !x.reported[c.key()] && x.trace(&c, f.from.i, f.a) {
				x.reported[c.key()] = true
				x.b.broken(f.failing)
				if c.Hot != "" {
					c.Hint = x.v.absent(x.kinds)
				}
				out = append(out, c)
			}
		}
		for _, u := range e.unevaluable {
			if x.unchecked == "" {
				x.unchecked = fmt.Sprintf("an invariant the interpreter can't evaluate: %s, %s", u.inv.Name, u.why)
			}
			skip[u.inv] = true
		}
		for _, br := range e.broken {
			c := Counterexample{What: br.inv.title(), At: br.inv.Pos, Machines: len(x.kinds), Replayed: true, Broken: true,
				Explicit: true, Witness: br.witness, Hint: br.inv.Measure.broken()}
			if x.trace(&c, bases[k]+br.k, nil) {
				x.b.broken(br.inv)
				out = append(out, c)
			}
		}
		why = cmp.Or(why, e.why)
	}
	if len(out) > 0 {
		x.b.traced()
	}
	*open = slices.DeleteFunc(*open, func(inv *Invariant) bool { return skip[inv] || x.b.settled(inv) })
	return out, bases, why
}

// reached is a state of the level being expanded, and its node.
type reached struct {
	i  int
	st *xstate
}

// expansion is what a worker found expanding its part of a level.
type expansion struct {
	nodes       []node // the new states, parents in the level, picks in the expansion's
	picks       []int32
	broken      []brokenAt
	unevaluable []unevaluable
	failed      []failedStep
	why         string // why the search stops
}

// brokenAt is an invariant broken in the expansion's new state k, and where its forall fails.
type brokenAt struct {
	k       int
	inv     *Invariant
	witness []string
}

// unevaluable is an invariant the interpreter can't evaluate, and why.
type unevaluable struct {
	inv *Invariant
	why string
}

// failedStep is a step a from state from that failed; nil: no step is left there, with the spec in state hot.
type failedStep struct {
	from reached
	a    *action
	failing
	hot string
}

// expand runs the workers over cur, each from the states it takes, the new ones put in next: what each found. Each of
// open is broken or unevaluable in one expansion at most: the first worker to find it claims it, the others skip it.
func (x *explorer) expand(ctx context.Context, cur, next *level, open []*Invariant) []*expansion {
	claimed := make([]atomic.Bool, len(open))
	var stop atomic.Bool
	ws := x.ws[:min(len(x.ws), cur.n)]
	exps := make([]*expansion, len(ws))
	var wg sync.WaitGroup
	panics := make([]any, len(ws))
	for i, w := range ws {
		wg.Go(func() {
			defer func() {
				if panics[i] = recover(); panics[i] != nil {
					stop.Store(true)
				}
			}()
			exps[i] = w.expandPart(ctx, i, cur, next, open, claimed, &stop)
		})
	}
	wg.Wait()
	for _, p := range panics {
		if p != nil {
			panic(p) // on the search's goroutine, whose caller catches it
		}
	}
	return exps
}

// expandPart, worker's, takes states of cur one at a time, in order, until none is left or the search stops, expanding
// each: every step from it, each alternative of the choices its handler reads; the new states go to next. One at a
// time keeps the order near one worker's, so a state limit cuts the level about where one worker would.
func (x *explorer) expandPart(ctx context.Context, worker int, cur, next *level, open []*Invariant,
	claimed []atomic.Bool, stop *atomic.Bool) *expansion {
	e := &expansion{}
	b := block{worker: worker}
	defer func() { next.put(b) }()
	failed := map[failing]bool{}
	halt := func(why string) *expansion {
		e.why = why
		stop.Store(true)
		return e
	}
	for !stop.Load() {
		i, enc, ok, err := cur.take()
		if err != nil {
			return halt(err.Error())
		}
		if !ok {
			return e
		}
		from := reached{i, x.codec.state(&x.dec, enc, len(x.r.machines)+len(x.r.monitors))}
		fail := func(a *action, f failing, hot string) {
			if !failed[f] {
				failed[f] = true
				st := x.codec.state(&xstate{}, enc, len(from.st.ms)) // from is scratch
				e.failed = append(e.failed, failedStep{reached{from.i, st}, a, f, hot})
				if x.b.quick() {
					stop.Store(true)
				}
			}
		}
		acts := x.actions(from.st)
		if len(x.live) > 0 && ended(from.st, acts) {
			for _, k := range x.live {
				if d, s := x.r.monitors[k].decl, from.st.ms[len(x.r.machines)+k].state; s.Hot {
					fail(nil, endsHot(d), s.Name)
				}
			}
			continue
		}
		for _, a := range acts {
			var path []int // the choices taken, as indexes; bounds their counts
			var bounds []int
			var read []bool // whether some run with this path's prefix read the choice
			// a loop that $ ends gives one step endlessly many runs
			for ran := 0; !stop.Load(); ran++ {
				if ctx.Err() != nil {
					return halt("interrupted")
				}
				if ran%64 == 0 { // reading the clock takes time too
					if why := x.bounds.late(); why != "" {
						return halt(why)
					}
				}
				n := 0
				moved, why := x.step(from.st, a, func(c int) int {
					if n == len(path) {
						path, bounds, read = append(path, 0), append(bounds, c), append(read, false)
					}
					n++
					return path[n-1]
				})
				for k, u := range x.rp.used {
					read[k] = read[k] || u
				}
				if why != "" {
					return halt(why)
				}
				if f := x.failure; f != nil {
					at := a
					fail(&at, *f, "")
				}
				if moved && x.add(from.st) { // before the snapshot: a state seen isn't copied
					e.nodes = append(e.nodes, node{parent: int32(from.i), id: int32(a.id), at: int32(a.at), pick: int32(len(e.picks)), picks: int32(n)}) //nolint:gosec // states, machines and picks fit
					for _, c := range path[:n] {
						e.picks = append(e.picks, int32(c)) //nolint:gosec // choice indexes fit
					}
					if b.n == 0 {
						b.first = len(e.nodes) - 1
					}
					x.snapshotInto(&x.enc, true)
					b.data = x.codec.append(b.data, &x.enc)
					if b.n++; len(b.data) >= blockSize {
						b = block{worker: worker, data: next.put(b)}
					}
					if x.seen.len() > x.bounds.states {
						return halt(fmt.Sprintf("more than %d states", x.bounds.states))
					}
					if x.added++; x.bounds.memory > 0 && x.added%4096 == 1 && pastMemory(x.bounds.memory/3*2) { // the rest is the GC's
						return halt(fmt.Sprintf("more than %d MB of states (verify.search-memory)%s", x.bounds.memory>>20, next.unwritten()))
					}
					left := x.violations(len(e.nodes)-1, open, claimed, e)
					if !left && !x.b.hunting() || len(e.broken) > 0 && x.b.quick() { // nothing left to look for
						stop.Store(true)
						return e
					}
				}
				// a choice no run read can't change one: its other alternatives give the same runs
				path, bounds, read = path[:n], bounds[:n], read[:n]
				for k := len(path) - 1; k >= 0 && (path[k]+1 == bounds[k] || !read[k]); k-- {
					path, bounds, read = path[:k], bounds[:k], read[:k]
				}
				if len(path) == 0 {
					break
				}
				path[len(path)-1]++
			}
		}
	}
	return e
}

// violations evaluates the open invariants no worker claimed in the run's state, the expansion's new state k,
// claiming each broken or unevaluable one; left says some still hold.
func (x *explorer) violations(k int, open []*Invariant, claimed []atomic.Bool, e *expansion) (left bool) {
	for j, inv := range open {
		if claimed[j].Load() || x.b.settled(inv) {
			continue
		}
		switch holds, why := x.holds(inv); {
		case why != "":
			if claimed[j].CompareAndSwap(false, true) {
				e.unevaluable = append(e.unevaluable, unevaluable{inv, why})
			}
		case !holds:
			if claimed[j].CompareAndSwap(false, true) {
				e.broken = append(e.broken, brokenAt{k, inv, x.witness(inv)})
			}
		default:
			left = true
		}
	}
	return left
}

// step takes a from state from, the handler's choices made by pick: whether there is a next state, or why the search
// can't go on. The run is left in the state after.
func (x *explorer) step(from *xstate, a action, pick func(int) int) (next bool, why string) {
	x.restore(from)
	x.failure = nil
	x.rp.pick, x.rp.used, x.rp.unread = pick, x.rp.used[:0], x.rp.unread[:0]
	defer func() { x.rp.pick = nil }()
	return x.take(a)
}

// trace gives c the steps from the initial state to node i, rebuilt by taking them again, then last, a step that fails, if any. Where a
// step takes a message before one that P takes first, no run has them: ok is false, and x overtaken.
func (x *explorer) trace(c *Counterexample, i int, last *action) (ok bool) {
	var chain []int
	for j := i; j > 0; {
		chain = append(chain, j)
		n, _ := x.nodes.at(j)
		j = int(n.parent)
	}
	slices.Reverse(chain)
	from := x.root
	if x.rp.order == nil {
		unordered := *x.root
		unordered.order = *x.v.arrivals(len(from.flying), len(x.r.machines))
		from, x.rp.order = &unordered, &arrivals{}
		defer func() { x.rp.order = nil }()
	}
	x.rp.early = false
	x.restore(from)
	steps := []Step{{State: x.lines(nil)}}
	for _, j := range chain {
		n, picks := x.nodes.at(j)
		a := action{int(n.id), int(n.at)}
		desc := x.describe(from, a)
		if next, why := x.step(from, a, func(int) int { c := picks[0]; picks = picks[1:]; return int(c) }); !next {
			desc = "internal error: the step did not replay " + why
		}
		st := x.snapshot(false)
		steps = append(steps, Step{Action: desc, Sends: x.sends(from, st), State: x.lines(from)})
		from = st
	}
	if last != nil {
		steps = append(steps, Step{Action: x.describe(from, *last)})
		if last.at != entersState {
			x.rp.arrives(x.r.machines[last.id-1], last.at)
		}
	}
	c.Steps = steps
	x.overtaken = x.overtaken || x.rp.early
	return !x.rp.early
}

// action is a step a state can take: machine id takes the message at index at in flight.
type action struct {
	id, at int
}

// What an action's at says when it takes no message.
const (
	entersState = -1
	takesNull   = -2
)

// actions are the steps from st: a pending entry, else each distinct message in flight to the machine that its receive takes, if
// it is in one, and the null event if it isn't; none if it halted. With the order kept, only what P may give the machine now.
func (x *explorer) actions(st *xstate) []action {
	var out []action
	for _, m := range x.r.machines {
		if g, ok := st.pending[m.id]; ok {
			if g.s != halted {
				out = append(out, action{id: m.id, at: entersState})
			}
			continue
		}
		xm := &st.ms[m.id-1]
		wait, ordered := &xm.wait, x.rp.order != nil
		first := func(sent [][]int64, i int) bool { return !ordered || !behind(st.flying, m.id, sent[i], xm.passes) }
		if !wait.in() && xm.state.Null != nil && first(st.order.known, m.id-1) {
			out = append(out, action{id: m.id, at: takesNull}) // what is in flight to it may not have arrived
		}
		for i, msg := range st.flying {
			if msg.to != m.id || wait.in() && !wait.takes(msg.ev.name) || !first(st.order.before, i) {
				continue
			}
			again := false // one just like it is a step already
			for j := 0; j < i && !again; j++ {
				again = sameContent(st.flying[j], msg) && (!ordered || st.sameOrder(j, i))
			}
			if !again {
				out = append(out, action{id: m.id, at: i})
			}
		}
	}
	return out
}

// ended says that a run ends in st, of steps acts: its machines only defer what is left for them.
func ended(st *xstate, acts []action) bool {
	return !slices.ContainsFunc(acts, func(a action) bool {
		if a.at < 0 {
			return true
		}
		m := &st.ms[a.id-1]
		t := m.state.On[st.flying[a.at].ev.name]
		return m.wait.in() || t == nil || t.Kind != Defer
	})
}

// endsHot is the failure of a run that ends with spec d in a hot state.
func endsHot(d *MachineDecl) failing { return failing{d.Pos, "spec " + d.Name} }

// absent says how to have a machine of each kind that isn't in kinds, in whose world a run ends early.
func (v *verifier) absent(kinds []*MachineDecl) string {
	var names, conds []string
	for _, d := range v.s.machines() {
		if !slices.Contains(kinds, d) {
			names = append(names, "no "+d.Name)
			conds = append(conds, fmt.Sprintf("init-condition exists (m: %s) :: m is %s;", d.Name, d.Name))
		}
	}
	if names == nil {
		return ""
	}
	return fmt.Sprintf("this run has %s; if there always is one, say %s", strings.Join(names, " and "), strings.Join(conds, " "))
}

func sameContent(a, b message) bool {
	return a.to == b.to && a.ev.name == b.ev.name && Equal(a.ev.payload, b.ev.payload)
}

// describe is what a does from state st, formatted only for traces.
func (x *explorer) describe(st *xstate, a action) string {
	m := x.r.machines[a.id-1]
	from, does := &st.ms[a.id-1], "takes"
	switch a.at {
	case entersState:
		to := st.pending[m.id]
		return entersLine(m.String(), to.s, to.arg)
	case takesNull:
		return nullLine(m.String(), from.state)
	}
	if from.wait.in() {
		does = "receives"
	}
	return fmt.Sprintf("%s in %s %s %s", m, from.state.Name, does, evString(st.flying[a.at].ev))
}

// entersLine is a trace's line for who entering state s, with the argument that its entry takes: at the start that may be any, whatever
// a new gives.
func entersLine(who string, s *StateDecl, arg Value) string {
	line := who + " enters " + s.Name
	if s.Entry != nil && len(s.Entry.Params) > 0 {
		line += " with " + quoted(arg)
	}
	return line
}

// nullLine is a trace's line for who taking the null event in state s.
func nullLine(who string, s *StateDecl) string {
	return who + " in " + s.Name + " takes the null event"
}

// take runs a in the restored state: whether there is a next state (not when the state doesn't handle the message, or
// the run fails), or why the search can't go on.
func (x *explorer) take(a action) (next bool, why string) {
	m := x.r.machines[a.id-1]
	defer func() {
		switch rec := recover().(type) {
		case nil:
		case *bugError: // the run ends: no next state
			if !rec.assumed {
				x.failure = new(rec.failing())
			}
		case replayStop:
			why = string(rec)
		case proofOnly:
			why = string(rec)
		default:
			panic(rec)
		}
	}()
	switch a.at {
	case entersState:
		e := x.rp.pending[m.id]
		delete(x.rp.pending, m.id)
		m.start(e.s.Entry, Copy(e.arg)) // the saved states share it
	case takesNull:
		x.rp.takeNull(m)
	default:
		ev := x.rp.flying[a.at].ev // restore kept from's order
		waits := m.park == receiving
		if t := m.state.On[ev.name]; !waits && t != nil && t.Kind == Defer { // of a receive, actions gives only what it takes
			return false, ""
		}
		x.rp.land(m, a.at)
		ev.payload = Copy(ev.payload) // the saved states share it
		if waits {
			m.receives(ev)
		} else {
			m.reacts(ev, Pos{})
		}
	}
	switch m.goOn(); m.park {
	case dead:
		x.rp.pending[m.id] = goingTo{s: halted}
	case receiving:
		x.waits(m)
	case unstarted, preempted, turning, idle:
	}
	return true, ""
}

// waits clears the locals that m, now in a receive, won't read again. A choice of the step in one that is left counts as read.
func (x *explorer) waits(m *machine) {
	reads := x.reads[m.decl]
	if reads == nil {
		reads = newDeadVars(x.v.prog, m.decl, proving)
		x.reads[m.decl] = reads
	}
	for _, fr := range m.frames {
		reads.forget(fr)
		for slot, v := range fr.locals {
			x.rp.settle(fr, slot, v != nil)
		}
	}
}

// snapshot is the run's state; hashed: add ran in it, and its variables' hashes are kept for its successors'.
func (x *explorer) snapshot(hashed bool) *xstate {
	st := &xstate{}
	x.snapshotInto(st, hashed)
	for i := range st.ms {
		w := &st.ms[i].wait
		w.frames = x.r.cloneAll(nil, w.frames)
	}
	return st
}

// snapshotInto puts the run's state in st, reusing its slices: a worker's scratch state, encoded before the next step, as
// it shares the frames of machines in a receive.
func (x *explorer) snapshotInto(st *xstate, hashed bool) {
	st.ms, st.count = st.ms[:0], x.rp.count
	clear(st.pending)
	if len(x.rp.pending) > 0 {
		if st.pending == nil {
			st.pending = make(map[int]goingTo, len(x.rp.pending))
		}
		maps.Copy(st.pending, x.rp.pending)
	}
	total := 0
	for _, m := range x.machines() {
		total += len(m.vars)
	}
	vals, hs := slices.Grow(st.vals[:0], total), st.hs[:0] // one array each, so no append moves them
	if hashed {
		hs = slices.Grow(hs, total)
	}
	for n, m := range x.machines() {
		lo := len(vals)
		for _, v := range m.vars {
			vals = append(vals, Copy(v))
		}
		xm := xmachine{state: m.state, vals: vals[lo:len(vals):len(vals)]}
		if m.park == receiving {
			xm.wait = waiting{m.frames, m.move}
		}
		if hashed {
			hs = append(hs, x.fp.vh[n]...)
			xm.hs = hs[lo:len(hs):len(hs)]
		}
		st.ms = append(st.ms, xm)
	}
	st.vals, st.hs = vals, hs
	st.flying = append(st.flying[:0], x.rp.flying...)
	if x.rp.order != nil {
		st.order.set(x.rp.order)
	}
	// a sent label already sent with the same content changes no invariant: keep one, the one in flight if any
	st.sent, st.flown = st.sent[:0], st.flown[:0]
	for i, msg := range x.rp.flying {
		if !slices.ContainsFunc(st.sent, func(o message) bool { return sameContent(o, msg) }) {
			st.sent, st.flown = append(st.sent, msg), append(st.flown, i)
		}
	}
	for _, msg := range x.rp.sent {
		if !slices.ContainsFunc(st.sent, func(o message) bool { return sameContent(o, msg) }) {
			st.sent = append(st.sent, msg)
		}
	}
}

// restore puts st back into the run, reusing the run's slices: snapshot copies them.
func (x *explorer) restore(st *xstate) {
	for n, m := range x.machines() {
		xm := &st.ms[n]
		m.state, m.park, m.stopped = xm.state, unstarted, false // it may have halted or waited in another state's step
		setValues(m.vars, xm.vals)
		m.abandon()
		if w := &xm.wait; w.in() {
			m.park, m.move = receiving, w.move
			Copy(m.move.payload)
			m.frames = x.r.cloneAll(m.frames, w.frames)
		}
	}
	x.rp.sent, x.rp.flying = append(x.rp.sent[:0], st.sent...), append(x.rp.flying[:0], st.flying...)
	if x.rp.order != nil {
		x.rp.order.set(&st.order)
	}
	if x.rp.pending == nil {
		x.rp.pending = map[int]goingTo{}
	}
	clear(x.rp.pending)
	maps.Copy(x.rp.pending, st.pending)
	x.rp.count = st.count
	x.r.ops = 0 // each step gets the interpreter's whole budget
}

// add says whether the run's state is new, remembering its fingerprint: machines and monitors, gotos pending, messages
// sent and in flight (by content: their labels' action counts differ by the order steps ran in), as snapshot keeps them.
// Each variable is hashed alone; one the step left as it was in from, the state it was taken from, keeps its hash.
func (x *explorer) add(from *xstate) bool {
	f := &x.fp
	b := f.b[:0]
	for n, m := range x.machines() {
		var prev *xmachine
		if from != nil && from.ms[n].hs != nil {
			prev = &from.ms[n]
		}
		for len(f.vh) <= n {
			f.vh = append(f.vh, nil)
		}
		vh := f.vh[n][:0]
		for i, v := range m.vars {
			if prev != nil && flag(v) != nil && v == prev.vals[i] { // the same collection: copy-on-write gives a changed one anew
				vh = append(vh, prev.hs[i])
				continue
			}
			f.msg = appendValue(f.msg[:0], v)
			vh = append(vh, maphash.Bytes(x.seed, f.msg))
		}
		f.vh[n] = vh
		b = appendString(b, m.state.Name)
		for _, h := range vh {
			b = binary.LittleEndian.AppendUint64(b, h)
		}
		b = m.appendWait(b, nil)
	}
	f.b = b
	if x.sym != nil && x.probe == nil {
		return x.seen.add(x.canonical() ^ x.params) // which reuses the variables' hashes above
	}
	probing := x.probe != nil && x.probe.state.Load() != probeOff
	altNew := probing && x.probe.alt.add(x.canonical()^x.params)
	b = x.appendOrder(x.appendMessages(x.appendPending(b, nil), nil), nil)
	f.b = b
	isNew := x.seen.add(maphash.Bytes(x.seed, b) ^ x.given) // a state under other params or another table is another state
	if probing {
		x.probe.note(isNew, altNew, x.v.threshold)
	}
	return isNew
}

// appendWait encodes what m goes on with if it is in a receive, each machine renamed by ren (nil: as it is).
func (m *machine) appendWait(b []byte, ren []int) []byte {
	if m.park == receiving {
		b = m.appendPlace(append(b, 'w'))
		m.eachHeld(false, func(v Value) { b = appendValueAs(b, v, ren) }) // waits cleared those not read
	}
	return b
}

var collecting sync.Mutex

// pastMemory says the live heap is over limit, after a GC of its own: the last one may have counted what an earlier
// search held. False while another search or worker is finding out.
func pastMemory(limit uint64) bool {
	if liveHeap() <= limit || !collecting.TryLock() {
		return false
	}
	defer collecting.Unlock()
	runtime.GC()
	return liveHeap() > limit
}

// liveHeap is the heap the last GC found live.
func liveHeap() uint64 {
	m := []metrics.Sample{{Name: "/gc/heap/live:bytes"}}
	metrics.Read(m)
	return m[0].Value.Uint64()
}

// seenShards is the states the workers have reached, by fingerprint, in shards each behind its own lock.
type seenShards struct {
	shards [64]struct {
		sync.Mutex
		fingerprints
		_ [24]byte // a shard per cache line
	}
	_ [56]byte
	n atomic.Int64
}

func (s *seenShards) len() int { return int(s.n.Load()) }

// add says whether h is new, adding it.
func (s *seenShards) add(h uint64) bool {
	sh := &s.shards[h>>58] // the top bits: fingerprints probes from the bottom ones
	sh.Lock()
	added := sh.add(h)
	sh.Unlock()
	if added {
		s.n.Add(1)
	}
	return added
}

// fingerprints is a set of state hashes by open addressing: smaller and faster than a map.
type fingerprints struct {
	slots []uint64 // 0: empty
	n     int
}

// add says whether h is new, adding it.
func (s *fingerprints) add(h uint64) bool {
	h = max(h, 1)
	if 4*(s.n+1) > 3*len(s.slots) {
		old := s.slots
		s.slots, s.n = make([]uint64, max(1<<10, 2*len(old))), 0
		for _, o := range old {
			if o != 0 {
				s.add(o)
			}
		}
	}
	mask := uint64(len(s.slots) - 1) //nolint:gosec // a power of two, at least 1024
	for i := h & mask; ; i = (i + 1) & mask {
		switch s.slots[i] {
		case h:
			return false
		case 0:
			s.slots[i] = h
			s.n++
			return true
		}
	}
}

// machines is the run's machines, then its monitors, numbered as xstate.ms.
func (x *explorer) machines() iter.Seq2[int, *machine] {
	return func(yield func(int, *machine) bool) {
		n := 0
		for _, ms := range [2][]*machine{x.r.machines, x.r.monitors} {
			for _, m := range ms {
				if !yield(n, m) {
					return
				}
				n++
			}
		}
	}
}

// holds evaluates inv in the run's state, or says why the interpreter can't.
func (x *explorer) holds(inv *Invariant) (holds bool, why string) {
	return evalProof(x.r.machines[0], inv.Body)
}

// witness is where inv's top-level forall fails in the run's state: each bound variable's value, as the solver's
// search reports it; nil when the domains can't be enumerated.
func (x *explorer) witness(inv *Invariant) (out []string) {
	bound, quants, premises, core := peel(inv.Body)
	if len(bound) == 0 {
		return nil
	}
	m := x.r.machines[0]
	defer clear(x.r.bound)
	defer func() {
		if rec := recover(); rec != nil {
			out = nil
		}
	}()
	var try func(i int) bool
	try = func(i int) bool {
		if i == len(bound) {
			for _, p := range premises {
				if !m.holds(p) {
					return false
				}
			}
			return !m.holds(core)
		}
		for _, v := range m.domain(nil, quants[i], bound[i]) {
			x.r.bind(bound[i].Name, v)
			if try(i + 1) {
				out = append([]string{bound[i].Name + " = " + v.String()}, out...)
				return true
			}
		}
		delete(x.r.bound, bound[i].Name)
		return false
	}
	try(0)
	return out
}

// lines prints the run's machines and monitors that differ from state from (every one for nil), as the solver's
// traces do.
func (x *explorer) lines(from *xstate) []string {
	var out []string
	for n, m := range x.machines() {
		waits := m.park == receiving
		if from != nil && from.ms[n].state == m.state && from.ms[n].wait.in() == waits && slices.EqualFunc(from.ms[n].vals, m.vars, Equal) {
			continue
		}
		line := m.String() + " " + m.state.Name
		if waits {
			line += waitingMark
		}
		for _, f := range slices.Sorted(slices.Values(m.decl.fields)) {
			line += fmt.Sprintf(", %s = %s", f, quoted(m.vars[slices.Index(m.decl.fields, f)]))
		}
		out = append(out, line)
	}
	return out
}

// sends are the messages st has in flight that from didn't, printed.
func (x *explorer) sends(from, st *xstate) []string {
	left := slices.Clone(from.flying)
	var out []string
	for _, msg := range st.flying {
		if i := slices.IndexFunc(left, msg.is); i >= 0 {
			left = slices.Delete(left, i, i+1)
			continue
		}
		out = append(out, evString(msg.ev)+" to "+x.r.machines[msg.to-1].String())
	}
	return out
}

// result is the search's explored: what it found, why it stopped early, and whether it covered the world.
func (x *explorer) result(w world, found []Counterexample, why string, full bool) explored {
	return explored{where: w.where, found: found, states: x.seen.len(), why: why, full: full, reduced: x.reduced}
}

// explored is one world's explicit search: why it stopped early ("" when it covered every reachable state).
type explored struct {
	where   string
	found   []Counterexample
	states  int
	why     string
	full    bool    // every state reachable from every initial state visited and checked
	empty   bool    // the world has no initial state
	reduced float64 // the probe turned symmetry on: its states per state up to renaming
}

// exploring is the explicit search racing the proof, one world after another, smallest first.
type exploring struct {
	done chan struct{}
	out  []explored
	err  error
}

// startExplore encodes the worlds of 1 to o.Machines machines, then explores each for traces breaking invs, on the
// cores the proof's solvers running beside it leave; nothing else may encode until wait returns.
func (v *verifier) startExplore(ctx context.Context, bin string, invs []*Invariant, o VerifyOptions, solvers int, b board) *exploring {
	e := &exploring{done: make(chan struct{})}
	moot := func() bool {
		return ctx.Err() != nil || !b.hunting() && !slices.ContainsFunc(invs, func(inv *Invariant) bool { return !b.settled(inv) })
	}
	go func() {
		defer close(e.done)
		all := ctx
		ctx, end := b.until(all)
		defer end()
		var worlds []world
		if e.err = func() (err error) {
			defer catch(&err)
			if moot() {
				return nil
			}
			if err := v.fitKeys(ctx, bin, o.SearchTimeout); err != nil {
				return err
			}
			for n := 1; n <= o.Machines; n++ {
				for _, kinds := range kindings(v.s.machines(), n) {
					if moot() {
						return nil
					}
					worlds = append(worlds, v.relaxedWorld(kinds))
				}
			}
			return nil
		}(); e.err != nil {
			return
		}
		out := make([]explored, len(worlds))
		var eg errgroup.Group
		cores := max(1, runtime.NumCPU()-solvers)
		eg.SetLimit(cores)
		for i, w := range worlds {
			eg.Go(func() (err error) {
				if moot() { // every invariant settled: the larger worlds have nothing to look for
					return nil
				}
				defer catch(&err)
				bnd := bounds{states: o.Explore, initials: cmp.Or(o.Initial, DefaultInitial), workers: cores,
					memory: o.SearchMemory, timeout: o.SearchTimeout, explore: o.ExploreTimeout}
				if bnd.explore > 0 {
					bnd.until = time.Now().Add(bnd.explore)
				}
				if out[i], err = v.explore(ctx, bin, w, invs, bnd, b); b.beaten(all, err) {
					out[i], err = explored{}, nil
				}
				return err
			})
		}
		e.err = eg.Wait()
		e.out = slices.DeleteFunc(out, func(r explored) bool { return r.where == "" })
	}()
	return e
}

// wait is the worlds explored, once every search ended.
func (e *exploring) wait() ([]explored, error) {
	<-e.done
	return e.out, e.err
}

// relaxedWorld is the initial states of kinds' world without its quantified init conditions, for refine to add
// instances of.
func (v *verifier) relaxedWorld(kinds []*MachineDecl) world {
	w := v.among(kinds)
	u := w.unrolling(searchQuery(len(kinds)))
	u.relaxed = true
	u.gs = []*globals{w.initialWorld(u)}
	return world{u: u, prelude: w.prelude(kinds), where: kindNames(kinds)}
}

// worldOf is the world of kinds, unrolled depth steps looking for invs broken.
func (v *verifier) worldOf(kinds []*MachineDecl, depth int, invs []*Invariant) world {
	u := v.unroll(kinds, depth, invs)
	return world{u: u, prelude: u.v.prelude(kinds), where: kindNames(kinds)}
}

func kindNames(kinds []*MachineDecl) string {
	var names []string
	for _, m := range kinds {
		names = append(names, m.Name)
	}
	return strings.Join(names, ", ")
}
