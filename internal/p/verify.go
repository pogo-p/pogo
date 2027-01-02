package p

import (
	"cmp"
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"maps"
	"math"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/pogo-p/pogo/internal/smt"
	safe "github.com/pogo-p/pogo/internal/term" // term is an SMT term here

	"golang.org/x/sync/errgroup"
	"golang.org/x/sync/semaphore"
)

// Verification proves invariants for every reachable state, by induction: each holds in the initial states, and
// every step (one handler run on any state where the invariants and the command's premises hold) keeps it. A step
// is a machine taking one in-flight label: an event in a state that handles it, or the goto that enters a state.

// VerifyOptions control pogo verify.
type VerifyOptions struct {
	Dump    string // a directory to write each query to, as an SMT-LIB file
	Cores   bool   // solve each proved obligation again for its unsat core: unused premises, steps that never run
	Workers int    // solver processes run in parallel
	// SolverMemory bounds the solvers' memory, in bytes: none starts while those running, each counted at the most one
	// has taken, would pass it (0: no bound)
	SolverMemory uint64
	Timeout      time.Duration // per obligation; past it the answer is unknown
	// Deterministic counts the proof's limits (Timeout, KeepTimeout and each attempt's share) in cvc5's resource
	// units, unitsPerSecond to a second, so verdicts don't depend on the machine or its load.
	Deterministic bool
	// KeepTimeout is per check that a loop without invariants of its own keeps the step's (0: Timeout); past it the
	// invariant isn't kept, and an obligation left unproved says so (Obligation.Unkept)
	KeepTimeout time.Duration
	// SplitCases is the most cases an obligation quantifying over an array its step stores into is split in, one per
	// way each variable indexing it may equal a stored key; one that leaves a variable out and stays unknown says so
	// in its Hint. Below 2: no split.
	SplitCases int
	Proofs     []string // proof blocks to check; none: all
	// The counterexample search, run on what isn't proved: steps unrolled from the initial states, the largest world
	// (machines; 0 skips the search), and the most labels sent before a step that breaks the induction.
	Depth, Machines, Messages int
	SearchTimeout             time.Duration // per check of the search
	Explore                   int           // explicit search: most concrete states per world (0 skips it)
	ExploreTimeout            time.Duration // explicit search: most time per world (0: none)
	Initial                   int           // explicit search: most initial states per world (0: DefaultInitial)
	SearchMemory              uint64        // explicit search: most bytes the process may hold, with Go's memory limit set to it too (0: any)
	Symmetry                  SymmetryMode  // for tests: when the explicit search keeps one state per renaming of machines of a kind
	SymmetryThreshold         float64       // for tests, SymmetryAuto: a probe's states per state up to renaming that turn it on (0: default)
	// Unroll is how many iterations of a loop, and nested recursive calls, the proof encodes exactly; what runs
	// longer becomes arbitrary but for how the loop ended. 0: none.
	Unroll int
	// UnrollBudget is the most MB of queries a step's obligations send (each its script): past it the step's loops
	// unroll fewer times, halving Unroll, and a warning says so. 0: no bound.
	UnrollBudget int
	// Strategy is how the proof and the counterexample search share the run (StrategyRace by default).
	Strategy Strategy
	// Probe: prove the step of each unproved obligation again with one candidate fact assumed at a time, and name
	// in its Hint the facts that prove it
	Probe bool
	// FailFast: stop at the first counterexample from the initial states that the interpreter confirms
	FailFast bool
}

// Strategy is how `pogo verify` decides each invariant; a flag value.
type Strategy int

const (
	StrategyRace       Strategy = iota // the proof and the explicit search together, the first decisive answer wins
	StrategyProof                      // the proof alone: no counterexample search
	StrategyProofFirst                 // the proof, then the search on what it didn't prove, with every core
	StrategySearch                     // the search alone, as TLC checks a model: nothing is proved
)

var strategies = []string{"race", "proof", "proof-first", "search"}

func (s Strategy) String() string { return strategies[s] }
func (s Strategy) Type() string   { return "race|proof|proof-first|search" }

func (s *Strategy) Set(v string) error {
	i := slices.Index(strategies, v)
	if i < 0 {
		return fmt.Errorf("want race, proof, proof-first or search, not %q", v)
	}
	*s = Strategy(i)
	return nil
}

func (s Strategy) MarshalText() ([]byte, error)  { return []byte(s.String()), nil }
func (s *Strategy) UnmarshalText(b []byte) error { return s.Set(string(b)) }

// Proves says whether the solver checks the obligations; Searches whether a counterexample search runs.
func (s Strategy) Proves() bool   { return s != StrategySearch }
func (s Strategy) Searches() bool { return s != StrategyProof }

// Verdict is one obligation's answer.
type Verdict string

const (
	Proved        Verdict = "proved"
	Failed        Verdict = "failed"
	Unknown       Verdict = "unknown"
	Contradictory Verdict = "contradictory" // the assumptions are refuted: everything checked under them is vacuous
	Refuted       Verdict = "refuted"       // not checked, or stopped: a trace breaks the invariant
	Unchecked     Verdict = "unchecked"     // not checked: StrategySearch proves nothing
	Stopped       Verdict = "stopped"       // not checked to the end: a counterexample came first (FailFast)
	skipped       Verdict = "skipped"       // a failure's check not run: another command proved the failure
)

// Obligation is one checked fact: an invariant in the initial states or after a step, an assertion, a loop
// invariant, a requires, or one of P's default obligations.
type Obligation struct {
	Proof   string // the prove command it belongs to
	What    string
	At      Pos    // where it is checked
	Step    string // the step: "initial states", "M.S entry", "M.S on e", "M taking a message without a handler", or "M.S" for an unhandled event
	Verdict Verdict
	Hint    string `json:",omitempty"` // unproved: the fact that proves it, where known (with Probe, the facts probed)
	// unknown as the solver rejected its query: the solver's error
	Rejected string `json:",omitempty"`
	// unproved after a loop that wasn't shown to keep these of the step's invariants, so it was proved without them
	Unkept []Unkept `json:",omitempty"`
	broken bool     // a run breaks it
}

// Unkept is an invariant a loop without invariants of its own wasn't shown to keep.
type Unkept struct {
	Loop      Pos
	Invariant string
	Verdict   Verdict       // of its keep check: failed (an iteration breaks it) or unknown
	Capped    time.Duration // unknown within this verify.keep-timeout: a longer one may prove it; 0 if not
}

// unkeptBefore are the invariants dropped at the loops j's obligation oi comes after.
func (j job) unkeptBefore(oi int) []Unkept {
	var out []Unkept
	for _, u := range j.dropped {
		if slices.ContainsFunc(j.q.loops, func(l loopAt) bool { return l.at == u.Loop && l.obs <= oi }) {
			out = append(out, u)
		}
	}
	return out
}

// ProofResult is one prove command's outcome.
type ProofResult struct {
	Name        string
	Proved      []string // its goals every obligation of proved
	Obligations []Obligation
}

// Unchecked says no obligation was checked (StrategySearch).
func (r *ProofResult) Unchecked() bool {
	return len(r.Obligations) > 0 && !slices.ContainsFunc(r.Obligations, func(o Obligation) bool { return o.Verdict != Unchecked })
}

// Failures are the obligations that weren't proved.
func (r *ProofResult) Failures() []Obligation {
	return slices.DeleteFunc(slices.Clone(r.Obligations), func(o Obligation) bool { return o.Verdict == Proved })
}

// VerifyResult is every command's outcome, and the premises no command proved.
type VerifyResult struct {
	Solver   string
	Results  []ProofResult
	Unproven []string // premises used but never proved as a goal
	// With Cores: premises a fully proved command never used, and steps proved without their goals (where the
	// hypotheses hold they never run)
	Unused, Vacuous []string `json:",omitempty"`
	// Counterexamples are traces breaking what wasn't proved; Search what the search covered (zero: it didn't run).
	Counterexamples []Counterexample
	Search          Search
	// Exhausted: not proved, but what wasn't holds in every state the explicit search could reach (Search says
	// which), as TLC checks a model: no trace breaks it, no premise goes unproved, no proof is contradictory
	Exhausted bool
	Stopped   bool   `json:",omitempty"` // at the first counterexample (FailFast): there may be others
	Held      string `json:",omitempty"` // why solvers waited for SolverMemory, if they did
	// Warnings are what may make the verdicts say less than they seem to: init conditions with no finite world or
	// false at P's default values, a consistency check the solver rejected, a test where new makes another machine
	Warnings []string `json:",omitempty"`
}

// rebound warns of the tests where `new K()` makes another machine than K, which verify knows nothing of.
func (prog *Program) rebound() []string {
	var out []string
	for _, t := range prog.Tests {
		for _, k := range slices.Sorted(maps.Keys(t.Bindings)) {
			if m := t.Bindings[k]; prog.MachineByID[k] != nil && m.Name != k {
				out = append(out, fmt.Sprintf("%s: this says nothing of test %s, where %s -> %s: there new %[4]s() makes a %[3]s, "+
					"here a %[4]s", t.Pos, t.Name, m.Name, k))
			}
		}
	}
	return out
}

// Failures are every command's obligations that weren't proved.
func (r *VerifyResult) Failures() []Obligation {
	var out []Obligation
	for _, p := range r.Results {
		out = append(out, p.Failures()...)
	}
	return out
}

// Checked counts the obligations.
func (r *VerifyResult) Checked() int {
	n := 0
	for _, p := range r.Results {
		n += len(p.Obligations)
	}
	return n
}

// OK reports whether everything was proved, premises included, and no run found ends in a spec's hot state.
func (r *VerifyResult) OK() bool {
	return len(r.Failures()) == 0 && len(r.Unproven) == 0 && len(r.Counterexamples) == 0
}

type vcmd struct {
	name            string
	goals, premises []*Invariant
	dflt            bool
	implied         bool // no proof block: its premises are every invariant, not the user's pick
}

type verifier struct {
	prog      *Program
	s         *sorts
	finite    int            // machines in the world the search unrolls; 0: any number
	kinds     []*MachineDecl // theirs, nil when unknown
	keys      int            // most keys of each set and map over an unbounded sort in a searched starting state
	unrolls   int            // VerifyOptions.Unroll
	budget    int            // VerifyOptions.UnrollBudget, in bytes
	short     map[Pos]bool   // a step's loops taken to run at most once, for keepLoops to prove
	capped    *atomic.Bool   // a search world dropped runs whose seq outgrew shiftBound
	symmetry  SymmetryMode   // the explicit search's: Off when the program tells machines apart
	threshold float64        // SymmetryAuto's
	sized     map[sizedColl]bool
	limit     *intLimit // a check's world's, else nil
	members   bool      // a check's world's: a pure's set of machines is a Bool function per possible member
	closed    *closedCache
}

// world is v in a finite world of n machines of unknown kinds.
func (v *verifier) world(n int) *verifier {
	w := *v
	w.finite, w.kinds = n, nil
	return &w
}

// among is v in the finite world of machines of these kinds.
func (v *verifier) among(kinds []*MachineDecl) *verifier {
	w := v.world(len(kinds))
	w.kinds = kinds
	return w
}

type job struct {
	cmd        int
	step       string
	q          *query
	h          *handler  // for a step
	dropped    []Unkept  // the step's invariants its loops weren't shown to keep
	v          *verifier // encoded q: its unrolls lowered past the budget
	unrollNote string    // why the step's loops unroll fewer times than Unroll; "" if they don't
}

// DefaultUnrollBudget is VerifyOptions.UnrollBudget's default: past it a step's obligations take minutes to send and
// solve, as each carries the whole unrolled script.
const DefaultUnrollBudget = 256

// the steps of no handler
const (
	initialStep = "initial states"
	everyStep   = "every step"
)

const setLogic = "(set-logic ALL)"

// consistencyLimit bounds the checks that the init conditions, and each command's premises and goals, don't
// contradict each other: on quantified states they end in a refutation (in tens of milliseconds) or unknown, and
// unknown passes.
const consistencyLimit = leastLimit

// leastLimit is the least time a solver gets.
const leastLimit = time.Second

func (prog *Program) newVerifier(o VerifyOptions) *verifier {
	v := &verifier{prog: prog, s: newSorts(prog), keys: finiteKeys, unrolls: o.Unroll, budget: o.UnrollBudget << 20,
		capped: new(atomic.Bool), sized: sizedColls(prog), closed: &closedCache{m: map[*StateDecl]*closedProof{}}}
	if _, ms := measures(prog.Proofs.Invariants); ms != nil {
		v.sent()
	}
	return v
}

// sent has v.s list the events that the program sends, before what encodes side by side reads that.
func (v *verifier) sent() {
	if v.s.sent == nil {
		v.s.sent = slices.DeleteFunc(v.s.events(), func(ev string) bool { return !v.sends(ev) })
	}
}

// Verify proves the program's invariants with an SMT solver.
func (prog *Program) Verify(ctx context.Context, o VerifyOptions) (_ *VerifyResult, err error) {
	defer func() { err = withCode(prog.srcs, err) }()
	defer catch(&err) // encoding stops at the first construct it can't handle
	if prog.unprovable != nil {
		return nil, prog.unprovable
	}
	if !o.Strategy.Proves() && o.Machines == 0 {
		return nil, errors.New("the search strategy needs a world to search: machines > 0")
	}
	if !o.Strategy.Searches() {
		o.Machines = 0
	}
	proving := o.Strategy.Proves()
	cmds, err := prog.commands(o.Proofs)
	if err != nil {
		return nil, err
	}
	v := prog.newVerifier(o)
	v.symmetry, v.threshold = o.Symmetry, cmp.Or(o.SymmetryThreshold, defaultSymmetryThreshold)
	if v.symmetry != SymmetryOff && v.asymmetric() {
		v.symmetry = SymmetryOff
	}
	var jobs []job
	for i, c := range cmds {
		for _, j := range v.jobs(c, nil) {
			j.cmd = i
			jobs = append(jobs, j)
		}
	}
	pures, axioms := v.globalDefs()
	axioms = append(axioms, v.s.nullKind()...)
	var startCk *startCheck
	if proving {
		startCk = v.defaultStart()
	}
	decls := v.s.prelude(pures, nil, false)
	prelude := slices.Concat(decls, assertAll(axioms))
	bin, from, err := smt.Find()
	if err != nil {
		return nil, err
	}
	budget := smt.NewBudget(o.SolverMemory)
	ctx = smt.WithBudget(ctx, budget) // proofs and searches alike
	weaker := func(q *query, hyps []term) []string { return indirect(decls, axioms, q, hyps) }
	var finite, start <-chan string
	if proving { // encoded before the explicit search starts encoding beside it
		finite, start = v.finiteWorld(ctx, bin, prelude), startCk.solve(ctx, bin, prelude)
		if err := v.keepLoops(ctx, bin, prelude, cmds, jobs, o); err != nil {
			return nil, err
		}
	}
	checks, refs := distinct(jobs, weaker, nil)
	for i := range checks {
		checks[i].proved = checks[i].keep && proving // keepLoops proved every keep obligation left
		checks[i].most = o.SplitCases
	}
	if o.Dump != "" {
		if err := dump(o.Dump, prelude, jobs, checks, refs, o.limits(o.Timeout)); err != nil {
			return nil, err
		}
	}
	// The explicit search races the proof: a trace stops the checks of the invariant or failure it breaks, and the
	// proof settles what the search still looks for.
	all := invariants(cmds, func(int) bool { return true })
	b := newBoard(all, checks)
	if o.FailFast {
		b.failFast()
	}
	var xp *exploring
	xctx, stopExplore := context.WithCancel(ctx)
	defer func() {
		stopExplore()
		if xp != nil {
			_, _ = xp.wait()
		}
	}()
	explicit := o.Machines > 0 && o.Explore > 0
	live := slices.DeleteFunc(v.s.specs(), func(sp *MachineDecl) bool { return !sp.live() })
	ends := explicit && len(live) > 0 // no proof settles how runs end: the explicit search looks, whatever is proved
	if ends {
		for _, sp := range live {
			b.hunt(endsHot(sp))
		}
	}
	if explicit && o.Strategy != StrategyProofFirst {
		solvers := 0
		if o.Strategy == StrategyRace {
			solvers = o.Workers
		}
		xp = v.startExplore(xctx, bin, all, o, solvers, b)
	}
	verdicts := make([]Verdict, len(checks))
	var held, never map[failing]bool // the failures proved, and those proved without premises, which may be false
	if !proving {
		for i := range verdicts {
			verdicts[i] = Unchecked
		}
	} else {
		if verdicts, err = prove(ctx, bin, prelude, checks, len(cmds), jobs, refs, o, b); err != nil {
			return nil, err
		}
		sound := soundCommands(len(cmds), jobs, refs, verdicts)
		held = heldFailures(sound, jobs, refs, verdicts)
		for i, c := range cmds {
			sound[i] = sound[i] && len(c.premises) == 0
		}
		never = heldFailures(sound, jobs, refs, verdicts)
		for f := range held {
			b.settle(f, errProved)
		}
	}
	res := &VerifyResult{Solver: from, Warnings: v.prog.rebound()}
	var stuck []stuckStep
	asserts := false       // an assertion or other obligation of no invariant not proved: only a trace can show it
	contradictory := false // a consistency check failed: the explicit search can't settle it
	var unchecked []string // consistency checks the solver rejected
	for i, c := range cmds {
		pr := ProofResult{Name: c.name}
		failed := map[*Invariant]bool{}
		var inits []stateless // c's uncarried, on its first unknown step
		initsDone := false
		for ji, j := range jobs {
			if j.cmd != i {
				continue
			}
			for oi, ob := range j.q.obs {
				vd := verdicts[refs[ji][oi]]
				f, isFail := ob.failure()
				if vd != Proved && isFail && held[f] {
					vd = Proved
				}
				got := Obligation{Proof: c.name, What: ob.what, At: ob.at, Step: j.step, Verdict: vd}
				switch {
				case vd == Proved || vd == Stopped:
				case ob.deep != "":
					got.Hint = ob.deep
				case ob.hint != nil && (vd != Refuted || ob.inv == nil): // a run breaks a rule whatever is added
					got.Hint = ob.hint()
				}
				_, capped := checks[refs[ji][oi]].splits()
				switch {
				case got.Hint != "" || vd != Unknown:
				case capped:
					got.Hint = "split on the keys its step stores at, leaving a variable out: a larger verify.split-cases may prove it"
				case j.h != nil: // last: a capped split is the likelier cause
					if !initsDone {
						inits, initsDone = prog.uncarried(c.premises), true
					}
					got.Hint = axiomHint(checks[refs[ji][oi]], inits)
				}
				switch {
				case vd == Proved:
				case ob.keeps == 0:
					got.Unkept = j.unkeptBefore(oi)
				default: // only if merged with another's check: the goals rest on it
					for _, g := range c.goals {
						failed[g] = true
					}
				}
				rejected := checks[refs[ji][oi]].rejected
				if se := rejected.Load(); vd == Unknown && se != nil { // a consistency check is never unknown
					got.Rejected = se.Msg
				}
				pr.Obligations = append(pr.Obligations, got)
				asserts = asserts || vd != Proved && isFail
				contradictory = contradictory || proving && vd != Proved && ob.consistent
				if ob.consistent && vd == Proved && rejected.Swap(nil) != nil { // once per check
					unchecked = append(unchecked, fmt.Sprintf("%s: not checked that %s: the solver rejected the query", ob.at, ob.what))
				}
				if vd != Proved && ob.inv != nil {
					failed[ob.inv] = true
					if proving && j.h != nil && vd != Refuted {
						stuck = append(stuck, stuckStep{c, *j.h, []*Invariant{ob.inv}, j.step})
					}
				}
			}
		}
		for _, g := range c.goals {
			if !failed[g] {
				pr.Proved = append(pr.Proved, g.Name)
			}
		}
		res.Results = append(res.Results, pr)
	}
	if proving { // else the search checks premises as it does goals
		if !b.stopped() { // else a premise may only not be proved yet
			res.Unproven = unproven(cmds, res.Results)
			for _, c := range []<-chan string{finite, start} {
				if w := <-c; w != "" {
					res.Warnings = append(res.Warnings, w)
				}
			}
		}
		res.Warnings = append(res.Warnings, unchecked...)
		lowered := map[string]bool{}
		for _, j := range jobs {
			if j.unrollNote != "" && !lowered[j.step] {
				lowered[j.step] = true
				res.Warnings = append(res.Warnings, j.step+": "+j.unrollNote)
			}
		}
		if o.Cores && !b.stopped() {
			var missing int
			res.Unused, res.Vacuous, missing = cores(ctx, bin, prelude, cmds, jobs, func(ji, oi int) Verdict {
				return verdicts[refs[ji][oi]]
			}, o)
			if missing > 0 {
				res.Warnings = append(res.Warnings, fmt.Sprintf("--cores: the solver gave no unsat core for %d proved "+
					"obligations: their commands' unused premises go unreported", missing))
			}
		}
	}
	search := searched(cmds, res.Results)
	b.prove(invariants(cmds, func(i int) bool { return !unfinished(cmds[i], res.Results[i]) }), search)
	live = slices.DeleteFunc(live, func(sp *MachineDecl) bool {
		cools := cooled(cmds, res.Results, sp)
		if cools {
			b.settle(endsHot(sp), errProved)
		}
		return cools
	})
	ends = ends && len(live) > 0
	proved := res.OK()
	if explicit && o.Strategy == StrategyProofFirst && (!proved || ends) {
		xp = v.startExplore(xctx, bin, all, o, 0, b)
	}
	var xs []explored
	if xp != nil {
		if proved && !ends { // nothing left to trace: don't wait on a solver still looking
			stopExplore()
		} else if xs, err = xp.wait(); err != nil {
			return nil, err
		}
	}
	if o.Machines > 0 && (!proved || ends) {
		if xp == nil {
			if err := v.fitKeys(ctx, bin, o.SearchTimeout); err != nil {
				return nil, err
			}
		}
		res.Counterexamples, res.Search, err = v.search(ctx, bin, search, stuck, asserts, never, o, xs, b)
		if err != nil {
			return nil, err
		}
		_, open := measures(search) // of steps too, which the search doesn't look at
		res.Exhausted = !proved && res.Search.Exhausted && len(res.Unproven) == 0 && !contradictory && len(open) == 0 && v.nullMains() == nil &&
			!slices.ContainsFunc(res.Counterexamples, func(c Counterexample) bool { return c.Induction == "" })
		res.dropHints()
	}
	res.Stopped = b.stopped()
	for _, sp := range live {
		if !slices.ContainsFunc(res.Counterexamples, func(c Counterexample) bool { return c.Hot != "" && c.At == sp.Pos }) {
			res.Warnings = append(res.Warnings, fmt.Sprintf("%s: no measure proves that spec %s leaves its hot states: %s", sp.Pos, sp.Name,
				res.Search.ends(ends && !res.Stopped)))
		}
	}
	if o.Probe && proving && !res.OK() && !res.Stopped {
		if err := prog.probe(ctx, bin, o, res); err != nil { // ctx's budget bounds the probes' solvers too
			return nil, err
		}
	}
	res.Held = budget.Held()
	return res, nil
}

// prove checks every obligation.
func prove(ctx context.Context, bin string, prelude []string, checks []check, ncmds int, jobs []job, refs [][]int,
	o VerifyOptions, b board) ([]Verdict, error) {
	verdicts, err := solve(ctx, bin, prelude, checks, max(1, o.Workers), o.limits(o.Timeout), b)
	if err != nil {
		return nil, err
	}
	held := heldFailures(soundCommands(ncmds, jobs, refs, verdicts), jobs, refs, verdicts)
	// a failure settled by a command that proved unsound: its checks skipped elsewhere run after all
	var again []int
	for i, c := range checks {
		if f, ok := c.goal.(failing); ok && verdicts[i] == skipped && !held[f] {
			again = append(again, i)
		}
	}
	if b.stopped() {
		for _, i := range again {
			verdicts[i] = Stopped
		}
	} else if len(again) > 0 {
		rerun := make([]check, len(again))
		for k, i := range again {
			rerun[k] = checks[i]
		}
		out, err := solve(ctx, bin, prelude, rerun, max(1, o.Workers), o.limits(o.Timeout), newBoard(nil, nil))
		if err != nil {
			return nil, err
		}
		for k, i := range again {
			verdicts[i] = out[k]
		}
	}
	return verdicts, nil
}

// keepLoops settles, before the proof, which of each step's invariants its loops keep, solving keep checks alone at
// KeepTimeout: a step whose loops don't keep them all is encoded again with an obligation per invariant, then without
// those not kept, until every keep obligation left is proved. A loop may break an invariant that code after it restores.
// Every loop is first taken to be short, and encoded in full once that isn't proved: iterations that never run can be
// too much for the solver, nested.
func (v *verifier) keepLoops(ctx context.Context, bin string, prelude []string, cmds []vcmd, jobs []job, o VerifyOptions) error {
	keeps := func(ob obligation) bool { return ob.keeps != 0 }
	kept := map[int][]*Invariant{} // the invariants each open job's loops keep, until shown otherwise
	for ji := range jobs {
		if j := &jobs[ji]; len(j.q.loops) > 0 {
			kept[ji] = slices.Concat(cmds[j.cmd].premises, cmds[j.cmd].goals)
			w := *j.v
			w.short = map[Pos]bool{}
			for _, l := range j.q.loops {
				w.short[l.at] = true
			}
			j.v = &w
			j.q = w.step(cmds[j.cmd], *j.h, kept[ji], false)
		}
	}
	lim := o.limits(leastLimit) // of the first round, only of short loops: most aren't, and one that is proves at once
	for ; len(kept) > 0; lim = o.limits(cmp.Or(o.KeepTimeout, o.Timeout)) {
		open := slices.Sorted(maps.Keys(kept))
		round := make([]job, len(open))
		for k, ji := range open {
			round[k] = jobs[ji]
		}
		checks, refs := distinct(round, nil, keeps)
		verdicts, err := solve(ctx, bin, prelude, checks, max(1, o.Workers), lim, newBoard(nil, nil))
		if err != nil {
			return err
		}
		for k, ji := range open {
			j, invs, split := &jobs[ji], kept[ji], false
			long := false
			for oi, ob := range j.q.obs {
				if ob.keeps == keepsShort && verdicts[refs[k][oi]] != Proved {
					delete(j.v.short, ob.at)
					long = true
				}
			}
			var drop []*Invariant
			for oi, ob := range j.q.obs {
				r := refs[k][oi]
				if long || !keeps(ob) || verdicts[r] == Proved { // what's kept is settled with the long loops in full
					continue
				}
				if ob.keeps == keepsAll && len(invs) > 1 { // which ones: an obligation each
					split = true
					continue
				}
				inv := invs[max(0, int(ob.keeps)-1)] // keepsAll of one invariant is its own
				u := Unkept{Loop: ob.at, Invariant: inv.Name, Verdict: verdicts[r]}
				if u.Verdict == Unknown && checks[r].rejected.Load() == nil {
					u.Capped = checks[r].limit(lim.timeout)
				}
				if !slices.Contains(j.dropped, u) {
					j.dropped = append(j.dropped, u)
				}
				drop = append(drop, inv)
			}
			if !long && !split && len(drop) == 0 {
				delete(kept, ji)
				continue
			}
			invs = slices.DeleteFunc(slices.Clone(invs), func(inv *Invariant) bool { return slices.Contains(drop, inv) })
			j.q = j.v.step(cmds[j.cmd], *j.h, invs, !long) // the last round's query is the one proved
			if slices.ContainsFunc(j.q.obs, keeps) {
				kept[ji] = invs
			} else {
				delete(kept, ji)
			}
		}
	}
	return nil
}

// soundCommands says which commands have all their checks but those of failures proved (their goals, their premises'
// consistency), so they assume only invariants.
func soundCommands(ncmds int, jobs []job, refs [][]int, verdicts []Verdict) []bool {
	sound := slices.Repeat([]bool{true}, ncmds)
	for ji, j := range jobs {
		for oi, ob := range j.q.obs {
			if _, ok := ob.failure(); !ok && verdicts[refs[ji][oi]] != Proved {
				sound[j.cmd] = false
			}
		}
	}
	return sound
}

// heldFailures are the failures a command in from proves: all its checks of the failure. One such command is enough.
func heldFailures(from []bool, jobs []job, refs [][]int, verdicts []Verdict) map[failing]bool {
	failed := make([]map[failing]bool, len(from))
	for i := range from {
		failed[i] = map[failing]bool{}
	}
	for ji, j := range jobs {
		for oi, ob := range j.q.obs {
			if f, ok := ob.failure(); ok {
				failed[j.cmd][f] = failed[j.cmd][f] || verdicts[refs[ji][oi]] != Proved
			}
		}
	}
	held := map[failing]bool{}
	for i := range from {
		for f, no := range failed[i] {
			if from[i] && !no {
				held[f] = true
			}
		}
	}
	return held
}

// invariants are the goals and premises of the commands keep picks, each once.
func invariants(cmds []vcmd, keep func(i int) bool) []*Invariant {
	var out []*Invariant
	for i, c := range cmds {
		if !keep(i) {
			continue
		}
		for _, inv := range slices.Concat(c.goals, c.premises) {
			if !slices.Contains(out, inv) {
				out = append(out, inv)
			}
		}
	}
	return out
}

// unfinished says command c isn't proved.
func unfinished(c vcmd, r ProofResult) bool {
	return len(r.Failures()) > 0 || len(r.Proved) < len(c.goals)
}

// searched are the invariants of every command that isn't proved: its goals, and its premises, which may be what
// failed; but those a proved command proves.
func searched(cmds []vcmd, results []ProofResult) []*Invariant {
	var proved []*Invariant
	for i, c := range cmds {
		if !unfinished(c, results[i]) {
			proved = append(proved, c.goals...)
		}
	}
	return slices.DeleteFunc(invariants(cmds, func(i int) bool { return unfinished(cmds[i], results[i]) }),
		func(inv *Invariant) bool { return slices.Contains(proved, inv) })
}

// cooled says that a measure of spec sp is proved, as is all that its proof rests on.
func cooled(cmds []vcmd, results []ProofResult, sp *MachineDecl) bool {
	var holds func(inv *Invariant) bool // ends: no goal rests on itself
	holds = func(inv *Invariant) bool {
		for i, c := range cmds {
			if slices.Contains(c.goals, inv) && !unfinished(c, results[i]) && !slices.ContainsFunc(c.premises, func(p *Invariant) bool { return !holds(p) }) {
				return true
			}
		}
		return false
	}
	_, ms := measures(invariants(cmds, func(int) bool { return true }))
	return slices.ContainsFunc(ms, func(inv *Invariant) bool { return inv.Measure.of == sp && holds(inv) })
}

// unproven lists premises no command proved.
func unproven(cmds []vcmd, results []ProofResult) []string {
	proved := map[string]bool{}
	for _, r := range results {
		for _, g := range r.Proved {
			proved[g] = true
		}
	}
	var out []string
	for _, c := range cmds {
		for _, p := range c.premises {
			if !proved[p.Name] && !slices.Contains(out, p.Name) {
				out = append(out, p.Name)
			}
		}
	}
	return out
}

// commands are the prove commands to check: the chosen proof blocks', or with none declared, P's two implicit
// ones: the default obligations assuming every invariant, and every invariant as a goal.
func (prog *Program) commands(only []string) ([]vcmd, error) {
	pr := &prog.Proofs
	if len(pr.Invariants) == 0 && len(pr.Blocks) == 0 {
		return nil, errors.New("nothing to verify: no invariants or proofs")
	}
	var out []vcmd
	// each measure is a command of its own, resting on the other goals: what it asks of messages would only slow their proofs
	add := func(c vcmd) {
		plain, ms := measures(c.goals)
		if c.goals = plain; len(plain) > 0 || len(ms) == 0 {
			out = append(out, c)
		}
		name := c.name
		for _, inv := range ms {
			if len(plain)+len(ms) > 1 {
				name = c.name + ": " + inv.title()
			}
			out = append(out, vcmd{name: name, goals: []*Invariant{inv}, premises: slices.Concat(c.premises, plain), implied: c.implied})
		}
	}
	if len(pr.Blocks) == 0 {
		plain, ms := measures(pr.Invariants)
		out = []vcmd{{name: "default", premises: plain, dflt: true, implied: true}}
		if len(plain) > 0 {
			out = append(out, vcmd{name: "all invariants", goals: plain})
		}
		for _, inv := range ms {
			out = append(out, vcmd{name: inv.title(), goals: []*Invariant{inv}, premises: plain, implied: true})
		}
		return out, nil
	}
	found := map[string]bool{}
	for i, b := range pr.Blocks {
		name := b.Name
		if name == "" {
			name = fmt.Sprintf("Proof %d", i+1)
		}
		if len(only) > 0 && !slices.Contains(only, b.Name) {
			continue
		}
		found[b.Name] = true
		for _, c := range b.Cmds {
			add(vcmd{name: name + ": " + c.describe(), goals: c.Goals, premises: c.Premises, dflt: c.Default})
		}
	}
	for _, n := range only {
		if !found[n] {
			return nil, fmt.Errorf("no proof block %s", n)
		}
	}
	return out, nil
}

func (c *ProveCmd) describe() string {
	names := func(invs []*Invariant) string {
		var out []string
		for _, i := range invs {
			out = append(out, i.Name)
		}
		return strings.Join(out, ", ")
	}
	s := "prove " + names(c.Goals)
	if c.Default {
		s = "prove default"
	}
	if len(c.Premises) > 0 {
		s += " using " + names(c.Premises)
	}
	return s
}

// globalDefs declares the pure functions without a body and encodes the axioms.
func (v *verifier) globalDefs() (pures []string, axioms []term) {
	pures, typing := v.pureDefs()
	return pures, append(typing, v.axioms()...)
}

// pureDefs declares the pure functions without a body (those with one read the state, so calls expand them) and says
// what their types do of their values.
func (v *verifier) pureDefs() (pures []string, typing []term) {
	for _, n := range slices.Sorted(maps.Keys(v.prog.Proofs.Pures)) {
		d := v.prog.Proofs.Pures[n]
		if d.Body != nil {
			continue
		}
		var sorts, params []string
		for _, p := range d.Params {
			sort := v.s.of(v.s.ty(p.Type), d.Pos)
			sorts = append(sorts, sort)
			if v.spelled(sort) {
				params = append(params, slices.Repeat([]string{"Bool"}, v.finite+1)...)
			} else {
				params = append(params, sort)
			}
		}
		if ms := v.retMembers(d); ms != nil {
			for k := range ms {
				pures = append(pures, "(declare-fun "+sym("pure", n, strconv.Itoa(k))+" ("+strings.Join(params, " ")+") Bool)")
			}
		} else {
			pures = append(pures, "(declare-fun "+sym("pure", n)+" ("+strings.Join(params, " ")+") "+v.s.of(v.s.ty(d.Ret), d.Pos)+")")
		}
		// its result is typed: at each argument a finite world has, or at any
		var vars []term
		var varSorts []string
		args := make([][]term, len(sorts))
		for i, s := range sorts {
			if args[i] = v.domainOf(v.s.ty(d.Params[i].Type), s); args[i] == nil {
				a := boundVar(fmt.Sprintf("a%d", i))
				args[i], vars, varSorts = []term{a}, append(vars, a), append(varSorts, s)
			}
		}
		for _, at := range product(args, math.MaxInt) {
			call := v.pureTerm(d, at)
			f := v.typed(v.s.ty(d.Ret), call, v.prog.codePures[d], d.Pos)
			if f == smtTrue { // its type has nothing to say, at any argument
				break
			}
			if len(vars) > 0 {
				f = quantPat(vars, varSorts, f, call)
			}
			typing = append(typing, f)
		}
	}
	return pures, typing
}

// axioms encodes the axioms.
func (v *verifier) axioms() []term {
	x := &exec{v: v, q: &query{}, logical: true}
	st := &sstate{g: &globals{}, pc: smtTrue}
	var out []term
	for _, a := range v.prog.Proofs.Axioms {
		out = append(out, x.expr(st, a))
	}
	if len(x.q.decls) > 0 {
		panic(unsupported(v.prog.Proofs.Axioms[0].pos(), "calls or choices in pure functions and axioms"))
	}
	return out
}

// uncarried are the stateless init conditions none of whose functions a premise reading no state calls: those the
// user carries along already.
func (prog *Program) uncarried(premises []*Invariant) []stateless {
	carried := map[string]bool{}
	for _, p := range premises {
		for _, f := range prog.statelessPures(p.Body) {
			carried[f] = true
		}
	}
	var out []stateless
	for _, s := range prog.statelessInits() {
		if !slices.ContainsFunc(s.pures, func(f string) bool { return carried[f] }) {
			out = append(out, s)
		}
	}
	return out
}

// axiomHint names the inits that call a pure function c's step uses: as axioms they would hold in every step.
func axiomHint(c check, inits []stateless) string {
	var at []string
	for _, s := range inits {
		if slices.ContainsFunc(s.pures, c.usesSymbol) {
			at = append(at, s.at.String())
		}
	}
	if at == nil {
		return ""
	}
	return "init conditions hold only at the start; " + strings.Join(at, ", ") +
		" read no state, so stated as axioms they would hold in every step"
}

// usesSymbol says whether c's query names s past its declarations, which name every pure function.
func (c check) usesSymbol(s string) bool {
	has := func(l string) bool { return strings.Contains(l, s) }
	return slices.ContainsFunc(c.cmds, has) || slices.ContainsFunc(c.q.defs, has) || slices.ContainsFunc(c.hyps, has) ||
		has(c.negation)
}

func (v *verifier) varSort(m *MachineDecl, f string) string {
	switch f {
	case waitField:
		return sym("W", m.Name)
	case coolField, heatField:
		return v.s.of(tyBool, m.Pos)
	}
	if vs := m.varDecl(f); vs != nil {
		return v.s.of(v.s.ty(vs.Type), vs.Pos)
	}
	panic(internalAt(m.Pos, "%s has no variable %s", m.Name, f))
}

// varTy is the type of m's variable f; nil for the wait field.
func (v *verifier) varTy(m *MachineDecl, f string) *ty {
	if vs := m.varDecl(f); vs != nil {
		return v.s.ty(vs.Type)
	}
	return nil
}

// varDecl is the declaration of m's variable f, or nil.
func (m *MachineDecl) varDecl(f string) *VarStmt {
	if i := slices.IndexFunc(m.Vars, func(vs *VarStmt) bool { return slices.Contains(vs.Names, f) }); i >= 0 {
		return m.Vars[i]
	}
	return nil
}

// fresh is an arbitrary global state.
func (v *verifier) fresh(q *query) *globals {
	g := &globals{st: map[*MachineDecl]term{}, fields: map[*MachineDecl]map[string]term{},
		spec: map[*MachineDecl]term{}, svars: map[*MachineDecl]map[string]term{}}
	for _, m := range v.prog.Machines {
		vars := map[string]term{}
		for _, vs := range m.Vars {
			for _, n := range vs.Names {
				t := v.s.ty(vs.Type)
				s := v.s.of(t, vs.Pos)
				if m.Spec {
					vars[n] = q.fresh(s, m.Name+"."+n)
					q.assume(v.typed(t, vars[n], true, vs.Pos))
				} else {
					vars[n] = q.fresh("(Array "+sortM+" "+s+")", m.Name+"."+n)
					for _, r := range v.refs() {
						q.assume(v.typed(t, sel(vars[n], r), true, vs.Pos))
					}
					if v.finite == 0 {
						r := boundVar("r")
						if f := v.typed(t, sel(vars[n], r), true, vs.Pos); f != smtTrue {
							q.assume(forall(r, sortM, f))
						}
					}
				}
			}
		}
		if v.s.receives(m) {
			vars[waitField] = q.fresh("(Array "+sortM+" "+sym("W", m.Name)+")", m.Name+"."+waitField)
		}
		if m.Spec {
			g.spec[m], g.svars[m] = q.fresh(sym("S", m.Name), m.Name), vars
		} else {
			g.st[m], g.fields[m] = q.fresh("(Array "+sortM+" "+sym("S", m.Name)+")", m.Name), vars
		}
	}
	g.sent = q.fresh(sortLabels, "sent")
	g.recv = q.fresh(sortLabels, "received")
	g.count = q.fresh(sortInt, "count")
	if v.prog.ordered {
		g.known, g.past = q.fresh(sortKnown, "known"), q.fresh(sortPast, "past")
	}
	return g
}

// inFlight says label l was sent and not received.
func inFlight(g *globals, l term) term { return and(sel(g.sent, l), not(sel(g.recv, l))) }

// enabled says label l, of kind (an event or goto tester), can be taken by its target: a machine of kind m in state s
// that, for an event, has run its state's entry (P runs the entry before the machine takes another event). gotos are
// the labels that may be gotos; nil: any.
func enabled(g *globals, m *MachineDecl, s *StateDecl, l, kind term, event bool, gotos []term) term {
	if !event {
		return ready(g, m, s, l, kind)
	}
	return and(ready(g, m, s, l, kind), not(entering(g, m, targetOf(l), gotos)))
}

// ready is enabled but for the entry: l is in flight to a machine of kind m in state s.
func ready(g *globals, m *MachineDecl, s *StateDecl, l, kind term) term {
	return and(at(g, m, s, l, kind), notWaiting(g, m, targetOf(l)))
}

// at says label l, of the given kind, is in flight to a machine of kind m in state s.
func at(g *globals, m *MachineDecl, s *StateDecl, l, kind term) term {
	r := targetOf(l)
	return and(inFlight(g, l), kindIs(r, m), eq(sel(g.st[m], r), con("s", m.Name, s.Name)), kind)
}

// rests says machine r, of kind m, is in state s and in no receive.
func rests(g *globals, m *MachineDecl, s *StateDecl, r term) term {
	return and(kindIs(r, m), eq(sel(g.st[m], r), con("s", m.Name, s.Name)), notWaiting(g, m, r))
}

// guard says h may take label l; gotos are the labels that may move its machine first. The null event takes none: l is any label to
// the machine, and what is in flight to it may not have arrived.
func (h handler) guard(g *globals, l term, gotos []term) term {
	switch {
	case h.wait != nil:
		return h.waiting(g, l)
	case h.ev == nullEvent:
		return and(rests(g, h.m, h.s, targetOf(l)), not(entering(g, h.m, targetOf(l), gotos)))
	}
	return enabled(g, h.m, h.s, l, labelKind(h.m, h.s, h.ev, l), h.ev != "", gotos)
}

// entering says machine r, of kind m, has a goto in flight: one of gotos, or with gotos nil, any label.
func entering(g *globals, m *MachineDecl, r term, gotos []term) term {
	into := func(e term) term {
		var tests []term
		for _, s := range m.States {
			tests = append(tests, isGoto(e, m, s))
		}
		return and(inFlight(g, e), eq(targetOf(e), r), or(tests...))
	}
	if gotos == nil {
		e := boundVar("e")
		return quant("exists", []term{e}, []string{sortLabel}, into(e))
	}
	var out []term
	for _, e := range gotos {
		out = append(out, into(e))
	}
	return or(out...)
}

// started says machine r has no goto into its start state in flight: where nothing re-enters it, r ran its start entry.
func (v *verifier) started(g *globals, r term) term {
	l := boundVar("l")
	return not(quant("exists", []term{l}, []string{sortLabel}, and(inFlight(g, l), eq(targetOf(l), r), v.startGoto(l))))
}

// startGoto says label l is a goto into the start state of its target's kind, one nothing re-enters.
func (v *verifier) startGoto(l term) term {
	var tests []term
	for _, m := range v.s.machines() {
		if !m.reentered {
			tests = append(tests, and(v.kindIs(targetOf(l), m), isGoto(l, m, m.Start)))
		}
	}
	return or(tests...)
}

// assumeAll assumes each invariant in state g.
func (v *verifier) assumeAll(q *query, g *globals, invs []*Invariant, as role) {
	for _, inv := range invs {
		t := v.holds(q, g, inv.Body) // first: it may assume facts of its own
		n := len(q.hyps)
		if q.assume(t); len(q.hyps) > n {
			if q.prem == nil {
				q.prem = map[int]assumed{}
			}
			q.prem[n] = assumed{inv, as}
		}
	}
}

// obligeAll obliges each invariant in state g, checked at at (or, when zero, at the invariant).
func (v *verifier) obligeAll(q *query, g *globals, invs []*Invariant, at Pos) {
	for _, inv := range invs {
		pos := at
		if pos == (Pos{}) {
			pos = inv.Pos
		}
		for _, c := range inv.claims() {
			q.oblige(v.holds(q, g, c.e), c.what, pos, inv)
			q.obs[len(q.obs)-1].hint = c.hint
		}
	}
}

// sanity is P's bookkeeping: sent labels have distinct counts below the next one, and received ones were sent. Where
// a proof uses started, also: each machine was sent one goto into its start state at most, as only its start sends it.
func (v *verifier) sanity(sent, count, recv term) term {
	a, a1, a2 := boundVar("a"), boundVar("a1"), boundVar("a2")
	pair, sorts := []term{a1, a2}, []string{sortLabel, sortLabel}
	facts := []term{
		quant("forall", pair, sorts,
			implies(and(not(eq(a1, a2)), sel(sent, a1), sel(sent, a2)), not(eq(countOf(a1), countOf(a2))))),
		forall(a, sortLabel, implies(sel(sent, a), app("<", countOf(a), count))),
		forall(a, sortLabel, implies(sel(recv, a), sel(sent, a))),
	}
	if v.prog.started {
		facts = append(facts, quant("forall", pair, sorts, implies(and(sel(sent, a1), sel(sent, a2),
			eq(targetOf(a1), targetOf(a2)), v.startGoto(a1), v.startGoto(a2)), eq(a1, a2))))
	}
	return and(facts...)
}

// obligeSane obliges P's bookkeeping of g: its order on its own, which the solver settles sooner.
func (v *verifier) obligeSane(q *query, g *globals, at Pos) {
	q.oblige(v.sanity(g.sent, g.count, g.recv), "P's label bookkeeping", at, nil)
	if t := orderly(g); t != smtTrue {
		q.oblige(t, "P's order bookkeeping", at, nil)
	}
}

// holds evaluates an invariant in a state.
func (v *verifier) holds(q *query, g *globals, e Expr) term { return v.holdsOn(q, g, smtTrue, e) }

// holdsOn is holds in a state that only the paths of pc reach.
func (v *verifier) holdsOn(q *query, g *globals, pc term, e Expr) term {
	x := &exec{v: v, q: q, logical: true}
	return x.expr(&sstate{g: g, pc: pc}, e)
}

// jobs are a command's queries: the initial states, each step, and for the default command each unhandled event.
func (v *verifier) jobs(c vcmd, keep func(step string) bool) []job {
	var out []job
	all := slices.Concat(c.premises, c.goals) // what a step's loops keep, until keepLoops shows otherwise
	add := func(step string, h *handler, enc func(*verifier) *query) {
		kept := keep == nil || keep(step)
		if !kept && (h == nil || !v.s.receives(h.m)) { // a probe encodes only the step it keeps, and those that may come to a receive
			return
		}
		if q, w, lowered := v.withinBudget(enc); kept {
			out = append(out, job{step: step, q: q, h: h, v: w, unrollNote: lowered})
		}
	}
	if len(c.goals) > 0 || c.dflt {
		add(initialStep, nil, func(*verifier) *query { return v.initial(c) })
	}
	if len(c.premises)+len(c.goals) > 0 {
		add(everyStep, nil, func(*verifier) *query { return v.hypothesis(c) })
	}
	if c.dflt {
		for _, t := range v.nullMains() {
			add("test "+t.Name, nil, func(*verifier) *query {
				q := &query{name: c.name + " test " + t.Name}
				q.oblige(smtFalse, t.Main+" can start with null, as a test starts it (its start entry takes another type)", t.Pos, nil)
				return q
			})
		}
	}
	taken := slices.DeleteFunc(slices.Clone(c.goals), func(inv *Invariant) bool { return !readsTaken(inv.Body) })
	for _, m := range v.s.machines() {
		for _, s := range m.States {
			h := &handler{m: m, s: s}
			add(m.Name+"."+s.Name+" entry", h, func(w *verifier) *query { return w.step(c, *h, all, false) })
			for _, ev := range append(v.s.events(), nullEvent) {
				t := s.on(ev)
				switch {
				case t != nil && (t.Kind == Do || t.Kind == Goto):
					h := &handler{m: m, s: s, ev: ev}
					add(m.Name+"."+s.Name+" on "+ev, h, func(w *verifier) *query { return w.step(c, *h, all, false) })
				case t == nil && c.dflt && ev != haltEvent && ev != nullEvent && !v.prog.specOnly[ev]:
					add(m.Name+"."+s.Name, nil, func(*verifier) *query { return v.unhandled(c, m, s, ev) })
				default:
				}
			}
		}
		if len(taken) > 0 {
			add(m.Name+" taking a message without a handler", nil, func(w *verifier) *query { return w.dropped(c, m, taken) })
		}
	}
	for i := 0; i < len(v.s.recvs.list); i++ { // the receives the steps above wait in, and those the resumes do
		if v.s.recvs.list[i].world != len(v.domain(sortM)) {
			continue
		}
		for _, h := range v.s.recvs.list[i].resumes() {
			add(h.wait.String()+" on "+h.ev, &h, func(w *verifier) *query { return w.step(c, h, all, false) })
		}
	}
	return out
}

// nullMains are the tests whose main's start entry takes what null isn't, such as an int: P fails as it starts one.
func (v *verifier) nullMains() (out []*TestDecl) {
	for _, t := range v.prog.Tests {
		if a := v.s.entryArg(v.prog.MachineByID[t.Main].Start); a != nil && !nullable(a) {
			out = append(out, t)
		}
	}
	return out
}

// withinBudget is enc's query, its loops unrolled at half the iterations until its obligations, each sending the
// script, send at most v.budget; w encoded it, and lowered says how far, "" if not at all.
func (v *verifier) withinBudget(enc func(*verifier) *query) (q *query, w *verifier, lowered string) {
	w = v
	q = enc(w)
	sent := func(q *query) int { return len(q.obs) * q.size }
	first := sent(q)
	for v.budget > 0 && w.unrolls > 0 && sent(q) > v.budget {
		u := *w
		u.unrolls /= 2
		w = &u
		q = enc(w)
	}
	if w != v {
		lowered = fmt.Sprintf("loops unrolled %s, not %d: at %d its %d MB of queries pass verify.unroll-budget %d (MB)",
			plural(w.unrolls, "time"), v.unrolls, v.unrolls, first>>20, v.budget>>20)
	}
	return q, w, lowered
}

// initial checks the goals (and for the default command, its premises and the bookkeeping) in every initial
// state: each machine in its start state with the goto that runs its start entry in flight, and the init
// conditions holding.
func (v *verifier) initial(c vcmd) *query {
	q := &query{name: c.name + " initial"}
	_, q.measures = measures(c.goals)
	g := v.fresh(q)
	ms := v.s.machines()
	r, l := boundVar("r"), boundVar("l")
	to := targetOf(l)
	var start term // the action starting machine to
	for i := len(ms) - 1; i >= 0; i-- {
		m := ms[i]
		act := con("go", m.Name, m.Start.Name)
		if a := v.s.entryArg(m.Start); a != nil {
			q.decls = append(q.decls, "(declare-fun "+sym("startArg", m.Name)+" ("+sortM+") "+v.s.of(a, m.Pos)+")")
			act = app(sym("go", m.Name, m.Start.Name), app(sym("startArg", m.Name), to))
		}
		if start != nil {
			act = ite(kindIs(to, m), act, start)
		}
		start = act
		if w, ok := g.fields[m][waitField]; ok {
			q.assume(eq(w, app("(as const (Array "+sortM+" "+sym("W", m.Name)+"))", noWait(m))))
		}
	}
	v.startStates(q, g)
	q.assume(eq(g.recv, noLabels))
	if len(ms) > 0 {
		q.decls = append(q.decls, "(declare-fun |startCount| ("+sortM+") Int)")
		count := func(r term) term { return app("|startCount|", r) }
		r1, r2 := boundVar("r1"), boundVar("r2")
		q.assume(forall(l, sortLabel, eq(sel(g.sent, l), eq(l, label(to, start, count(to))))))
		q.assume(quant("forall", []term{r1, r2}, []string{sortM, sortM}, implies(eq(count(r1), count(r2)), eq(r1, r2))))
		q.assume(forall(r, sortM, app("<", count(r), g.count)))
	} else {
		q.assume(eq(g.sent, noLabels))
	}
	v.unordered(q, g)
	for _, e := range v.prog.Proofs.Inits {
		q.assume(v.holds(q, g, e))
	}
	at, what := v.initsAt()
	q.consistent(what+" don't contradict each other", at)
	g, _, _ = v.startSpecs(q, g)
	if c.dflt {
		v.obligeSane(q, g, Pos{})
		v.obligeAll(q, g, c.premises, Pos{})
	}
	v.obligeAll(q, g, c.goals, Pos{})
	return q
}

// before is an arbitrary state where the bookkeeping, premises and goals hold: what each step assumes (the
// unhandled-event checks have no goals).
func (v *verifier) before(q *query, premises, goals []*Invariant) *globals {
	g := v.fresh(q)
	q.assume(and(v.sanity(g.sent, g.count, g.recv), orderly(g)))
	v.assumeAll(q, g, premises, premiseBefore)
	v.assumeAll(q, g, goals, goalBefore)
	return g
}

// hypothesis checks the assumptions every step of c shares can hold together. If they contradict each other, every
// step proves anything, whatever the handlers do.
func (v *verifier) hypothesis(c vcmd) *query {
	q := &query{name: c.name + " hypothesis"}
	invs := slices.Concat(c.premises, c.goals)
	v.before(q, c.premises, c.goals)
	q.consistent("the premises and goals don't contradict each other", invs[0].Pos)
	return q
}

// step checks one handler: machine m in state s takes an in-flight label (event ev, or with ev "" the goto into s)
// from any state where the bookkeeping, premises and goals hold; afterwards the goals must hold again. Its loops
// without invariants of their own keep kept, obliged together or, split, one by one.
func (v *verifier) step(c vcmd, h handler, kept []*Invariant, split bool) *query {
	name := h.m.Name + "." + h.s.Name
	if h.wait != nil {
		name = h.wait.String()
	}
	q := &query{name: c.name + " " + name + " " + h.ev}
	_, q.measures = measures(c.goals)
	pre := v.before(q, c.premises, c.goals)
	l := q.fresh(sortLabel, "label")
	q.assume(h.guard(pre, l, nil))
	this := q.define(sortM, "this", targetOf(l))
	q.assume(v.firstTaken(q, pre, h, l, this))
	t := v.take(q, pre, h, l, this, kept, split)
	v.after(q, c, t)
	if t.post != nil {
		for _, inv := range q.measures {
			v.cools(q, inv, pre, &h, l, t)
		}
	}
	return q
}

// after checks what a step must keep: the bookkeeping and the goals, with the premises assumed.
func (v *verifier) after(q *query, c vcmd, t took) {
	g, at := t.post, t.at
	if g == nil {
		return
	}
	v.assumeAll(q, g, c.premises, premiseAfter) // proved elsewhere for every reachable state, so assumed afterwards too
	if c.dflt {
		v.obligeSane(q, g, at)
	}
	v.obligeAll(q, g, c.goals, at)
}

// labelKind tests label l is what machine m in state s takes: event ev, or with ev "" the goto into s.
func labelKind(m *MachineDecl, s *StateDecl, ev string, l term) term {
	if ev == "" {
		return isGoto(l, m, s)
	}
	return isEvent(l, ev)
}

// handler is one way a machine steps: entry into s (ev ""), or taking ev, which may be the null event, in s.
type handler struct {
	m    *MachineDecl
	s    *StateDecl
	ev   string
	wait *recvPoint // resumes the machine waiting here
	halt bool       // a search's: ev is halt, and stops the machine
}

// took is what a handler did: the state after (nil when every path aborts), where it is, whether a loop ran as its
// invariants say, and the labels it may have sent, and of them the gotos.
type took struct {
	post         *globals
	ends         term // query.ended's
	at           Pos
	looped       bool
	sends, gotos []term
	halts        []term // on which paths the machine stops
	picks        []pick
}

// take runs handler h of machine this for label l from state pre, where invariants kept hold: its loops without
// invariants of their own keep them.
func (v *verifier) take(q *query, pre *globals, h handler, l, this term, kept []*Invariant, split bool) took {
	m, s, ev := h.m, h.s, h.ev
	st := v.load(q, pre, m, this)
	q.watch(st)
	if ev != nullEvent {
		st.g.recv = store(st.g.recv, l, smtTrue)
	}
	pn := len(q.picks)
	x := &exec{v: v, q: q, self: m, state: s, this: this, pre: pre}
	if kept != nil { // a proof's step, its loops recorded even when they keep nothing
		x.kept = &keep{kept, v.leavesTo(h), split}
	}
	if ev != "" && ev != nullEvent {
		x.learns(st, l)
	}
	at := s.Pos
	switch { // what the handler gets is typed
	case ev != "":
		if p := v.s.payload(ev); p != nil {
			q.assume(v.typed(p, payOf(v.s, ev, l), true, at))
		}
	case h.wait == nil:
		if a := v.s.entryArg(s); a != nil {
			q.assume(v.typed(a, app(sym("arg", m.Name, s.Name), actionOf(l)), true, at))
		}
	}
	var fall *sstate
	switch {
	case h.wait != nil:
		at = h.wait.pos
		fall = x.resumeAt(st, h.wait, ev, payOf(v.s, ev, l))
	case ev == "":
		fall = st
		if p := v.closedEntry(m, s); kept != nil && p != nil { // a proof's step: the search encodes it
			fall = x.closedEnds(st, p, s.Entry.Pos)
		} else if s.Entry != nil {
			var args []term
			if v.s.entryArg(s) != nil {
				args = []term{app(sym("arg", m.Name, s.Name), actionOf(l))}
			}
			fall, _ = x.call(st, s.Entry, args, s.Pos, dropped)
		}
	default:
		t := s.on(ev)
		at = t.Pos
		fall = x.trans(st, t, payOf(v.s, ev, l), ev, t.Pos)
	}
	return v.commit(q, x, fall, at, pn)
}

// load is machine this, of kind m, about to run a handler in state pre.
// payOf is the payload of label l, of event ev; nil for an event without one.
func payOf(s *sorts, ev string, l term) term {
	if s.payload(ev) == nil {
		return nil
	}
	return app(sym("pay", ev), actionOf(l))
}

func (v *verifier) load(q *query, pre *globals, m *MachineDecl, this term) *sstate {
	st := &sstate{g: pre.clone(), mstate: sel(pre.st[m], this), mfields: map[string]term{}, pc: smtTrue}
	for _, f := range slices.Sorted(maps.Keys(pre.fields[m])) {
		st.mfields[f] = q.define(v.varSort(m, f), f, sel(pre.fields[m][f], this))
	}
	if pre.known != nil {
		st.knows = q.define(sortLabels, "knew", sel(pre.known, this))
	}
	st.run = &running{m, this, maps.Clone(st.mfields), st.knows}
	return st
}

// commit ends x's handler, which fell through on fall and left on x.leaves, and stores the machine's state and variables.
func (v *verifier) commit(q *query, x *exec, fall *sstate, at Pos, pn int) took {
	var ends []*sstate
	if fall != nil {
		ends = append(ends, fall)
	}
	ends = append(ends, x.ended()...)
	v.runDeeper(q) // before the assumption that the handler ends, which says nothing about these
	post := x.merge(ends)
	t := took{at: at, looped: x.inlining().looped, sends: x.sends, gotos: x.gotos, halts: x.halts, picks: slices.Clip(q.picks[pn:])}
	if post != nil {
		t.post = x.stored(post)
	}
	if post != nil || q.seeking {
		t.ends = q.ended(post, x.inlining())
	}
	return t
}

// leavesTo is the one state handler h's gotos go to; nil for none or several.
func (v *verifier) leavesTo(h handler) *StateDecl {
	if h.wait != nil {
		return nil
	}
	gotos, fun := map[*StateDecl]bool{}, h.s.Entry
	if h.ev != "" {
		t := h.s.on(h.ev)
		if fun = t.Fun; t.Kind == Goto {
			gotos[t.Target] = true
		}
	}
	if fun != nil && fun.Body != nil {
		maps.Copy(gotos, v.modified(fun.Body).gotos)
	}
	if to := slices.Collect(maps.Keys(gotos)); len(to) == 1 {
		return to[0]
	}
	return nil
}

// stored is the state with st's machine state and variables written back.
func (x *exec) stored(st *sstate) *globals {
	m, this := x.self, x.this
	g := st.g.clone()
	if x.q.seeking { // cvc5 finds traces up to twice as fast with every variable stored, changed or not
		g.st[m] = app("store", g.st[m], this, st.mstate)
		for f, val := range st.mfields {
			g.fields[m][f] = app("store", g.fields[m][f], this, val)
		}
	} else {
		g.st[m] = st.statesAt(m)
		for f := range st.mfields {
			g.fields[m][f] = st.fieldsAt(m, f)
		}
	}
	g.known = st.knownAt()
	return g
}

// unhandled checks, for the default command, that no state where the premises hold has ev in flight to a machine
// m in s, which has no handler for it.
func (v *verifier) unhandled(c vcmd, m *MachineDecl, s *StateDecl, ev string) *query {
	q := &query{name: c.name + " unhandled " + m.Name + "." + s.Name + " " + ev}
	g := v.before(q, c.premises, nil)
	l := q.fresh(sortLabel, "label")
	q.assume(v.firstTaken(q, g, handler{m: m, s: s, ev: ev}, l, targetOf(l)))
	q.oblige(not(enabled(g, m, s, l, isEvent(l, ev), true, nil)), neverReceives(m, s, ev), s.Pos, nil)
	q.obs[len(q.obs)-1].hint = func() string { return v.s.onlyReceived(m, s, ev) }
	return q
}

// dropped checks that goals, all of c's that readsTaken, still hold once a machine of kind m takes a message that runs none of its
// code: one its state ignores, or halt, which a receive takes too. That the machine then stops isn't modelled.
func (v *verifier) dropped(c vcmd, m *MachineDecl, goals []*Invariant) *query {
	q := &query{name: c.name + " dropped " + m.Name}
	pre := v.before(q, c.premises, c.goals)
	l := q.fresh(sortLabel, "label")
	r := q.define(sortM, "this", targetOf(l))
	idle, halts := notWaiting(pre, m, r), v.sends(haltEvent)
	var ways []term
	if halts {
		ways = append(ways, and(not(idle), isEvent(l, haltEvent)))
	}
	for _, s := range m.States {
		var evs []term
		for _, ev := range v.s.events() {
			if runsNothing(s.On[ev], ev) && (ev != haltEvent || halts) {
				evs = append(evs, isEvent(l, ev))
			}
		}
		if len(evs) > 0 {
			ways = append(ways, and(idle, eq(sel(pre.st[m], r), con("s", m.Name, s.Name)), or(evs...)))
		}
	}
	q.assume(and(inFlight(pre, l), kindIs(r, m), not(entering(pre, m, r, nil)), or(ways...)))
	post := v.dropping(q, pre, m, l, r, v.s.receives(m))
	v.assumeAll(q, post, c.premises, premiseAfter)
	v.obligeAll(q, post, goals, m.Pos)
	_, ms := measures(goals)
	for _, inv := range ms {
		v.cools(q, inv, pre, nil, l, took{post: post, at: m.Pos})
	}
	return q
}

// dropping is pre once machine r, of kind m, took label l without running code. If it waited it halts, and waits no more.
func (v *verifier) dropping(q *query, pre *globals, m *MachineDecl, l, r term, waited bool) *globals {
	post := pre.clone()
	post.recv = store(pre.recv, l, smtTrue)
	if pre.known != nil {
		st := &sstate{g: post, pc: smtTrue, knows: q.define(sortLabels, "knew", sel(pre.known, r))}
		(&exec{v: v, q: q}).learns(st, l)
		post.known = store(pre.known, r, st.knows)
	}
	if waited {
		post.fields[m][waitField] = store(pre.fields[m][waitField], r, noWait(m))
	}
	return post
}

// sends says whether some code of the program may send ev. If none does, it is never in flight.
func (v *verifier) sends(ev string) bool {
	return slices.ContainsFunc(v.prog.code(), func(f *FunDecl) bool { return f != nil && f.Body != nil && v.modifiedIn(f.Body, true).events[ev] })
}

// readsTaken says whether e, or a pure function it calls, changes when a message is taken: it tells one in flight from one taken, or
// a machine that waits from one that doesn't.
func readsTaken(e Expr) bool {
	reads := false
	inspectPure(e, func(e Expr) {
		f, flying := e.(*FlyingExpr)
		_, waits := e.(*WaitingExpr)
		_, before := e.(*BeforeExpr)
		reads = reads || flying && !f.Sent || waits || before
	})
	return reads
}

// dropHints marks the obligations that a run breaks: no fact proves them, so they get no hint.
func (r *VerifyResult) dropHints() {
	for _, c := range r.Counterexamples {
		if !c.Explicit && (!c.Broken || c.Induction != "") {
			continue
		}
		for _, cmd := range r.Results {
			for i := range cmd.Obligations {
				if ob := &cmd.Obligations[i]; (ob.What == c.What || strings.HasPrefix(ob.What, c.What+": ")) && ob.At == c.At {
					ob.Hint, ob.broken = "", true
				}
			}
		}
	}
}

// onlyReceived says what to add when a receive of m in s takes ev, which s doesn't handle: only `waiting` tells when it may come.
func (s *sorts) onlyReceived(m *MachineDecl, in *StateDecl, ev string) string {
	if !slices.ContainsFunc(s.recvs.list, func(p *recvPoint) bool { return p.m == m && p.state == in && slices.Contains(p.takes, ev) }) {
		return ""
	}
	return fmt.Sprintf("a receive there takes %s: add an invariant that it comes only then, forall (e: %[1]s, m: %s) :: "+
		"inflight e && e targets m && m is %s ==> waiting m for %[1]s", ev, m.Name, in.Name)
}

// neverReceives is the obligation that m in s isn't sent ev, which it doesn't handle.
func neverReceives(m *MachineDecl, s *StateDecl, ev string) string {
	return m.Name + " never receives " + ev + " in " + s.Name
}

// check is one obligation's commands, without the check-sat and the pop that close them.
type check struct {
	q          *query   // whose declarations and definitions it starts with
	hyps       []string // the assumptions before it: the query's, shared, not copied
	negation   string   // the goal's, but for a consistency check
	ob         term     // the goal
	most       int      // cases the goal is split in at most, on the keys its step writes (query.splits)
	cmds       []string // a retry's commands, in place of the above
	consistent bool
	goal       any   // the invariant or failure it proves, if any: a trace breaking it makes the check moot
	in         []int // the proof commands it is part of
	// the solver's rejection: a consistency check passes unchecked, any other is unknown
	rejected *atomic.Pointer[smt.Error]
	// a consistency check's prelude and commands in a weaker form, for when the solver rejects it; nil if there is none
	retry  func() []string
	plain  bool // a consistency check the solver rejected in every form: without model-based instantiation
	keep   bool // only of loops' keeping
	proved bool // by keepLoops: not solved again
}

// distinct are the jobs' checks, identical ones once (a premise of one command at the initial states is another's
// goal there), and for each job's obligations the check proving it. weaker is the retry of a consistency check of
// hyps in q. With only, the other obligations get no check, and -1 for one.
func distinct(jobs []job, weaker func(q *query, hyps []term) []string, only func(obligation) bool) (checks []check, refs [][]int) {
	index := map[string]int{}
	refs = make([][]int, len(jobs))
	for ji, j := range jobs {
		for oi, ob := range j.q.obs {
			if only != nil && !only(ob) {
				refs[ji] = append(refs[ji], -1)
				continue
			}
			c := check{consistent: ob.consistent, keep: ob.keeps != 0}
			switch f, ok := ob.failure(); {
			case ob.inv != nil:
				c.goal = ob.inv
			case ok:
				c.goal = f
			}
			key := j.q.scriptKey(oi, false)
			if f, ok := c.goal.(failing); ok { // one check per failure: settling one mustn't skip another's
				key = f.at.String() + " " + f.what + "\n" + key
			}
			k, ok := index[key]
			if !ok {
				k = len(checks)
				index[key] = k
				if c.consistent {
					c.retry = func() []string { return weaker(j.q, j.q.hyps[:ob.hyps]) }
				} else {
					c.negation, c.ob = j.q.assert(not(ob.term), ob.at), ob.term
				}
				c.q, c.hyps = j.q, j.q.asserts[:ob.hyps:ob.hyps] // capped: a later append mustn't write into it
				c.rejected = new(atomic.Pointer[smt.Error])
				checks = append(checks, c)
			}
			checks[k].keep = checks[k].keep && c.keep // also another's goal: not capped
			if !slices.Contains(checks[k].in, j.cmd) {
				checks[k].in = append(checks[k].in, j.cmd)
			}
			refs[ji] = append(refs[ji], k)
		}
	}
	return checks, refs
}

// scriptAs is obligation i's check after the prelude: its query's declarations, the assumptions made before it, and
// its negation (a consistency check asserts nothing more). With named, each assumed invariant is named h.<index> and
// the negation goal, for an unsat core.
func (q *query) scriptAs(i int, named bool) []string {
	ob := q.obs[i]
	cmds := slices.Concat(q.decls, q.defs)
	name := func(t term, n string) string {
		if !named || n == "" {
			return q.assert(t, ob.at)
		}
		return "(assert (! " + q.print(t, ob.at) + " :named " + n + "))"
	}
	q.printHyps(ob.hyps, ob.at)
	for k, h := range q.hyps[:ob.hyps] {
		cmd := q.asserts[k]
		if named && q.prem[k].inv != nil {
			cmd = name(h, "h."+strconv.Itoa(k))
		}
		cmds = append(cmds, cmd)
	}
	if !ob.consistent {
		cmds = append(cmds, name(not(ob.term), coreGoal))
	}
	return cmds
}

// printHyps prints hyps[:n]'s assert commands not printed yet, chaining their hashes.
func (q *query) printHyps(n int, at Pos) {
	if q.chain == nil {
		h := sha256.New()
		for _, c := range slices.Concat(q.decls, q.defs) {
			h.Write([]byte(c + "\n"))
		}
		q.chain = []string{string(h.Sum(nil))}
	}
	for k := len(q.asserts); k < n; k++ {
		a := q.assert(q.hyps[k], at)
		h := sha256.New()
		h.Write([]byte(q.chain[k]))
		h.Write([]byte(a))
		q.asserts, q.chain = append(q.asserts, a), append(q.chain, string(h.Sum(nil)))
	}
}

// scriptKey is equal for obligations whose scripts (scriptAs) are, printing none whole: chain hashes their prefix.
func (q *query) scriptKey(i int, named bool) string {
	ob := q.obs[i]
	q.printHyps(ob.hyps, ob.at)
	key := q.chain[ob.hyps]
	if !ob.consistent {
		key += q.assert(not(ob.term), ob.at)
	}
	for k := range ob.hyps {
		if named && q.prem[k].inv != nil {
			key += " h." + strconv.Itoa(k)
		}
	}
	return key
}

// script is c's commands, put together only when it is solved: checks share their query's.
func (c check) script() []string {
	if c.cmds != nil {
		return c.cmds
	}
	if c.consistent {
		return slices.Concat(c.q.decls, c.q.defs, c.hyps)
	}
	return slices.Concat(c.q.decls, c.q.defs, c.hyps, []string{c.negation})
}

// split is c's goal in cases and what each is asserted after, nil if it has none: before, c's commands without the
// premises after the step (which drown cvc5 in cases it otherwise proves at once), if any. Made when solved, not kept:
// they'd add up over checks.
func (c check) split(before []string) (cases []term, base []string, lean bool) {
	if cases, _ = c.splits(); cases == nil {
		return nil, nil, false
	}
	if base, lean = before, before != nil; !lean {
		base = c.script()
	}
	return cases, base[: len(base)-1 : len(base)-1], lean // less the negation
}

// splits is c's goal in cases (query.splits), none for a retry; capped if verify.split-cases left a variable out.
func (c check) splits() (cases []term, capped bool) {
	if c.ob == nil || c.cmds != nil {
		return nil, false
	}
	return c.q.splits(c.ob, c.most)
}

// leaner is c's commands with no assumption past the role most, nil if that leaves none out. Fewer assumptions prove
// less, but the solver can drown in ones a proof doesn't need.
func (c check) leaner(most role) []string {
	if c.consistent {
		return nil
	}
	out := slices.Concat(c.q.decls, c.q.defs)
	for k, cmd := range c.hyps {
		if c.q.prem[k].as <= most {
			out = append(out, cmd)
		}
	}
	if len(out) == len(c.q.decls)+len(c.q.defs)+len(c.hyps) {
		return nil
	}
	return append(out, c.negation)
}

// verdict reads a check's answer: an obligation is proved when its negation is unsat; a consistency check fails only
// on a refutation, since models of quantified states are out of reach.
func verdict(r smt.Result, consistent bool) Verdict {
	switch {
	case consistent && r == smt.Unsat:
		return Contradictory
	case consistent, r == smt.Unsat:
		return Proved
	case r == smt.Sat:
		return Failed
	}
	return Unknown
}

// tuning is the options c's solver takes after its timeout.
func (c check) tuning() []string {
	if c.consistent && !c.plain {
		return slices.Concat(smt.Tuning(), smt.RefuteTuning())
	}
	return smt.Tuning()
}

// limits are the time a check may take, or with units the resource units cvc5 spends in that time on a reference
// machine, unitsPerSecond to a second.
type limits struct {
	timeout time.Duration
	units   bool
}

// unitsPerSecond is about what cvc5 1.5 spends in a second on slow proof queries (375k pooled over diskpaxos's, on a
// Ryzen 9 at 16 queries at once; one query's rate ranges from 50k to 2M).
const unitsPerSecond = 400_000

// guard is how many times a resource limit's time a check may run before it is stopped all the same: cvc5 doesn't
// count every phase.
const guard = 4

// limits are o's for checks of timeout.
func (o VerifyOptions) limits(timeout time.Duration) limits { return limits{timeout, o.Deterministic} }

// set bounds s's next check-sats at d.
func (l limits) set(s *smt.Solver, d time.Duration) error {
	if err := s.SetTimeout(l.wall(d)); err != nil { // the watchdog's limit too
		return err
	}
	return s.Do(l.cmds(d)[1:]...)
}

// cmds are what set sends: the time limit, then the resource limit if any.
func (l limits) cmds(d time.Duration) []string {
	if !l.units || d <= 0 {
		return []string{smt.TimeoutCmd(d)}
	}
	return []string{smt.TimeoutCmd(l.wall(d)), smt.ResourceCmd(int64(d.Seconds() * unitsPerSecond))}
}

// wall is the time limit for d: with units, a guard past them.
func (l limits) wall(d time.Duration) time.Duration {
	if !l.units || d <= 0 {
		return d
	}
	return guard * d
}

// limit is a check's time limit, 0 for none.
func (c check) limit(timeout time.Duration) time.Duration {
	switch {
	case c.consistent:
		return consistencyLimit
	case timeout == 0:
		return 0
	}
	return max(timeout, leastLimit)
}

// solve runs the checks, workers at a time, each in a solver process of its own: cvc5 keeps state across
// reset-assertions, so a reused solver's verdicts would depend on which checks it ran before. Each solver, a check's
// racer too, holds one of workers slots, and ctx's smt.Budget bounds their memory. A failure that one command may rule
// out for others gets leastLimit in each first: one that lacks the fact would take its whole timeout before the one
// that has it runs.
func solve(ctx context.Context, bin string, prelude []string, checks []check, workers int, lim limits, b board) ([]Verdict, error) {
	out := make([]Verdict, len(checks))
	g, gctx := errgroup.WithContext(ctx)
	g.SetLimit(workers)
	slots := semaphore.NewWeighted(int64(workers))
	run := func(i int, lim limits) (err error) {
		out[i], err = solveOne(gctx, bin, prelude, checks[i], lim, b, slots)
		return err
	}
	var shared, rest []int
	for i, c := range checks {
		if b.shared(c.goal) && (lim.timeout == 0 || lim.timeout > leastLimit) {
			shared = append(shared, i)
		} else {
			rest = append(rest, i)
		}
	}
	var quick sync.WaitGroup
	quick.Add(len(shared))
	for _, i := range shared {
		g.Go(func() error {
			defer quick.Done()
			return run(i, limits{leastLimit, lim.units})
		})
	}
	for _, i := range rest {
		g.Go(func() error { return run(i, lim) })
	}
	quick.Wait()
	for _, i := range shared {
		if out[i] == Unknown {
			g.Go(func() error { return run(i, lim) })
		}
	}
	if err := g.Wait(); err != nil {
		return nil, err
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	return out, nil
}

// rawSize is how many bytes of query are too many to simplify: cvc5 simplifies 300 KB in under 5s but can take a minute
// for 2 MB, past any limit. Smaller queries prove less without it.
const rawSize = 1 << 20

// sizeTuning is the tuning for a script of body's size.
func sizeTuning(body []string) []string {
	if bytesOf(body) > rawSize {
		return smt.RawTuning()
	}
	return nil
}

// constArray reports whether cmds have a constant array.
func constArray(cmds []string) bool {
	return slices.ContainsFunc(cmds, func(cmd string) bool { return strings.Contains(cmd, "(as const ") })
}

// solveOne runs c in a fresh solver, killed mid-way if a trace or another command makes c moot. Others race it, each
// after portfolioDelay or an unknown: one with the goals as its only hypotheses, one without models (cvc5 is many times
// faster either way on different queries), and two tuned for updated arrays, of which the first assumes the premises
// only before the step. Each gets firstTurn before the first and third, unless they gave up, get the rest of the
// timeout: checks that no attempt proves would hold every slot till then, and keep out the attempts that prove others.
// A big check's near scripts go before all of these.
func solveOne(ctx context.Context, bin string, prelude []string, c check, lim limits, b board, slots *semaphore.Weighted) (Verdict, error) {
	if c.proved {
		return Proved, nil
	}
	if b.settled(c.goal) {
		return b.moot(c.goal), nil
	}
	if c.kept() {
		b.checked(c.goal, c.in)
		return Proved, nil
	}
	sctx, kill := context.WithCancel(ctx)
	defer kill()
	unwatch := context.AfterFunc(b.ctx(c.goal), kill)
	slotted := func(start smt.Starter) smt.Starter { // a slot per solver, not per check: a racer can't wait on its own
		return func(ctx context.Context, bin string) (*smt.Solver, error) {
			if err := slots.Acquire(ctx, 1); err != nil {
				return nil, err
			}
			context.AfterFunc(ctx, func() { slots.Release(1) }) // ctx ends with the solver
			return start(ctx, bin)
		}
	}
	var rejected atomic.Pointer[smt.Error] // set by any racer
	ask := func(s *smt.Solver, limit time.Duration, tuning []string, cmds ...[]string) (smt.Result, error) {
		run := func() (smt.Result, error) {
			if err := lim.set(s, limit); err != nil {
				return smt.Unknown, err
			}
			body := slices.Concat(append([][]string{prelude}, cmds...)...)
			if err := s.Do(slices.Concat(c.tuning(), tuning, sizeTuning(body), []string{setLogic}, body)...); err != nil {
				return smt.Unknown, err
			}
			return s.Check()
		}
		r, err := run()
		if se, failed := solverFailed(sctx, err); failed { // cvc5 rejects some array queries: unknown, not a dead run
			rejected.Store(se)
			return smt.Unknown, nil
		}
		return r, err
	}
	if scripts := c.near(); scripts != nil {
		limit := nearLimit
		if l := c.limit(lim.timeout); l > 0 {
			limit = min(limit, l)
		}
		r, _ := smt.Race(sctx, bin, 0, smt.Racer{Start: slotted(smt.StartOnce), Check: func(s *smt.Solver) (smt.Result, error) {
			for i, cmds := range scripts {
				if i > 0 {
					if err := s.Reset(); err != nil {
						return smt.Unknown, err
					}
				}
				if r, err := ask(s, limit, nil, cmds); err != nil || r == smt.Unsat {
					return r, err
				}
			}
			return smt.Unknown, nil
		}})
		if r == smt.Unsat && unwatch() { // any other answer, or error, is for the whole script to settle
			b.checked(c.goal, c.in)
			return Proved, nil
		}
		rejected.Store(nil)
	}
	type attempt struct {
		start  smt.Starter
		cmds   []string
		cases  []term // a split goal's, asserted after cmds in turn: proved once each is
		done   int    // cases proved in earlier turns
		along  bool   // starts with the attempt before it
		lean   bool   // without some assumptions
		tuning []string
		again  bool // worth more than a turn: it ran out of time rather than gave up
	}
	cmds := c.script()
	attempts := []*attempt{{start: smt.StartOnce, cmds: cmds, again: true}} // one check-sat each: incremental mode answers unknown to some in no time
	lean := func(cmds, tuning []string) {
		if cmds != nil {
			attempts = append(attempts, &attempt{start: smt.StartOnce, cmds: cmds, lean: true, tuning: tuning})
		}
	}
	lean(c.leaner(goalBefore), smt.LeanTuning())
	before := c.leaner(premiseBefore)
	if cases, base, lean := c.split(before); cases != nil { // along unless second: it would push back every attempt after it
		attempts = append(attempts, &attempt{start: smt.StartOnce, cmds: base, cases: cases, along: len(attempts) > 1, lean: lean, again: true})
	}
	attempts = append(attempts, &attempt{start: smt.StartOnceModelless, cmds: cmds, again: true})
	lean(before, smt.UpdateTuning())
	if !c.consistent {
		tuning := smt.UpdateTuning()
		if !constArray(prelude) && !constArray(cmds) {
			tuning = append(tuning, smt.PlainArrays()...)
		}
		attempts = append(attempts, &attempt{start: smt.StartOnce, cmds: cmds, tuning: tuning})
	}
	// split asks a's cases in turn from the first not yet proved, in one solver: a fresh one waits for a slot
	split := func(s *smt.Solver, a *attempt, left time.Duration) (smt.Result, error) {
		deadline, first := time.Now().Add(left), a.done
		if lim.units { // the cases share it evenly: what time is left depends on the load
			left /= time.Duration(len(a.cases) - first)
		}
		for ; a.done < len(a.cases); a.done++ {
			if a.done > first {
				if err := s.Reset(); err != nil {
					return smt.Unknown, err
				}
				if left > 0 && !lim.units {
					if left = time.Until(deadline); left <= 0 {
						return smt.Unknown, nil
					}
				}
			}
			g, ok := not(a.cases[a.done]).print(maxTerm) // printed only now: most goals are proved before their split starts
			if !ok {
				return smt.Unknown, nil
			}
			if r, err := ask(s, left, a.tuning, a.cmds, []string{"(assert " + g + ")"}); err != nil || r != smt.Unsat {
				return r, err
			}
		}
		return smt.Unsat, nil
	}
	// race runs attempts for limit in all, 0 for none; with turns, for limit each from when it gets its slot
	race := func(attempts []*attempt, limit time.Duration, turns bool) (smt.Result, error) {
		began := time.Now()
		racers := make([]smt.Racer, len(attempts))
		for i, a := range attempts {
			racers[i] = smt.Racer{Start: slotted(a.start), Along: a.along, Check: func(s *smt.Solver) (r smt.Result, err error) {
				left := limit
				if limit > 0 && !turns && i > 0 && !lim.units {
					if left -= time.Since(began); left <= 0 {
						return smt.Unknown, nil
					}
				}
				asked := time.Now()
				if a.cases != nil {
					r, err = split(s, a, left)
				} else {
					r, err = ask(s, left, a.tuning, a.cmds)
				}
				gaveUp := func() bool { // rather than ran out
					if lim.units {
						return s.Incomplete()
					}
					return time.Since(asked) < limit
				}
				if turns && a.again && r == smt.Unknown && err == nil && gaveUp() {
					a.again = false
				}
				if a.lean && r == smt.Sat { // of fewer assumptions: no counterexample
					r = smt.Unknown
				}
				return r, err
			}}
		}
		delay := portfolioDelay
		if !turns && !c.consistent { // a short limit (a keep check's): every racer still joins within it
			delay = min(delay, limit/time.Duration(len(racers)))
		}
		return smt.Race(sctx, bin, delay, racers...)
	}
	limit := c.limit(lim.timeout)
	turns := limit == 0 || limit > 2*firstTurn
	var r smt.Result
	var err error
	if turns {
		if r, err = race(attempts, firstTurn, true); limit > 0 {
			limit -= firstTurn
		}
		if r == smt.Unknown { // the others are done: none answered
			attempts = slices.DeleteFunc(attempts, func(a *attempt) bool { return !a.again })
		}
	}
	if !turns || len(attempts) > 0 && sctx.Err() == nil && (err == nil && r == smt.Unknown || errors.Is(err, smt.ErrOverdue)) {
		r, err = race(attempts, limit, false)
	}
	switch {
	case !unwatch() && err != nil: // a trace or another command made it moot
		return b.moot(c.goal), nil
	case errors.Is(err, smt.ErrOverdue):
		return verdict(smt.Unknown, c.consistent), nil
	case err != nil:
		return "", err
	}
	if se := rejected.Load(); r == smt.Unknown && se != nil { // the other racer may have answered after all
		if c.consistent && !c.plain {
			var cmds []string
			if c.retry != nil {
				cmds, c.retry = c.retry(), nil
			}
			if cmds != nil {
				prelude, c.cmds = nil, cmds
			} else {
				c.plain = true
			}
			return solveOne(ctx, bin, prelude, c, lim, b, slots)
		}
		c.rejected.Store(se)
	}
	v := verdict(r, c.consistent)
	if v == Proved {
		b.checked(c.goal, c.in)
	}
	return v, nil
}

// initsAt is where the axioms and init conditions start, and what they are called.
func (v *verifier) initsAt() (Pos, string) {
	pf, at, what := v.prog.Proofs, Pos{}, "the init conditions"
	if len(pf.Inits) > 0 {
		at = pf.Inits[0].pos()
	} else if len(pf.Axioms) > 0 {
		at = pf.Axioms[0].pos()
	}
	if len(pf.Axioms) > 0 {
		what = "the axioms and init conditions"
	}
	return at, what
}

// finiteLimit bounds the search for a finite world where the init conditions hold.
const finiteLimit = 2 * time.Second

// finiteWorld warns when cvc5's finite model finding finds no finite world where the axioms and init conditions
// hold: if only infinite ones do (a ring over machine, which includes null, say), the proof covers no system that
// runs. It encodes the machines' variables and the init conditions alone (the label bookkeeping leaves it unknown)
// now, and solves in the background: the channel gives the warning, or "". Only running out of time is evidence:
// cvc5 gives up at once on fragments it can't decide.
func (v *verifier) finiteWorld(ctx context.Context, bin string, prelude []string) <-chan string {
	out := make(chan string, 1)
	pf := v.prog.Proofs
	if len(pf.Inits) == 0 && len(pf.Axioms) == 0 {
		out <- ""
		return out
	}
	at, what := v.initsAt()
	q := &query{name: "finite world"}
	g := v.fresh(q)
	for _, e := range pf.Inits {
		q.assume(v.holds(q, g, e))
	}
	body := slices.Concat([]string{setLogic}, prelude, q.between(mark{}, q.mark()))
	go func() {
		r, err := findFinite(ctx, bin, body, true)
		if errors.Is(err, smt.ErrOverdue) {
			r, err = smt.Unknown, nil
		}
		if err != nil || r != smt.Unknown { // an error is no evidence; sat: a finite world; unsat: the consistency check says so
			out <- ""
			return
		}
		out <- fmt.Sprintf("%s: no finite world where %s hold found in %s: if only infinite ones do, the proof covers "+
			"no system that runs (a quantifier over machine ranges over null too)", at, what, finiteLimit)
	}()
	return out
}

// defaultStart warns when no start with a machine of every kind, each in its start state with every variable at P's
// default, satisfies the init conditions, whatever the pure functions are: P starts there, so the proof may cover no
// run. Encoded before the prelude, which must declare the sorts it uses; nil without init conditions.
func (v *verifier) defaultStart() *startCheck {
	inits := v.prog.Proofs.Inits
	if len(inits) == 0 {
		return nil
	}
	q := &query{name: "default start"}
	g := v.fresh(q)
	v.startStates(q, g)
	r := boundVar("r")
	zero := func(vs *VarStmt) term { return v.s.zero(v.s.ty(vs.Type), vs.Pos) }
	for _, m := range v.s.machines() {
		q.assume(quant("exists", []term{r}, []string{sortM}, kindIs(r, m)))
		set := v.startSets(m) // an init condition may give these
		for _, vs := range m.Vars {
			for _, n := range vs.Names {
				if !set[n] {
					q.assume(forall(r, sortM, implies(kindIs(r, m), eq(sel(g.fields[m][n], r), zero(vs)))))
				}
			}
		}
	}
	for _, sp := range v.s.specs() {
		for _, vs := range sp.Vars {
			for _, n := range vs.Names {
				q.assume(eq(g.svars[sp][n], zero(vs)))
			}
		}
	}
	c := &startCheck{start: q.between(mark{}, q.mark()), each: make([][]string, len(inits)), at: make([]string, len(inits))}
	for i, e := range inits {
		from := q.mark()
		q.assume(v.holds(q, g, e))
		c.each[i], c.at[i] = q.between(from, q.mark()), e.pos().String()
	}
	p, what := v.initsAt()
	c.inits, c.together = p.String(), what+" together"
	return c
}

// startStates assumes every machine and spec in its start state.
func (v *verifier) startStates(q *query, g *globals) {
	r := boundVar("r")
	for _, m := range v.s.machines() {
		q.assume(forall(r, sortM, implies(kindIs(r, m), eq(sel(g.st[m], r), con("s", m.Name, m.Start.Name)))))
	}
	for _, sp := range v.s.specs() {
		q.assume(eq(g.spec[sp], con("s", sp.Name, sp.Start.Name)))
	}
}

// startSets are m's variables that its start entry may set, itself or in the handler of what it raises.
func (v *verifier) startSets(m *MachineDecl) map[string]bool {
	set, seen := map[string]bool{}, map[*FunDecl]bool{}
	var run func(f *FunDecl)
	run = func(f *FunDecl) {
		if f == nil || f.Body == nil || seen[f] {
			return
		}
		seen[f] = true
		mod := v.modifiedIn(f.Body, true)
		maps.Copy(set, mod.fields)
		for ev := range mod.raises {
			if t := m.Start.On[ev]; t != nil {
				run(t.Fun)
			}
		}
	}
	run(m.Start.Entry)
	return set
}

// startCheck is defaultStart's query: the start, each init condition's commands and position, and where and how to
// name them all.
type startCheck struct {
	start           []string
	each            [][]string
	at              []string
	inits, together string
}

// findFinite looks for a finite world where script holds, within finiteLimit: unknown is only running out of time, as a
// fragment cvc5 can't decide (sizeof's sequences) counts as sat. mbqi adds model-based instantiation.
func findFinite(ctx context.Context, bin string, script []string, mbqi bool) (smt.Result, error) {
	s, err := smt.StartOnce(ctx, bin)
	if err != nil {
		return smt.Unknown, err
	}
	defer func() { _ = s.Close() }()
	tuning := slices.Concat(smt.Tuning(), smt.FiniteTuning())
	if mbqi {
		tuning = append(tuning, smt.RefuteTuning()...)
	}
	if err = s.SetTimeout(finiteLimit); err == nil {
		err = s.Do(slices.Concat(tuning, script)...)
	}
	if err != nil {
		return smt.Unknown, err
	}
	r, err := s.Check()
	if err == nil && r == smt.Unknown && s.Incomplete() {
		r = smt.Sat
	}
	return r, err
}

// solve gives the warning, or "", on the channel, solving in the background like finiteWorld. It names the init
// conditions that fail alone, else all of them.
func (c *startCheck) solve(ctx context.Context, bin string, prelude []string) <-chan string {
	out := make(chan string, 1)
	if c == nil {
		out <- ""
		return out
	}
	base := slices.Concat([]string{setLogic}, prelude, c.start)
	go func() {
		var plain atomic.Bool // cvc5 rejects some array queries with mbqi: once it has, ask without
		unsat := func(cmds []string) bool {
			script := slices.Concat(base, cmds)
			mbqi := !plain.Load()
			res, err := findFinite(ctx, bin, script, mbqi)
			if _, failed := solverFailed(ctx, err); failed && mbqi {
				plain.Store(true)
				res, err = findFinite(ctx, bin, script, false)
			}
			return err == nil && res == smt.Unsat
		}
		if !unsat(slices.Concat(c.each...)) {
			out <- ""
			return
		}
		named := c.at
		if len(c.each) > 1 {
			fails := make([]bool, len(c.each))
			var wg sync.WaitGroup
			for i, cmds := range c.each {
				wg.Go(func() { fails[i] = unsat(cmds) })
			}
			wg.Wait()
			named = nil
			for i, f := range fails {
				if f {
					named = append(named, c.at[i])
				}
			}
		}
		at, what := strings.Join(named, ", "), "each of these init conditions"
		switch len(named) {
		case 0:
			at, what = c.inits, c.together
		case 1:
			what = "this init condition"
		}
		out <- fmt.Sprintf("%s: no start with a machine of every kind, their variables at P's default values, satisfies %s: the proof "+
			"covers no run from P's start, unless the condition means the state after the start entries ran. A machine that a new makes "+
			"is there from the start too", at, what)
	}()
	return out
}

// firstTurn is how long each attempt at a check runs at first.
const firstTurn = 5 * time.Second

// portfolioDelay is how long a check runs before the next of its racers joins.
const portfolioDelay = time.Second

// modified is what a statement may change: locals, the running machine's variables and state, and whether it sends
// (which also changes what the specs observing the event hold).
type modified struct {
	locals       map[string]*ty // with their types, nil where unknown
	fields       map[string]bool
	state, sends bool
	leaves       bool            // a goto, raise or receive: the handler may end or wait
	events       map[string]bool // events sent: the specs observing them change too
	takes        map[string]bool // events its receives take: true if each of them does
	gotos        map[*StateDecl]bool
	raises       map[string]bool
	calls        map[*FunDecl]bool // the functions it calls, and those they call
}

func (v *verifier) modified(s Stmt) modified { return v.modifiedIn(s, false) }

// modifiedIn is modified, the receives' cases too when cases is set: what later steps resuming it may change.
// Callers only read the maps; it is the same for every encoding, so it is worked out once.
func (v *verifier) modifiedIn(s Stmt, cases bool) modified {
	k := modKey{s, cases}
	if m, ok := v.s.mods[k]; ok {
		return m
	}
	if v.s.mods == nil {
		v.s.mods = map[modKey]modified{}
	}
	m := v.walkModified(s, cases)
	v.s.mods[k] = m
	return m
}

type modKey struct {
	s     Stmt
	cases bool
}

// exits says the code may goto or raise.
func (m modified) exits() bool { return len(m.gotos)+len(m.raises) > 0 }

// observed says spec sp observes an event the code may send.
func (m modified) observed(sp *MachineDecl) bool {
	return slices.ContainsFunc(sp.Observes, func(e string) bool { return m.events[e] })
}

func (v *verifier) walkModified(s Stmt, cases bool) modified {
	mod := modified{locals: map[string]*ty{}, fields: map[string]bool{}, events: map[string]bool{},
		takes: map[string]bool{}, gotos: map[*StateDecl]bool{}, raises: map[string]bool{}, calls: map[*FunDecl]bool{}}
	received := false
	var walk, walkStmt func(s Stmt, top bool)
	var calls func(e Expr)
	root := func(e Expr, top bool) {
		for {
			switch x := e.(type) {
			case *FieldExpr:
				e = x.X
				continue
			case *TupleIdxExpr:
				e = x.X
				continue
			case *IndexExpr:
				e = x.X
				continue
			case *IdentExpr:
				switch {
				case x.Kind == Local && top:
					mod.locals[x.local()] = v.prog.tys[x]
				case x.Kind == MachineVar:
					mod.fields[x.Name] = true
				default:
				}
			}
			return
		}
	}
	declared := func(s *VarStmt) {
		for i := range s.Names {
			mod.locals[s.local(i)] = v.s.ty(s.Type)
		}
	}
	calls = func(e Expr) {
		inspect(e, func(e Expr) {
			if _, ok := e.(*NewExpr); ok && v.prog.ordered { // it changes what the made machine knows, which goes with the sends
				mod.sends = true
			}
			if c, ok := e.(*CallExpr); ok && c.Fun != nil && c.Fun.Body != nil && !mod.calls[c.Fun] {
				mod.calls[c.Fun] = true
				walk(c.Fun.Body, false)
			}
		})
	}
	eventsOf := func(ev Expr, into map[string]bool) {
		if id, ok := ev.(*IdentExpr); ok && id.Kind == Constant {
			into[id.Name] = true
			return
		}
		for _, e := range v.s.events() { // an event value: any event
			into[e] = true
		}
	}
	walk = func(s Stmt, top bool) { eachStmt(s, func(s Stmt) { walkStmt(s, top) }) }
	walkStmt = func(s Stmt, top bool) {
		_, ops := operands(s)
		for _, o := range ops {
			calls(*o.e)
		}
		switch s := s.(type) {
		case *Block, *IfStmt, *WhileStmt, *PrintStmt, *ReturnStmt, *AssertStmt, *AssumeStmt, *ExprStmt, *BreakStmt, *ContinueStmt: // only their calls
		case *VarStmt: // it sets them to their defaults
			if top {
				declared(s)
			}
		case *AssignStmt:
			root(s.LHS, top)
		case *InsertStmt:
			root(s.Coll, top)
		case *RemoveStmt:
			root(s.Coll, top)
		case *ForeachStmt:
			root(s.Item, top)
		case *SendStmt:
			mod.sends = true
			eventsOf(s.Event, mod.events)
		case *AnnounceStmt: // it changes only specs; havocking the sends too is merely coarser
			mod.sends = true
			eventsOf(s.Event, mod.events)
		case *GotoStmt:
			mod.state, mod.sends, mod.leaves = true, true, true
			mod.gotos[s.Target] = true
		case *RaiseStmt:
			mod.leaves = true
			eventsOf(s.Event, mod.raises)
		case *ReceiveStmt:
			mod.leaves = true
			evs := s.takes()
			for e := range mod.takes {
				mod.takes[e] = mod.takes[e] && slices.Contains(evs, e)
			}
			for _, e := range evs {
				if _, ok := mod.takes[e]; !ok {
					mod.takes[e] = !received
				}
			}
			received = true
			for _, c := range s.Cases {
				if cases {
					walk(c.Fun.Body, false)
				}
			}
		case *setTemp: // a temporary, set before it is read
			calls(s.x)
		case *tailCall: // every local starts again
			if top {
				for _, p := range s.Fun.Params {
					mod.locals[p.Name] = v.s.ty(p.Type)
				}
				eachVar(s.Fun.Body, declared)
			}
		default:
			panic(unsupported(s.pos(), "this statement"))
		}
	}
	walk(s, true)
	return mod
}

// inspect calls f on e and every expression inside it.
func inspect(e Expr, f func(Expr)) {
	depth := 0
	var walk func(Expr)
	walk = func(e Expr) { deep(&depth, func() { inspect1(e, f, walk) }) }
	walk(e)
}

func inspect1(e Expr, f func(Expr), inspect func(Expr)) {
	if e == nil {
		return
	}
	f(e)
	switch e := e.(type) {
	case *TupleExpr:
		for _, x := range e.Elems {
			inspect(x)
		}
	case *FieldExpr:
		inspect(e.X)
	case *TupleIdxExpr:
		inspect(e.X)
	case *IndexExpr:
		inspect(e.X)
		inspect(e.Idx)
	case *UnaryExpr:
		inspect(e.X)
	case *BinaryExpr:
		inspect(e.X)
		inspect(e.Y)
	case *CallExpr:
		for _, x := range e.Args {
			inspect(x)
		}
	case *CastExpr:
		inspect(e.X)
	case *QuantExpr: // proof expressions
		inspect(e.Body)
	case *TestExpr:
		inspect(e.X)
	case *TargetsExpr:
		inspect(e.X)
		inspect(e.Target)
	case *FlyingExpr:
		inspect(e.X)
	case *StartedExpr:
		inspect(e.X)
	case *WaitingExpr:
		inspect(e.X)
	case *TakeableExpr:
		inspect(e.X)
	case *BeforeExpr:
		inspect(e.X)
		inspect(e.Y)
	case *NewExpr:
		inspect(e.Payload)
	case *LitExpr, *IdentExpr, *ThisExpr, *NondetExpr, *DefaultExpr:
	default:
		panic(internalAt(e.pos(), "%T has parts unknown to inspect", e))
	}
}

// dump writes each obligation as a standalone SMT-LIB script with exactly the commands solveOne's first solver gets
// for the whole check (a big one's near scripts, and those racing it, lack some assumptions or have other options): the
// options every solver starts with, the timeout, the tuning, the prelude, its check and check-sat. NNN-MM.smt2 is job
// NNN's obligation MM, NNN-MM.retry.smt2 what is asked if the solver rejects that; the last of them is asked once more
// without the mbqi option if that is rejected too.
func dump(dir string, prelude []string, jobs []job, checks []check, refs [][]int, lim limits) error {
	if err := os.MkdirAll(dir, 0o750); err != nil {
		return err
	}
	for i, j := range jobs {
		for oi, ob := range j.q.obs {
			c := checks[refs[i][oi]]
			want := "unsat"
			if c.consistent {
				want = "anything but unsat"
			}
			write := func(name, when string, body []string) error {
				var b strings.Builder
				// a newline in the program's path would end the comment and add commands
				fmt.Fprintf(&b, "; %s\n", safe.Line(fmt.Sprintf("%s at %s%s: %s means proved", ob.what, ob.at, when, want)))
				for _, l := range slices.Concat(smt.StartOptions(), lim.cmds(c.limit(lim.timeout)), c.tuning(), sizeTuning(body), []string{setLogic}, body) {
					b.WriteString(l + "\n")
				}
				b.WriteString("(check-sat)\n")
				return os.WriteFile(filepath.Join(dir, name), []byte(b.String()), 0o600)
			}
			name := fmt.Sprintf("%03d-%02d", i, oi)
			if err := write(name+".smt2", "", slices.Concat(prelude, c.script())); err != nil {
				return err
			}
			if c.retry == nil {
				continue
			}
			if cmds := c.retry(); cmds != nil {
				if err := write(name+".retry.smt2", ", asked if the solver rejects "+name+".smt2", cmds); err != nil {
					return err
				}
			}
		}
	}
	return nil
}
