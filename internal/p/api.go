package p

import (
	"context"
	"errors"
	"iter"
	"strings"
	"time"
)

// Source is one .p file's name (for error positions) and text.
type Source struct {
	Name, Text string
}

// Parse parses sources into one program, resolves names and type-checks it.
func Parse(srcs ...Source) (_ *Program, err error) {
	defer func() { err = withCode(srcs, err) }()
	if len(srcs) == 0 {
		return nil, errors.New("no .p files")
	}
	prog := newProgram()
	prog.srcs = srcs
	prog.unordered, prog.reduced, prog.mirrors = map[string]bool{}, map[string]bool{}, map[string]bool{}
	for _, s := range srcs {
		prog.unordered[s.Name] = marked(s.Text, unorderedMark)
		if marked(s.Text, ReducedMark) {
			prog.reduced[s.Name] = true
		}
		for line := range strings.Lines(s.Text) {
			if name, ok := strings.CutPrefix(strings.TrimSpace(line), mirrorsMark); ok {
				prog.mirrors[strings.TrimSpace(name)] = true
			}
		}
	}
	var first error
	for _, s := range srcs { // every file, past an error, so one run lists every keyword clash
		if err := parse(s.Name, s.Text, prog); first == nil {
			first = err
		}
	}
	if len(prog.clashes) > 0 { // clashes first, then a syntax error not after one in its file
		return nil, errors.Join(append(prog.clashes, first)...)
	}
	if first != nil {
		return nil, first
	}
	if err := prog.resolve(); err != nil {
		return nil, err
	}
	if err := prog.typecheck(); err != nil {
		return nil, err
	}
	prog.lint()
	prog.markQuiet()
	prog.markLoops()
	return prog, nil
}

func newProgram() *Program {
	return &Program{
		Types: map[string]Type{}, typeAt: map[string]Pos{}, Enums: map[string]*EnumDecl{}, EnumElem: map[string]*EnumDecl{},
		Events: map[string]*EventDecl{haltEvent: {Name: haltEvent}}, // halt stops the machine that takes it
		Funs:   map[string]*FunDecl{}, MachineByID: map[string]*MachineDecl{}, Modules: map[string]*ModuleDecl{},
		Interfaces: map[string]*InterfaceDecl{}, Params: map[string]*ParamDecl{},
		Proofs: Proofs{Pures: map[string]*PureDecl{}, InvByName: map[string]*Invariant{}, Groups: map[string]*InvGroup{}},
	}
}

// DefaultTest is what P runs for a program with no test declarations: Main with every spec attached; nil when
// the program declares tests or has no Main machine.
func (prog *Program) DefaultTest() *TestDecl { return prog.dflt }

// Checks yields the tests to check: the declared ones, each parameterised one expanded lazily, or the default test
// when there are none. An assume that fails to evaluate yields its error and ends the sequence.
func (prog *Program) Checks() iter.Seq2[*TestDecl, error] {
	return func(yield func(*TestDecl, error) bool) {
		if prog.dflt != nil {
			yield(prog.dflt, nil)
			return
		}
		for _, t := range prog.Tests {
			if t.Param == nil {
				if !yield(t, nil) {
					return
				}
				continue
			}
			for c, err := range prog.expand(t) {
				if !yield(c, err) || err != nil {
					return
				}
			}
		}
	}
}

// Options control one test's exploration.
type Options struct {
	Schedules int    // schedules to run; 0: DefaultOptions' in a random search, no cap in an exhaustive one
	MaxSteps  int    // steps per schedule before it is cut short; random schedules are fair and get 10x, as P's -ms
	Seed      uint64 // schedule i uses Seed+i: Schedules 1 with a Bug's Seed replays that run
	Workers   int    // schedules run in parallel

	Exhaustive     bool          // explore every schedule depth first instead of sampling; Seed and Scheduler are unused
	FailOnMaxSteps bool          // a schedule still running at MaxSteps is a bug (P's --fail-on-maxsteps)
	Timeout        time.Duration // >0: stop the search after this long, reporting what ran (P's --timeout)
	Scheduler      Scheduler     // how sampled schedules pick each step's machine
	SearchMemory   uint64        // exhaustive search: most live heap, in bytes, before it stops (0: none)
	Activity       bool          // count the schedules reaching each machine kind, state and handler (Result.Activity)
	NoReduce       bool          // exhaustive search: every order of steps, no state left out as like another; for tests, and where steps are counted

	// Pure functions without a body, whose values cvc5 gives: the ints they range over, and the most tables per world
	// (0: any number).
	PureInts IntRange
	Worlds   int

	pures  *pureCheck // set by Check
	saves  int        // tests: instead of savedStates; -1: run every schedule from the start, hashing each state whole
	shares bool       // tests: hand out choices after each schedule, as if a worker always waited
}

func DefaultOptions() Options {
	return Options{Schedules: 1000, MaxSteps: 10000, Workers: 1, Worlds: DefaultWorlds}
}

// DefaultWorlds caps the tables listed per world: each costs a solver call slower than the last, and a loose init
// condition (null left free in a set) allows 2^applications.
const DefaultWorlds = 100

// Bug is the first failure a test found.
type Bug struct {
	Seed     uint64   // the failing schedule's seed (random search)
	Msg      string   // assertion, liveness, unhandled event or deadlock
	Trace    []string // the schedule's steps, re-run with tracing on
	State    []string // where that left each machine
	Internal bool     // pogo failed, not the program
	Unbegun  bool     // no schedule could begin: the solver is missing, or no values fit the init conditions
}

// Result is one test's outcome.
type Result struct {
	Test      string
	Schedules int // schedules run
	Bug       *Bug
	Coverage  []Coverage        // one per scenario, in declaration order
	Activity  []Activity        // with Options.Activity: per machine kind created or that could be, its states' and handlers' schedules
	Scheduler Scheduler         // the scheduler the search used
	TimedOut  bool              // Options.Timeout passed before the search ended
	Receives  []ReceiveActivity // with Options.Activity: global functions' receive cases
	Pures     *PureWorlds       // pure functions without a body: the worlds their values came from; nil: none
	Reduced   bool              // the test has specs or machines the model, marked ReducedMark, wasn't made for: no bug is no proof

	// Exhaustive search only.
	Exhaustive  bool
	States      int      // distinct states reached
	Cut         int      // schedules stopped at MaxSteps, when their ends are too far: behaviour beyond it is unexplored
	Complete    bool     // every schedule was explored: to its end, or to MaxSteps if Cut
	OutOfMemory bool     // Options.SearchMemory was passed before the search ended
	Growth      []Growth // when it stopped early: the machine kinds its states so far differ in, the most first
}

// Unchecked says the search stopped before it ran one schedule to its end: finding no bug then says nothing.
func (r Result) Unchecked() bool { return r.Bug == nil && r.Schedules == 0 }

// Scenarios a model says with what finding no bug doesn't prove.
const (
	PastLimits = "PastLimits" // it stopped following the schedule, or took something for granted on the way
	SomeRounds = "SomeRounds" // it goes round some loop only so many times, or a buffer holds less than the program's
	Assumed    = "Assumed"    // it takes the libraries it doesn't follow to do as it says: still a proof
	Guessed    = "Guessed"    // it left the schedule at a guess: the test Possible checks those
)

// Satisfied is how many schedules satisfied a scenario.
func (r Result) Satisfied(scenario string) int {
	for _, c := range r.Coverage {
		if c.Scenario == scenario {
			return c.Satisfied
		}
	}
	return 0
}

// Proven says every schedule was explored to its end and none failed, with nothing the model or Options.Worlds leaves out.
func (r Result) Proven() bool {
	return r.Bug == nil && r.Exhaustive && r.Complete && r.Cut == 0 && !r.Reduced && (r.Pures == nil || !r.Pures.Capped) &&
		r.Satisfied(PastLimits) == 0 && r.Satisfied(SomeRounds) == 0 && r.Satisfied(Guessed) == 0
}

// ReducedMark, a comment on a line of its own, says that the machines in its file leave out steps that the specs in it
// don't need. A spec from another file may.
const ReducedMark = "//pogo:reduced"

// beyondReduced: t runs machines of a file marked ReducedMark with specs or machines of another.
func (prog *Program) beyondReduced(t *TestDecl) bool {
	if len(prog.reduced) == 0 {
		return false
	}
	reduced, files := false, map[string]bool{}
	for d := range prog.kinds(t, append(t.Specs[:len(t.Specs):len(t.Specs)], prog.MachineByID[t.Main])) {
		reduced = reduced || prog.reduced[d.File]
		files[d.File] = true
	}
	return reduced && len(files) > 1
}

// Coverage is how many schedules satisfied a scenario (entered one of its cold states).
type Coverage struct {
	Scenario  string `json:"scenario"`
	Satisfied int    `json:"satisfied"` // schedules
}

// Test finds a test Checks yields by exact name, expanding only the parameterised test the name belongs to.
func (prog *Program) Test(name string) *TestDecl {
	if prog.dflt != nil && prog.dflt.Name == name {
		return prog.dflt
	}
	for _, t := range prog.Tests {
		switch {
		case t.Param == nil && t.Name == name:
			return t
		case t.Param != nil && strings.HasPrefix(name, t.Name+"___"):
			for c, err := range prog.expand(t) {
				if err != nil {
					return nil
				}
				if c.Name == name {
					return c
				}
			}
		}
	}
	return nil
}

// Check runs t's schedules until one fails or all pass; zero Options fields take DefaultOptions, except Schedules
// in an exhaustive search.
func (prog *Program) Check(ctx context.Context, t *TestDecl, o Options) Result {
	d := DefaultOptions()
	if o.MaxSteps <= 0 {
		o.MaxSteps = d.MaxSteps
	}
	if o.Workers <= 0 {
		o.Workers = d.Workers
	}
	if o.Timeout > 0 {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeoutCause(ctx, o.Timeout, errTimedOut)
		defer cancel()
	}
	var err error
	if o.pures, err = prog.newPureCheck(o); err != nil {
		return Result{Test: t.Name, Bug: &Bug{Msg: err.Error()}}
	}
	var r Result
	if o.Exhaustive {
		r = prog.exhaust(ctx, t, o)
	} else {
		if o.Schedules <= 0 {
			o.Schedules = d.Schedules
		}
		r = prog.explore(ctx, t, o)
	}
	r.TimedOut = errors.Is(context.Cause(ctx), errTimedOut)
	r.Pures = o.pures.summary()
	r.Reduced = prog.beyondReduced(t)
	return r
}

var errTimedOut = errors.New("timed out")
