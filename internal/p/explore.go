package p

import (
	"context"
	"fmt"
	"math/rand/v2"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
)

type coin int

const (
	coinRandom coin = iota
	coinTrue
	coinFalse
)

// run is one schedule of a test: machines, monitors and the random choices that order them.
type run struct {
	prog       *Program
	test       *TestDecl
	rng        *rand.Rand
	machines   []*machine
	monitors   []*machine // specs, then scenarios
	specs      []*machine
	scenarios  []*machine
	observers  map[string][]*machine // event -> monitors observing it, in assert order
	bug        *bugError
	failed     *machine // whose step found it, if one did
	trace      []string
	ops        int              // work done in the current step
	coin       coin             // how $ resolves in this schedule
	dfs        *dfs             // exhaustive search: choices come from it, not rng
	ctx        context.Context  // nil: never cancelled
	replay     *replaying       // replaying a counterexample: choices come from the solver's model
	sched      scheduler        // picks each step's machine, unless dfs does
	tracing    bool             // it keeps a trace
	cut        bool             // the schedule hit maxSteps
	fair       bool             // the schedule checks liveness by heat
	failCut    bool             // reaching maxSteps is a bug
	stopped    bool             // ctx ended the schedule before it finished: it doesn't count
	sendsFirst bool             // a send's scheduling point comes before it, not after (POS sees its receiver)
	steps      int              // scheduling steps taken
	did        outcome          // the current step's
	told       told             // what other machines or specs may see of it: see local.go
	before     int              // how many machines there were before it
	only       *machine         // paused in a merge after others saw some of its step: it goes on before they do; or nil
	enabled    []*machine       // schedule's scratch
	spares                      // the worker's, kept between its runs
	hit        []bool           // activity coverage: the parts this run reached, by part; nil: not counted
	bound      map[string]Value // the bound variables of the proof expression or pure function being evaluated
	mode       mode             // of the code it runs
	formulas   map[Expr]valueOf // the expressions outside handlers that it evaluated, compiled
	closed     *closedRun       // proving a closed handler by running it: every choice is explored

	// pure functions without a body: until main (holder) ends its start entry, the machines it creates
	// wait; then the world's table of values is fixed
	pures  *pureCheck
	holder *machine
	world  *pureWorlds // nil: not fixed
	table  int         // the world's table
	base   int         // machines before the world, which proof quantifiers skip
}

// choice picks one of n alternatives: at random, or the exhaustive search's next branch.
func (r *run) choice(n int) int {
	if r.dfs != nil {
		return r.dfs.choose(n)
	}
	return r.rng.IntN(n)
}

// flip resolves an unfair $.
func (r *run) flip() BoolV {
	switch r.coin {
	case coinTrue:
		return true
	case coinFalse:
		return false
	case coinRandom:
	}
	return r.choice(2) == 1
}

// chooses says m's step comes to a choice.
func (m *machine) chooses() {
	m.branched = true
	m.r.did.heated |= m.r.hot()
}

// pick draws one of n alternatives for m's step.
func (m *machine) pick(n int) int {
	m.chooses()
	return m.r.choice(n)
}

// nondet resolves $ (unfair) or $$ (fair) for m's step.
func (m *machine) nondet(fair bool, pos Pos) BoolV {
	if m.r.closed != nil {
		return m.r.closed.choice(2) == 1
	}
	if m.r.replay != nil {
		return m.r.replay.bool(pos)
	}
	m.chooses()
	var b BoolV
	if fair {
		i := m.r.choice(2)
		if d := m.r.dfs; d != nil {
			d.fair(fairPick{pos: pos, took: uint64(i), fair: bothWays}) //nolint:gosec // 0 or 1
		}
		b = i == 1
	} else {
		b = m.r.flip()
	}
	m.chose(b, nil, pos)
	return b
}

// chose logs what the choice at pos came to, and the collection that it was made from, if any.
func (m *machine) chose(v, from Value, pos Pos) {
	if !m.r.tracing {
		return
	}
	of := ""
	if from != nil {
		of = " of " + from.String()
	}
	m.r.log("%s chooses %s%s%s", m, quoted(v), of, atLine(pos))
}

// atLine is pos as a step of a trace ends with it.
func atLine(pos Pos) string { return fmt.Sprintf(" at %s:%d", filepath.Base(pos.File), pos.Line) }

// log appends a trace line; callers check r.tracing first so untraced runs build no strings.
func (r *run) log(format string, args ...any) {
	r.trace = append(r.trace, fmt.Sprintf(format, args...))
}

func (r *run) newMachine(d *MachineDecl, id int, payload Value) *machine {
	m := r.getMachine()
	m.r, m.id, m.decl, m.payload = r, id, d, payload
	if m.self != (MachineV{ID: id, Name: d.Name}) {
		m.self = MachineV{ID: id, Name: d.Name}
	}
	m.vars = append(m.vars, d.defaults...)
	m.foreign = Call{m}
	return m
}

// monitor adds a monitor of d, observing the events it observes.
func (r *run) monitor(d *MachineDecl) {
	mon := r.newMachine(d, 0, Null)
	mon.bit = bitOf(len(r.monitors))
	r.mark(d.part)
	r.monitors = append(r.monitors, mon)
	for i, e := range d.Observes {
		if !slices.Contains(d.Observes[:i], e) { // P's observes is a set: an event named twice is seen once
			r.observers[e] = append(r.observers[e], mon)
		}
	}
}

func (r *run) create(d *MachineDecl, payload Value) *machine {
	r.told.makes = true
	m := r.newMachine(d, len(r.machines)+1, payload)
	if r.dfs != nil { // its start may run again
		Copy(payload)
	}
	r.mark(d.part)
	r.machines = append(r.machines, m)
	return m
}

// notify runs every monitor observing ev, in the caller's step; each gets its own copy of the payload.
func (r *run) notify(ev event) {
	for _, mon := range r.observers[ev.name] {
		r.told.monitors |= mon.bit
		mon.moves()
		mon.observes(event{name: ev.name, payload: Copy(ev.payload)})
	}
}

// nullTaken is what a machine gets that takes the null event.
var nullTaken = event{name: nullEvent, payload: Null}

// dequeue takes the first event the current state doesn't defer, or the null event when there is none.
func (m *machine) dequeue() event {
	i := m.at - 1
	if i < 0 {
		i = m.next()
	}
	m.at, m.passed = 0, 0
	if i < 0 {
		m.r.told.more = true // an event queued first would have stopped it
		if m.r.tracing {
			m.r.log("%s takes the null event in %s", m, m.state.Name)
		}
		return nullTaken
	}
	e := m.take(i)
	if m.r.tracing {
		m.r.log("%s dequeues %s in %s", m, evString(e), m.state.Name)
	}
	return e
}

// enabled reports whether m can take a step now.
func (m *machine) enabled() bool {
	if m.r.holder != nil && m != m.r.holder {
		return false
	}
	if m.can == 0 {
		m.can = noStep
		switch {
		case !m.able():
		case m.r.dfs == nil: // only localFirst asks
			m.can = farther
		default:
			m.can = m.reaches()
		}
	}
	return m.can != noStep
}

func (m *machine) able() bool {
	switch m.park {
	case dead:
		return false
	case unstarted, preempted, turning:
		return true
	case receiving, idle:
	}
	i := m.next()
	m.at = i + 1
	return i >= 0 || m.park == idle && m.state.Null != nil
}

func (r *run) step(m *machine) {
	m.moves()
	r.ops = 0
	m.advance()
}

// execute runs the schedule to quiescence, a bug, or maxSteps.
func (r *run) execute(t *TestDecl, maxSteps int) {
	r.begin(t)
	r.schedule(maxSteps)
}

// begin sets up t: its monitors, started, and its main machine.
func (r *run) begin(t *TestDecl) {
	r.test = t
	r.observers = map[string][]*machine{}
	for _, d := range slices.Concat(t.Specs, t.Scenarios) {
		r.monitor(d)
	}
	r.specs, r.scenarios = r.monitors[:len(t.Specs)], r.monitors[len(t.Specs):]
	for _, mon := range r.monitors { // a monitor's start entry runs before anything happens
		if r.startMonitor(mon); r.bug != nil {
			return
		}
	}
	if main := r.create(r.prog.MachineByID[t.Main], Null); r.pures != nil {
		r.holder = main
	}
}

// schedule runs steps until nothing can move, a bug (a monitor's start may have found one), or maxSteps.
func (r *run) schedule(maxSteps int) {
	if r.bug != nil {
		return
	}
	heated := r.fair && r.dfs == nil // exhaustive search finds fair hot cycles instead
	var temps []int
	if heated {
		temps = make([]int, len(r.specs))
	}
	enabled := r.enabled // kept between the exhaustive search's schedules
	defer func() { r.enabled = enabled }()
	for ; r.steps < maxSteps || r.dfs != nil && r.dfs.goesOn(r.steps, maxSteps); r.steps++ {
		if r.ctx != nil && r.ctx.Err() != nil {
			r.stopped = true
			return
		}
		r.breathe()
		enabled = enabled[:0]
		for _, m := range r.machines {
			if m.enabled() {
				enabled = append(enabled, m)
			}
		}
		if len(enabled) == 0 {
			r.quiescent()
			return
		}
		var m *machine
		switch {
		case r.dfs != nil:
			if m = r.dfs.next(r, r.steps, enabled); m == nil {
				return
			}
		default:
			m = r.sched.next(r, r.steps, enabled)
		}
		r.told, r.before = told{more: r.holder != nil || r.only != nil}, len(r.machines)
		r.did, r.only = outcome{}, nil
		from := m.goes
		m.goes = 0
		r.step(m)
		if r.bug != nil {
			return
		}
		if r.dfs != nil {
			r.dfs.stepped(r, m)
			if to := m.goes; r.dfs.stuck == nil {
				if m.due { // it sent or created something, so going round again isn't doing nothing
					to = 0
				}
				r.dfs.goes.add(from, to)
			}
		}
		if heated {
			if r.warm(temps, maxSteps); r.bug != nil {
				return
			}
		}
	}
	r.cut = true
	r.endless(fmt.Sprintf("it was still running after %d steps", r.steps))
}

// endless makes a schedule that may never end a bug, with check.fail-on-maxsteps; why is how it showed.
func (r *run) endless(why string) {
	if r.failCut {
		r.bug = &bugError{msg: "the schedule may never end: " + why + " (check.fail-on-maxsteps)"}
	}
}

// outcome is what a step did that the state after it doesn't show; specs are bits. P looks for hot states between steps
// and at each choice in one.
type outcome struct {
	cooled uint64 // the specs that entered a cold state
	heated uint64 // those hot at a choice, and not cooled since
	open   bool   // it paused in a merge: P's step goes on
}

func (o *outcome) cool(spec int) { o.cooled, o.heated = o.cooled|1<<spec, o.heated&^(1<<spec) }

// hot is the specs in a hot state.
func (r *run) hot() (specs uint64) {
	for i, mon := range r.specs {
		if mon.state != nil && mon.state.Hot { // nil: yet to start
			specs |= 1 << i
		}
	}
	return specs
}

// warm counts steps in hot states since the last cold one: too many means the run never makes progress.
func (r *run) warm(temps []int, maxSteps int) {
	for i, mon := range r.specs {
		if r.did.cooled&(1<<i) != 0 {
			temps[i] = 0
		}
		if mon.state.Hot || r.did.heated&(1<<i) != 0 {
			temps[i]++
		}
		if temps[i] > maxSteps/2 { // P's liveness temperature threshold
			r.bug = &bugError{msg: fmt.Sprintf("liveness: %s spent %d steps in hot states (now %s) without reaching a cold one", mon, temps[i], mon.state.Name)}
			return
		}
	}
}

// startMonitor runs a monitor's start entry.
func (r *run) startMonitor(mon *machine) {
	defer func() {
		if rec := recover(); rec != nil {
			r.bug = failure(mon, rec)
		}
	}()
	mon.enterStart()
}

func (m *machine) enterStart() {
	m.park = idle
	m.leaveFor(m.decl.Start, Null, nil)
	m.goOn()
}

// quiescent checks what must hold when nothing can move: no machine stuck in receive, no monitor left hot.
func (r *run) quiescent() {
	for _, m := range r.machines {
		if m.park == receiving {
			r.bug = &bugError{msg: fmt.Sprintf("deadlock: %s is blocked in receive", m)}
			return
		}
	}
	for _, mon := range r.specs {
		if mon.state.Hot {
			r.bug = &bugError{msg: fmt.Sprintf("liveness: %s ended in hot state %s", mon, mon.state.Name)}
			return
		}
	}
}

// lower sets v to i if i is smaller.
func lower(v *atomic.Int64, i int64) {
	for f := v.Load(); i < f; f = v.Load() {
		if v.CompareAndSwap(f, i) {
			return
		}
	}
}

// maxSteps bounds a schedule: P's fair strategies run 10x the unfair max-steps, PCT and POS (unfair) max-steps.
func maxSteps(o Options) int {
	if !o.Scheduler.fair() {
		return o.MaxSteps
	}
	return 10 * o.MaxSteps
}

func seedOf(o Options, i int64) uint64 {
	return o.Seed + uint64(i) //nolint:gosec // i is a schedule index, never negative
}

func newRun(prog *Program, seed uint64, tracing bool) *run {
	rng := rand.New(rand.NewPCG(seed, 0x9e3779b97f4a7c15)) //nolint:gosec // schedules must replay from their seed
	prog.compiled(checking)
	r := &run{prog: prog, rng: rng, tracing: tracing, sched: random{}, fair: true}
	switch rng.IntN(8) { // $ is unfair in P: some schedules must see it never change
	case 0:
		r.coin = coinTrue
	case 1:
		r.coin = coinFalse
	}
	return r
}

// explore runs schedules Seed, Seed+1, ... in parallel; the lowest failing one is replayed with tracing.
func (prog *Program) explore(ctx context.Context, t *TestDecl, o Options) Result {
	var next, ran, limit atomic.Int64 // limit: lowest failing schedule index, or Schedules
	limit.Store(int64(o.Schedules))
	satisfied := make([]atomic.Int64, len(t.Scenarios))
	parts := prog.partCounts(o)
	length := 0
	if k := o.Scheduler.Kind; k == SchedPCT || k == SchedFairPCT {
		length = prog.pctLength(ctx, t, o)
	}
	start := func(seed uint64) *run {
		r := newRun(prog, seed, false)
		r.pures = o.pures
		o.Scheduler.start(r, length, o.MaxSteps)
		r.failCut = o.FailOnMaxSteps
		return r
	}
	var wg sync.WaitGroup
	for range o.Workers {
		wg.Go(func() {
			sat := make(tally, len(t.Scenarios)) // merged once at the end: no shared counter per schedule
			defer sat.into(satisfied)
			act := newHits(parts)
			defer act.into(parts)
			var kept spares
			for ctx.Err() == nil {
				i := next.Add(1) - 1
				if i >= limit.Load() {
					return
				}
				r := start(seedOf(o, i))
				r.ctx, r.spares = ctx, kept
				act.attach(r)
				r.execute(t, maxSteps(o))
				if r.stopped {
					return
				}
				ran.Add(1)
				if r.bug != nil {
					lower(&limit, i)
				}
				sat.count(r)
				act.count(r)
				kept = r.leaves()
			}
		})
	}
	wg.Wait()
	res := Result{Test: t.Name, Schedules: int(ran.Load()), Coverage: coverage(t, satisfied), Scheduler: o.Scheduler}
	res.Activity, res.Receives = prog.activity(t, parts)
	if f := limit.Load(); f < int64(o.Schedules) {
		seed := seedOf(o, f)
		res.Bug = start(seed).traced(t, maxSteps(o), nil, fmt.Sprintf("schedule %d failed but did not replay", seed))
		res.Bug.Seed = seed
	}
	return res
}

// traced re-runs a failing schedule with tracing on and returns its bug, which is bug if not nil; lost says that it
// didn't fail so again.
func (r *run) traced(t *TestDecl, maxSteps int, bug *bugError, lost string) *Bug {
	r.tracing = true
	r.execute(t, maxSteps)
	b := bugError{msg: "internal error: " + lost, internal: true}
	if r.bug != nil && (bug == nil || r.bug.msg == bug.msg) {
		b = *r.bug
	}
	return &Bug{Msg: b.msg, Trace: append(r.trace, "error: "+b.msg), State: r.state(), Internal: b.internal, Unbegun: b.unbegun}
}

// state is where each machine and spec is, with its variables and the events it hasn't taken.
func (r *run) state() []string {
	var out []string
	for _, m := range slices.Concat(r.machines, r.monitors) {
		if m.state == nil {
			out = append(out, m.String()+" hasn't started")
			continue
		}
		if m.park == dead && m != r.failed { // it halted
			continue
		}
		line := m.String() + " in " + m.state.Name
		if m.park == receiving {
			line += waitingMark
		}
		for i, f := range m.decl.fields {
			line += fmt.Sprintf(", %s = %s", f, quoted(m.vars[i]))
		}
		if len(m.inbox) > 0 {
			evs := make([]string, len(m.inbox))
			for i, ev := range m.inbox {
				evs[i] = evString(ev)
			}
			line += "; not taken yet: " + strings.Join(evs, ", ")
		}
		out = append(out, line)
	}
	return out
}

// tally counts the schedules that satisfied each scenario; each worker keeps one and merges it at the end.
type tally []int64

func (c tally) count(r *run) {
	for j, mon := range r.scenarios {
		if mon.satisfied {
			c[j]++
		}
	}
}

func (c tally) into(total []atomic.Int64) { addInto(c, total) }

func addInto(c []int64, total []atomic.Int64) {
	for j, n := range c {
		total[j].Add(n)
	}
}

func coverage(t *TestDecl, satisfied []atomic.Int64) []Coverage {
	var out []Coverage
	for j, sc := range t.Scenarios {
		out = append(out, Coverage{Scenario: sc.Name, Satisfied: int(satisfied[j].Load())})
	}
	return out
}
