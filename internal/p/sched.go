package p

import (
	"fmt"
	"slices"
)

// Scheduler picks the machine each step of a sampled schedule runs, as P's --sch-* options do.
type Scheduler struct {
	Kind SchedKind
	N    int // PCT and fair PCT: change points; probabilistic: coin flips
}

type SchedKind int

const (
	SchedRandom        SchedKind = iota // fair random, P's default
	SchedPCT                            // P's --sch-pct N: by priority, N change points; unfair
	SchedFairPCT                        // P's --sch-fairpct N: PCT for MaxSteps, then random
	SchedProbabilistic                  // P's --sch-probabilistic N: switch machines only when N coin flips are all tails
	SchedPOS                            // P's --sch-pos: partial-order sampling; unfair
)

// String is the config setting choosing s; "" for random.
func (s Scheduler) String() string {
	switch s.Kind {
	case SchedPCT:
		return fmt.Sprintf("check.pct=%d", s.N)
	case SchedFairPCT:
		return fmt.Sprintf("check.fair-pct=%d", s.N)
	case SchedProbabilistic:
		return fmt.Sprintf("check.probabilistic=%d", s.N)
	case SchedPOS:
		return "check.pos=true"
	case SchedRandom:
	}
	return ""
}

// fair says a schedule runs 10x MaxSteps and checks liveness by heat; PCT and POS are unfair, as in P.
func (s Scheduler) fair() bool { return s.Kind != SchedPCT && s.Kind != SchedPOS }

// scheduler picks the machine to run at step, of those enabled.
type scheduler interface {
	next(r *run, step int, enabled []*machine) *machine
}

// start sets up r to schedule by s; length is where PCT places its change points.
func (s Scheduler) start(r *run, length, maxSteps int) {
	r.fair = s.fair()
	switch s.Kind {
	case SchedPCT:
		r.sched = newPCT(r, s.N, length)
	case SchedFairPCT:
		r.sched = &fairPCT{newPCT(r, s.N, length), maxSteps}
	case SchedProbabilistic:
		r.sched = &probabilistic{flips: s.N}
	case SchedPOS:
		r.sched, r.sendsFirst = &pos{}, true
	case SchedRandom:
	}
}

type random struct{}

func (random) next(r *run, _ int, enabled []*machine) *machine {
	return enabled[r.rng.IntN(len(enabled))]
}

// fairPCT is PCT up to step until, then random.
type fairPCT struct {
	*pct
	until int
}

func (f *fairPCT) next(r *run, step int, enabled []*machine) *machine {
	if step < f.until {
		return f.pct.next(r, step, enabled)
	}
	return random{}.next(r, step, enabled)
}

// probabilistic keeps the machine that ran last unless every coin flip comes up tails: long runs of one machine.
type probabilistic struct {
	flips int
	last  *machine
}

func (p *probabilistic) next(r *run, step int, enabled []*machine) *machine {
	if len(enabled) < 2 || p.last == nil || !slices.Contains(enabled, p.last) || p.switches(r) {
		p.last = random{}.next(r, step, enabled)
	}
	return p.last
}

func (p *probabilistic) switches(r *run) bool {
	for range p.flips {
		if r.rng.IntN(2) == 1 {
			return false
		}
	}
	return true
}

// pos is P's partial-order sampling: machines run by priority, one not about to send first; once a send runs, it and
// every machine about to send to the same receiver are ranked again.
type pos struct {
	prio
	last *machine
}

func (p *pos) next(r *run, step int, enabled []*machine) *machine {
	if len(p.list) == 0 && p.last != nil { // as P, the machine that just ran heads a fresh order
		p.list, p.last.ranked = append(p.list, p.last), true
	}
	p.rank(r, step, enabled)
	next := p.top(step, func(m *machine) bool { return m.out.to == 0 })
	if next == nil {
		next = p.top(step, nil)
	}
	if to := next.out.to; to != 0 { // a machine about to send is parked, so enabled
		p.drop(func(m *machine) bool { return m == next || m.out.to == to })
	}
	p.last = next
	return next
}
