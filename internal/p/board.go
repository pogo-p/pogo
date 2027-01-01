package p

import (
	"context"
	"errors"
	"slices"
	"sync/atomic"
)

// board is what the race between the proof and the explicit search has settled, per goal: an invariant, or a
// failure. A goal's context ends when a trace refutes it or the proof proves it. A refutation stops the proof's
// checks of it (context.AfterFunc); a settled goal leaves the search.
type board struct {
	goals map[any]*settling
	open  *atomic.Int64 // failures not settled: while any, the explicit search hunts steps that fail
}

// failing is an obligation of no invariant (an assertion, a divisor, an unhandled event...): a step that fails
// breaks it; or a spec, which a run that ends in one of its hot states breaks (endsHot).
type failing struct {
	at   Pos
	what string
}

type settling struct {
	ctx     context.Context
	end     context.CancelCauseFunc
	done    atomic.Bool
	pending map[int]*atomic.Int64 // for a failure, per proof command, its checks there not proved yet
}

var errRefuted, errProved, errStopped = errors.New("refuted"), errors.New("proved"), errors.New("stopped")

func (b board) add(g any) *settling {
	ctx, end := context.WithCancelCause(context.Background())
	s := &settling{ctx: ctx, end: end}
	b.goals[g] = s
	return s
}

// hunt adds f, which the explicit search looks for until it is settled.
func (b board) hunt(f failing) *settling {
	b.open.Add(1)
	return b.add(f)
}

// newBoard is the board of invs, and of the failures checks prove, each with its checks per proof command.
func newBoard(invs []*Invariant, checks []check) board {
	b := board{goals: map[any]*settling{}, open: &atomic.Int64{}}
	for _, inv := range invs {
		b.add(inv)
	}
	for _, c := range checks {
		f, ok := c.goal.(failing)
		if !ok {
			continue
		}
		s := b.goals[f]
		if s == nil {
			s = b.hunt(f)
			s.pending = map[int]*atomic.Int64{}
		}
		for _, cmd := range c.in {
			if s.pending[cmd] == nil {
				s.pending[cmd] = &atomic.Int64{}
			}
			s.pending[cmd].Add(1)
		}
	}
	return b
}

// failFast has the first trace settle every goal, and nil, that of the checks without one.
func (b board) failFast() { b.add(nil) }

// quick says that one trace is enough.
func (b board) quick() bool { return b.goals[nil] != nil }

// traced says that a run breaks something, and whether that ends the search for more.
func (b board) traced() bool {
	if !b.quick() {
		return false
	}
	for g := range b.goals {
		b.settle(g, errStopped)
	}
	return true
}

// stopped says that a trace ended it all.
func (b board) stopped() bool { return b.settled(nil) }

// until is ctx until a trace ends it all.
func (b board) until(ctx context.Context) (context.Context, context.CancelFunc) {
	ctx, end := context.WithCancel(ctx)
	context.AfterFunc(b.ctx(nil), end)
	return ctx, end
}

// beaten says that err, of a search until a trace ends it all, is that of its end, and not ctx's.
func (b board) beaten(ctx context.Context, err error) bool {
	return err != nil && b.stopped() && ctx.Err() == nil
}

// ctx ends when g is settled; never for a goal not on the board.
func (b board) ctx(g any) context.Context {
	if s, ok := b.goals[g]; ok {
		return s.ctx
	}
	return context.Background()
}

// refuted says a trace breaks g.
func (b board) refuted(g any) bool { return errors.Is(context.Cause(b.ctx(g)), errRefuted) }

// settled says g is refuted, proved or given up: searching it is moot.
func (b board) settled(g any) bool { return b.ctx(g).Err() != nil }

// moot is the verdict of a check of g, settled before it ran or finished: a trace refuted g, or of something else
// ended it all, or another command proved it.
func (b board) moot(g any) Verdict {
	switch cause := context.Cause(b.ctx(g)); {
	case errors.Is(cause, errRefuted):
		return Refuted
	case errors.Is(cause, errStopped):
		return Stopped
	}
	return skipped
}

// shared says g is a failure that several proof commands check: one that proves it settles it for all.
func (b board) shared(g any) bool {
	s, ok := b.goals[g]
	return ok && len(s.pending) > 1
}

// hunting says some failure isn't settled: the explicit search looks for steps that fail.
func (b board) hunting() bool { return b.open.Load() > 0 }

func (b board) settle(g any, cause error) {
	s, ok := b.goals[g]
	if !ok || !s.done.CompareAndSwap(false, true) {
		return
	}
	if _, ok := g.(failing); ok {
		b.open.Add(-1)
	}
	s.end(cause)
}

// broken records a trace breaking g.
func (b board) broken(g any) { b.settle(g, errRefuted) }

// checked records a check of g in proof commands in proved: a failure is settled once all its checks in one
// command are (verify confirms that command sound, or checks the others after all).
func (b board) checked(g any, in []int) {
	s, ok := b.goals[g]
	if !ok {
		return
	}
	for _, cmd := range in {
		if p := s.pending[cmd]; p != nil && p.Add(-1) == 0 {
			b.settle(g, errProved)
		}
	}
}

// prove records invs proved, but those in except.
func (b board) prove(invs, except []*Invariant) {
	for _, inv := range invs {
		if !slices.Contains(except, inv) {
			b.settle(inv, errProved)
		}
	}
}

// refutedIn says which invariants a trace on b breaks.
func refutedIn(b board) func(*Invariant) bool {
	return func(inv *Invariant) bool { return b.refuted(inv) }
}
