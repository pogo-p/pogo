package p

import (
	"context"
	"slices"
	"testing"
)

// TestBoard: a refutation ends the invariant's context, stopping what watches it; proving settles the rest but
// those excepted; an obligation of no invariant is never settled.
func TestBoard(t *testing.T) {
	a, c, d := &Invariant{Name: "a"}, &Invariant{Name: "c"}, &Invariant{Name: "d"}
	b := newBoard([]*Invariant{a, c, d}, nil)
	stopped := make(chan string, 2)
	context.AfterFunc(b.ctx(a), func() { stopped <- "a" })
	unwatch := context.AfterFunc(b.ctx(c), func() { stopped <- "c" })
	unwatch()
	b.broken(a)
	if got := <-stopped; got != "a" {
		t.Errorf("stopped %s, want a", got)
	}
	b.prove([]*Invariant{a, c, d}, []*Invariant{c})
	if !b.refuted(a) || b.refuted(d) || b.refuted(nil) || !b.settled(d) || b.settled(c) || b.settled(nil) {
		t.Errorf("refuted a %v d %v; settled c %v d %v", b.refuted(a), b.refuted(d), b.settled(c), b.settled(d))
	}
	select {
	case got := <-stopped:
		t.Errorf("stopped %s after unwatching", got)
	default:
	}
}

// TestBoardFailFast: a trace settles all goals left, and what has none, only where one is enough.
func TestBoardFailFast(t *testing.T) {
	a, c, d := &Invariant{Name: "a"}, &Invariant{Name: "c"}, &Invariant{Name: "d"}
	f := failing{what: "assertion"}
	for _, first := range []bool{false, true} {
		b := newBoard([]*Invariant{a, c, d}, []check{{goal: f, in: []int{0}}})
		if first {
			b.failFast()
		}
		ctx, end := b.until(t.Context())
		defer end()
		b.prove([]*Invariant{d}, nil)
		b.broken(a)
		if b.stopped() || b.settled(c) || ctx.Err() != nil {
			t.Errorf("%v: stopped before the trace is there", first)
		}
		if b.traced() != first || b.stopped() != first || b.settled(c) != first || b.settled(f) != first || b.hunting() == first {
			t.Errorf("%v: stopped %v, settled c %v f %v, hunting %v", first, b.stopped(), b.settled(c), b.settled(f), b.hunting())
		}
		if !first {
			continue
		}
		<-ctx.Done()
		if got := []Verdict{b.moot(a), b.moot(c), b.moot(d), b.moot(f), b.moot(nil)}; !slices.Equal(got, []Verdict{Refuted, Stopped, skipped, Stopped, Stopped}) {
			t.Errorf("verdicts %v", got)
		}
	}
}

// TestBoardFailures: a failure is settled once every check of it in one command is proved, or by a trace; the
// search hunts while any is open.
func TestBoardFailures(t *testing.T) {
	f, g := failing{what: "assertion"}, failing{what: "the divisor isn't zero"}
	b := newBoard(nil, []check{{goal: f, in: []int{0, 1}}, {goal: f, in: []int{0}}, {goal: f, in: []int{1}},
		{goal: f, in: []int{1}}, {goal: g, in: []int{0}}})
	if !b.shared(f) || b.shared(g) || b.shared(nil) {
		t.Errorf("shared f %v g %v nil %v", b.shared(f), b.shared(g), b.shared(nil))
	}
	b.checked(f, []int{0, 1})
	if b.settled(f) || !b.hunting() {
		t.Fatal("f settled after one of its two checks")
	}
	b.checked(f, []int{0})
	b.broken(g)
	b.broken(g)
	if !b.settled(f) || b.refuted(f) || !b.refuted(g) || b.hunting() {
		t.Errorf("settled f %v, refuted f %v g %v, hunting %v", b.settled(f), b.refuted(f), b.refuted(g), b.hunting())
	}
}
