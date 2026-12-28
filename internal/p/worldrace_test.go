package p

import "testing"

// TestWorldRace: a world stops once smaller worlds have a trace for its every target, not for some, and not for one
// of its own size, whichever was first.
func TestWorldRace(t *testing.T) {
	trace := func(what string, machines int) []Counterexample {
		return []Counterexample{{What: what, Machines: machines}}
	}
	key := func(what string) string { return Counterexample{What: what}.key() }
	race := worldRace{traced: map[string]int{}}
	add := func(n int, targets ...string) (*searching, func() bool) {
		w := &searching{n: n, targets: targets}
		ctx := race.start(t.Context(), w)
		return w, func() bool { return ctx.Err() != nil }
	}
	_, both := add(3, key("a"), key("b"))
	_, one := add(3, key("a"))
	_, same := add(2, key("a"))
	_, none := add(3)
	for _, s := range []struct {
		found           []Counterexample
		both, one, same bool
	}{
		{trace("a", 3), false, false, false},
		{trace("a", 2), false, true, false},
		{trace("b", 3), false, true, false},
		{trace("b", 1), true, true, false},
		{trace("a", 1), true, true, true},
	} {
		race.found(s.found)
		if both() != s.both || one() != s.one || same() != s.same || none() {
			t.Errorf("after %s in %d machines: stopped %v, %v, %v, %v; want %v, %v, %v, false", s.found[0].What,
				s.found[0].Machines, both(), one(), same(), none(), s.both, s.one, s.same)
		}
	}
	if w, late := add(3, key("a")); !late() || !race.beaten(w) {
		t.Error("a world beaten before it starts isn't stopped")
	}
}
