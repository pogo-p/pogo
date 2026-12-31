package p_test

import (
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// exploreTwo explores the worlds of one machine and of two, a step deep.
var exploreTwo = p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: 5 * time.Second, Machines: 2, Depth: 1, Messages: 1,
	SearchTimeout: searchTime, Explore: 10_000}

// TestExploreAbstract: the explicit search has each initial state of an abstract type's values once, up to which values they are, null
// apart, and knows when it has them all.
func TestExploreAbstract(t *testing.T) {
	for name, c := range map[string]struct {
		vars, init string
		one, two   int // the initial states of one machine, and of two
	}{
		"none":              {"var n: bool;", "init-condition forall (m: M) :: m.n;", 1, 1},
		"one variable":      {"var a: T;", "", 2, 5},
		"two":               {"var a: T; var b: T;", "", 5, 52},
		"two types":         {"var a: T; var k: K;", "", 4, 25},
		"never null":        {"var a: T; var b: T;", "init-condition forall (m: M) :: m.a != null && m.b != null;", 2, 15},
		"two that differ":   {"var a: T; var b: T;", "init-condition forall (m: M) :: m.a != m.b;", 3, 27},
		"in a tuple":        {"var t: (x: T, y: (z: T, n: bool));", "init-condition forall (m: M) :: m.t.y.n;", 5, 52},
		"an empty set":      {"var s: set[T];", "init-condition forall (m: M, x: T) :: !(x in m.s);", 1, 1},
		"a set of null":     {"var s: set[T];", "init-condition forall (m: M, x: T) :: x in m.s ==> x == null;", 2, 4},
		"a set of a's":      {"var s: set[T]; var a: T;", "init-condition forall (m: M, x: T) :: x in m.s ==> x == m.a;", 4, 20},
		"none but null":     {"var a: T; var s: set[int];", "init-condition forall (m: M, x: T) :: m.a == x ==> x == null;\ninit-condition forall (m: M) :: sizeof(m.s) == 0;", 1, 1},
		"one value":         {"var a: T; var b: T;", "axiom forall (x: T, y: T) :: x != null && y != null ==> x == y;", 4, 16},
		"one value, tuples": {"var t: (x: T, y: T);", "axiom forall (x: T, y: T) :: x != null && y != null ==> x == y;", 4, 16},
		"one in the tuples": {"var t: (x: T, y: T);", "init-condition forall (m: M, o: M, x: T) :: x == m.t.x ==> x == o.t.y;", 2, 2},
		"at most one":       {"var a: T; var b: T;", "init-condition forall (x: T, y: T) :: x != null && y != null ==> x == y;", 4, 16},
		"at most two":       {"var a: T; var b: T;", "init-condition forall (x: T, y: T, z: T) :: x != null && y != null && z != null ==> x == y || y == z || x == z;", 5, 41},
		"at least two":      {"var a: T; var b: T;", "init-condition exists (x: T, y: T) :: x != null && y != null && x != y;", 5, 52},
		"by a function":     {"var a: T; var b: T;", "pure same(x: T, y: T): bool = x == y;\ninit-condition forall (x: T, y: T) :: x != null && y != null ==> same(x, y);", 4, 16},
		"by tuples":         {"var a: T; var b: T;", "init-condition forall (x: T, y: T) :: x != default(T) && y != null ==> (x, 1) == (y, 1);", 4, 16},
		"one, never null":   {"var a: T; var b: T;", "init-condition forall (x: T, y: T) :: x != null && y != null ==> x == y;\ninit-condition forall (m: M) :: m.a != null && m.b != null;", 1, 1},
		"one, in a set":     {"var a: T; var s: set[T];", "init-condition forall (x: T, y: T) :: x != null && y != null ==> x == y;\ninit-condition forall (m: M, x: T) :: x in m.s ==> x == m.a;", 4, 16},
		"a map keyed by it": {"var s: map[T, bool]; var a: T;", "init-condition forall (m: M, x: T) :: x in m.s ==> x == m.a && m.s[x];\ninit-condition forall (m: M) :: m.a in m.s;", 2, 5},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			src := "type T;\ntype K;\nmachine M { " + c.vars + " start state S { } }\n" + c.init + "\n"
			res := verifyRule(t, src, "forall (m: M) :: m == m", exploreTwo)
			// each machine's start entry has run or not
			if got, want := res.Search.Explored, 2*c.one+4*c.two; got != want || !res.Search.Exhausted {
				t.Errorf("%d states, want %d: %v", got, want, res.Search.Unexplored)
			}
		})
	}
}

// TestExploreAbstractPure: a pure function takes any of an abstract type's values that a state has.
func TestExploreAbstractPure(t *testing.T) {
	res := verifyRule(t, `type T;
pure good(x: T): bool;
machine M { var a: T; var n: int; start state S { entry { if (good(a)) { n = 1; } } } }
init-condition forall (m: M) :: m.n == 0;
`, "forall (m: M) :: m == m", exploreTwo)
	if res.Search.Explored < 2*2+4*5 { // the values alone give as many
		t.Errorf("%d states", res.Search.Explored)
	}
	for _, why := range res.Search.Unexplored {
		if !strings.Contains(why, "takes one model's values") {
			t.Errorf("stopped: %s", why)
		}
	}
}

// TestExploreAbstractInits: no state is left out for what a pure function's values, or the values that an abstract type has, may mend.
func TestExploreAbstractInits(t *testing.T) {
	for name, init := range map[string]string{
		"a pure function of each":    "forall (x: T) :: x == null || good(x)",
		"a pure function of some":    "exists (x: T) :: x != null && good(x)",
		"a pure function of its own": "forall (m: M, x: T) :: m.a == x ==> good(x)",
		"one value but null":         "forall (x: T, y: T) :: x != null && y != null ==> x == y",
		"two values":                 "exists (x: T, y: T) :: x != y",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			solved := program(t, `type T;
pure good(x: T): bool;
machine M { var a: T; start state S { entry { assert a == null; } } }
init-condition `+init+`;
Proof { prove default; }
`)
			for _, explore := range []int{0, 10_000} {
				res, err := solved.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: 5 * time.Second,
					Machines: 1, Depth: 1, Messages: 1, SearchTimeout: searchTime, Explore: explore})
				if err != nil {
					t.Fatal(err)
				}
				if len(res.Counterexamples) != 1 || !res.Counterexamples[0].Replayed || !res.Counterexamples[0].Broken {
					t.Errorf("explore %d: %+v, want one confirmed trace: %v", explore, res.Counterexamples, res.Search.Unexplored)
				}
			}
		})
	}
}
