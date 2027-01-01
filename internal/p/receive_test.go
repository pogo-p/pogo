package p_test

import (
	"fmt"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// most is past every n of receiveCases.
const most = 9

// receiveCases are states of a machine that waits, and the values that its n, first 0, can have. wait is a function that
// waits for the eGo it sends.
var receiveCases = []struct {
	name, states string
	want         []int
	explicit     bool // the solver's traces of it aren't replayed: a loop is taken as its invariants say, a halt ends the replay
}{
	{name: "a local", want: []int{0, 3},
		states: `start state S { entry { var k: int; k = 3; send this, eGo; receive { case eGo: { } } n = k; } }`},
	{name: "a payload", want: []int{0, 4},
		states: `start state S { entry { send this, eNum, 4; receive { case eNum: (x: int) { n = x; } } } }`},
	{name: "the first sent", want: []int{0, 1, 5},
		states: `start state S { entry { send this, eGo; send this, eNum, 4;
			receive { case eNum: (x: int) { n = x; } case eGo: { n = 1; } }
			receive { case eNum: (x: int) { n = n + x; } case eGo: { n = n + 2; } } } }`},
	{name: "either case", want: []int{0, 1, 4, 5, 6},
		states: `start state S { entry { if ($) { send this, eGo; send this, eNum, 4; } else { send this, eNum, 4; send this, eGo; }
			receive { case eNum: (x: int) { n = x; } case eGo: { n = 1; } }
			receive { case eNum: (x: int) { n = n + x; } case eGo: { n = n + 2; } } } }`},
	{name: "a message that it doesn't wait for", want: []int{0, 4, 5},
		states: `start state S { entry { send this, eGo; send this, eNum, 4; receive { case eNum: (x: int) { n = x; } } } on eGo do { n = n + 1; } }`},
	{name: "two alike", want: []int{0, 1},
		states: `start state S { entry { wait(); wait(); n = 1; } }`},
	{name: "a choice read after", want: []int{0, 5, 6, 7},
		states: `start state S { entry { var k: int; k = choose(3); wait(); n = 5 + k; } }`},
	{name: "a choice of the caller, read after two", want: []int{0, 1, 5, 6},
		states: `start state S { entry { var k: int; k = choose(2); wait(); n = 1; wait(); n = 5 + k; } }`},
	{name: "a choice written over", want: []int{0, 1},
		states: `start state S { entry { var k: int; k = choose(3); wait(); k = 1; n = k; } }`},
	{name: "a choice after", want: []int{0, 1, 2},
		states: `start state S { entry { wait(); n = choose(3); } }`},
	{name: "a result", want: []int{0, 6},
		states: `start state S { entry { n = 2 + get(); } } fun get(): int { var r: int; send this, eNum, 4; receive { case eNum: (x: int) { r = x; } } return r; }`},
	{name: "a result that replaces a local", want: []int{0, 5},
		states: `start state S { entry { var r: int; r = choose(3); r = one(r); n = 4 + r; } } fun one(x: int): int { wait(); return 1; }`},
	{name: "a loop", want: []int{0, 2, 4}, explicit: true,
		states: `start state S { entry { var i: int; while (i < 2) { i = i + 1; wait(); n = n + 2; } } }`},
	{name: "a foreach", want: []int{0, 1, 3}, explicit: true,
		states: `start state S { entry { var xs: seq[int]; var i: int; xs += (0, 1); xs += (1, 2); foreach (i in xs) { wait(); n = n + i; } } }`},
	{name: "a foreach over equal values", want: []int{0, 2, 4, 6}, explicit: true,
		states: `start state S { entry { var m: map[int, int]; var i: int; m[1] = 2; m[2] = 2; m[3] = 2; foreach (i in values(m)) { wait(); n = n + i; } } }`},
	{name: "a foreach that it leaves", want: []int{0, 1, 8}, explicit: true,
		states: `start state S { entry { var xs: seq[int]; var i: int; xs += (0, 1); xs += (1, 2);
			foreach (i in xs) { send this, eGo; receive { case eGo: { n = i; break; } } } wait(); n = 8; } }`},
	{name: "recursion", want: []int{0, 1, 2}, explicit: true,
		states: `start state S { entry { down(2); } } fun down(k: int) { if (k > 0) { down(k - 1); wait(); n = n + 1; } }`},
	{name: "an exit", want: []int{0, 1, 2},
		states: `start state S { entry { goto T; } exit { wait(); n = 1; } } state T { entry { n = n + 1; } }`},
	{name: "a transition's function", want: []int{0, 4, 7},
		states: `start state S { entry { send this, eNum, 4; } on eNum goto T with (x: int) { wait(); n = x; } } state T { entry (x: int) { n = 3 + x; } }`},
	{name: "an exit, then a transition's function", want: []int{0, 1, 5, 8},
		states: `start state S { entry { send this, eNum, 4; } exit { wait(); n = 1; } on eNum goto T with (x: int) { wait(); n = n + x; } }
			state T { entry (x: int) { n = 4 + x; } }`},
	{name: "a goto in a case", want: []int{0, 7},
		states: `start state S { entry { send this, eGo; receive { case eGo: { goto T; } } n = 1; } } state T { entry { n = 7; } }`},
	{name: "a raise in a case", want: []int{0, 3},
		states: `start state S { entry { send this, eGo; receive { case eGo: { raise eNum, 3; } } n = 1; } on eNum do (x: int) { n = x; } }`},
	{name: "a halt in a case", want: []int{0, 2}, explicit: true,
		states: `start state S { entry { send this, eGo; receive { case eGo: { n = 2; raise halt; } } n = 1; } }`},
	{name: "a halt that it waits for", want: []int{0, 2},
		states: `start state S { entry { send this, halt; receive { case halt: { n = 2; } } } }`},
	{name: "nothing comes", want: []int{0},
		states: `start state S { entry { send this, eNum, 4; receive { case eGo: { n = 1; } } n = 2; } }`},
}

// TestVerifyReceives: a machine goes on from a receive with what it had, wherever it waits. Both searches find every value
// that its n then has, the interpreter takes the steps of each trace, and the explicit search says that there is no other.
func TestVerifyReceives(t *testing.T) {
	t.Parallel()
	for _, tc := range receiveCases {
		var src strings.Builder
		fmt.Fprintf(&src, "event eGo; event eNum: int;\nmachine M { var n: int; %s\n  fun wait() { send this, eGo; receive { case eGo: { } } } }\n", tc.states)
		src.WriteString("init-condition forall (m: M) :: m.n == 0;\nTheorem T {\n")
		for v := range most {
			fmt.Fprintf(&src, "  invariant not%d: forall (m: M) :: m.n != %d;\n", v, v)
		}
		src.WriteString("}\nProof { prove T; }\n")
		for _, o := range []p.VerifyOptions{{Explore: 10000}, {Depth: 7}} {
			explicit := o.Explore > 0
			if tc.explicit && !explicit {
				continue
			}
			t.Run(fmt.Sprintf("%s, explicit %t", tc.name, explicit), func(t *testing.T) {
				t.Parallel()
				prog, err := parse(t, src.String())
				if err != nil {
					t.Fatal(err)
				}
				o.Strategy, o.Workers, o.Machines, o.Messages, o.SearchTimeout, o.Timeout = p.StrategySearch, 2, 1, 1, searchTime, 5*time.Second
				res, err := prog.Verify(t.Context(), o)
				if err != nil {
					t.Fatal(err)
				}
				var got []int
				for _, c := range res.Counterexamples {
					var v int
					if _, err := fmt.Sscanf(c.What, "invariant T_not%d", &v); err != nil || !c.Broken || !c.Replayed || c.Explicit != explicit {
						t.Errorf("%+v", c)
					}
					got = append(got, v)
				}
				if slices.Sort(got); !slices.Equal(got, tc.want) {
					t.Errorf("n is one of %v, want %v", got, tc.want)
				}
				if explicit && len(res.Search.Unexplored) > 0 {
					t.Errorf("unexplored: %q", res.Search.Unexplored)
				}
			})
		}
	}
}

// TestVerifyReceiveStates: machines in a receive that differ only in what they won't read again count as one state.
func TestVerifyReceiveStates(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		entry string
		want  int
	}{
		{"k = choose(50); n = k; n = 0; wait(); n = k;", 101},
		{"k = choose(50); n = k; n = 0; wait(); k = 0; n = k;", 3},
		{"while (i < 3) { i = i + 1; k = wait(); } n = 0;", 5}, // a call's last result
	} {
		prog, err := parse(t, `event eGo; machine M { var n: int; start state S { entry { var k: int; var i: int; `+tc.entry+` } }
  fun wait(): int { send this, eGo; receive { case eGo: { } } return choose(50); } }
init-condition forall (m: M) :: m.n == 0;
Theorem T { invariant low: forall (m: M) :: m.n <= 50; }
Proof { prove T; }`)
		if err != nil {
			t.Fatal(err)
		}
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 1, Machines: 1, Messages: 1, SearchTimeout: searchTime, Explore: 10000})
		if err != nil {
			t.Fatal(err)
		}
		if !res.Search.Exhausted || res.Search.Explored != tc.want {
			t.Errorf("%s: %+v, want %d states", tc.entry, res.Search, tc.want)
		}
	}
}

// TestVerifyReceiveSymmetry: two machines in a receive are renamed with the names they keep there, and only then are one state.
func TestVerifyReceiveSymmetry(t *testing.T) {
	t.Parallel()
	var states [2]int
	for k, mode := range []p.SymmetryMode{p.SymmetryOff, p.SymmetryOn} {
		prog, err := parse(t, `event eGo; machine W { var peer: machine; var met: machine;
  start state S { entry { var k: machine; k = peer; if ($) { k = this; } send this, eGo; receive { case eGo: { } } met = k; } } }
init-condition forall (w: W) :: w.met == null && w.peer is W && (w.peer != w || forall (v: W) :: v == w);
Theorem T {
  invariant own: forall (a: W, b: W) :: a != b ==> !(a.met == a && b.met == b);
  invariant one: forall (a: W, b: W) :: a != b ==> !(a.met == a && b.met == a);
  invariant each: forall (a: W, b: W) :: a != b ==> !(a.met == b && b.met == a);
  invariant some: forall (w: W) :: w.met is W || w.met == null;
}
Proof { prove T; }`)
		if err != nil {
			t.Fatal(err)
		}
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 1, Machines: 2, Messages: 1, SearchTimeout: searchTime,
			Explore: 10000, Symmetry: mode})
		if err != nil {
			t.Fatal(err)
		}
		if len(res.Counterexamples) != 3 || len(res.Search.Unexplored) > 0 {
			t.Errorf("symmetry %d: %d traces, want 3; %+v", mode, len(res.Counterexamples), res.Search)
		}
		states[k] = res.Search.Explored
	}
	// each is before, in or after the receive, there with either name: 5 * 5, or 15 up to renaming, and 3 alone. A machine with its
	// own name and one with the other's look alike to the order renaming goes by, so two pairs may stay apart, as workers reach them.
	if states[0] != 28 || states[1] < 18 || states[1] > 20 {
		t.Errorf("%d states, %d up to renaming, want 28 and 18 to 20", states[0], states[1])
	}
}
