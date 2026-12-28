package p_test

import (
	"fmt"
	"os"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// loopProgs run loops and recursion a known number of times; got is the program's assertion, pass whether it holds.
var loopProgs = []struct {
	name, src string
	dequeues  int // events handled before the assertion fails, when it fails
}{
	{"while", `
machine M {
    var i: int; var n: int;
    start state A { entry { while (i < 7) { i = i + 1; n = n + 1; } assert i == 7 && n == WANT, "seven"; } }
}`, 0},
	{"nested", `
machine M {
    var total: int; var skipped: int;
    start state A {
        entry {
            var i: int; var j: int;
            while (i < 3) {
                j = 0;
                while (true) {
                    if (j >= 4) { break; }
                    j = j + 1;
                    if (j == 2) { skipped = skipped + 1; continue; }
                    total = total + 1;
                }
                i = i + 1;
            }
            assert total == WANT && skipped == 3, "nine and three";
        }
    }
}`, 0},
	{"recursion", `
machine M {
    var calls: int;
    start state A { entry { assert fact(5) == 120 && sum(10) == 55 && calls == WANT, "calls"; } }
    fun fact(n: int): int { calls = calls + 1; if (n <= 1) { return 1; } return n * fact(n - 1); }
    fun sum(n: int): int { calls = calls + 1; if (n == 0) { return 0; } return n + sum(n - 1); }
}`, 0},
	{"foreach", `
machine M {
    var visits: int;
    start state A {
        entry {
            var s: set[int]; var m: map[int, int]; var q: seq[int]; var x: int; var k: int;
            s += (1); s += (2); s += (3); s += (4);
            m[10] = 1; m[20] = 2; m[30] = 3;
            q += (0, 5); q += (1, 5); q += (2, 5); q += (3, 5); q += (4, 5);
            foreach (x in s) { visits = visits + 1; }
            foreach (k in keys(m)) { visits = visits + 10; }
            foreach (x in q) { visits = visits + 100; }
            assert visits == WANT, "visits";
        }
    }
}`, 0},
	{"self-sends", `
event eTick;
machine M {
    var count: int;
    start state A {
        entry { send this, eTick; }
        on eTick do { count = count + 1; assert count < WANT, "count"; if (count < 9) { send this, eTick; } }
    }
}`, 5},
	{"send loop", `
event e;
machine M {
    var got: int;
    start state A {
        entry { var i: int; while (i < 3) { send this, e; i = i + 1; } }
        on e do { got = got + 1; assert got < WANT, "got"; }
    }
}`, 3},
}

// TestLoopCounts: the checker runs loops, recursion and event loops exactly as often as the program says: with
// the counted value asserted it passes, and off by one it fails, after exactly the expected events.
func TestLoopCounts(t *testing.T) {
	counts := map[string]int{"while": 7, "nested": 9, "recursion": 16, "foreach": 534, "self-sends": 9, "send loop": 9}
	for _, tc := range loopProgs {
		t.Run(tc.name, func(t *testing.T) {
			for _, want := range []int{counts[tc.name], counts[tc.name] - 1} {
				w := want
				if tc.dequeues > 0 {
					w = tc.dequeues // count < 5 fails on the 5th tick; got < 3 on the 3rd event
					if want != counts[tc.name] {
						w = 100 // never fails
					}
				}
				prog, err := parse(t, strings.ReplaceAll(tc.src, "WANT", strconv.Itoa(w))+"\ntest t [main=M]: { M };\n")
				if err != nil {
					t.Fatal(err)
				}
				r := prog.Check(t.Context(), prog.Test("t"), p.Options{Schedules: 5, MaxSteps: 1000, Workers: 1})
				fails := (tc.dequeues == 0) == (want != counts[tc.name])
				switch {
				case fails && r.Bug == nil:
					t.Errorf("WANT=%d: no bug, want one", w)
				case !fails && r.Bug != nil:
					t.Errorf("WANT=%d: %s", w, r.Bug.Msg)
				case fails && tc.dequeues > 0:
					if n := dequeues(r.Bug.Trace); n != tc.dequeues {
						t.Errorf("WANT=%d: failed after %d events, want %d:\n%s", w, n, tc.dequeues,
							strings.Join(r.Bug.Trace, "\n"))
					}
				}
			}
		})
	}
}

func dequeues(trace []string) int {
	n := 0
	for _, l := range trace {
		if strings.Contains(l, " dequeues ") {
			n++
		}
	}
	return n
}

// TestLoopTraceSteps: the verifier's search traces an event loop to the step that breaks the invariant: entry and
// five ticks for count < 5, entry and three events for got < 3.
func TestLoopTraceSteps(t *testing.T) {
	for _, tc := range []struct {
		name, src string
		steps     int
	}{
		{"self-sends", `
event eTick;
machine M {
    var count: int;
    start state A {
        entry { send this, eTick; }
        on eTick do { count = count + 1; if (count < 9) { send this, eTick; } }
    }
}
init-condition forall (m: M) :: m.count == 0;
Theorem T { invariant small: forall (m: M) :: m.count < 5; }
Proof { prove T; }`, 6},
		{"send loop", `
event e;
machine M {
    var got: int;
    start state A {
        entry { var i: int; while (i < 3) { send this, e; i = i + 1; } }
        on e do { got = got + 1; }
    }
}
init-condition forall (m: M) :: m.got == 0;
Theorem T { invariant few: forall (m: M) :: m.got < 3; }
Proof { prove T; }`, 4},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c := oneTrace(t, tc.src, p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 7,
				Messages: 3, SearchTimeout: searchTime, Explore: 10000})
			if c != nil && (c.Induction != "" || !c.Broken || len(c.Steps)-1 != tc.steps) {
				t.Errorf("counterexample after %d steps (%+v), want a trace of %d", len(c.Steps)-1, c, tc.steps)
			}
		})
	}
}

// TestVerifyModelChecked: an assertion after a loop isn't proved (verify havocs loops), but the explicit search
// checks it in every reachable state; nothing short of that counts.
func TestVerifyModelChecked(t *testing.T) {
	const loop = `machine M {
    var i: int;
    start state A {
        entry { while (i < 7) { i = i + 1; } assert i == 7, "seven"; }
    }
}
`
	o := p.VerifyOptions{Workers: 2, Timeout: 2 * time.Second, Machines: 2, Depth: 3, SearchTimeout: searchTime,
		Explore: 1000}
	for _, tc := range []struct {
		name, src string
		o         func(*p.VerifyOptions)
		checked   bool
		why       string // what Unexplored mentions, or the counterexample's What
	}{
		{name: "loop", src: loop + "init-condition forall (m: M) :: m.i == 0;\n", checked: true},
		{name: "any start", src: loop + "init-condition forall (m: M) :: m.i <= 0;\n", why: "initial states"},
		{name: "state limit", src: loop + "init-condition forall (m: M) :: m.i == 0;\n",
			o: func(o *p.VerifyOptions) { o.Explore = 1 }, why: "states"},
		{name: "off by one", src: strings.Replace(loop, "i == 7", "i == 6", 1) + "init-condition forall (m: M) :: m.i == 0;\n",
			why: "assertion"},
		{name: "unhandled", src: `event e;
machine M {
    var i: int;
    start state A {
        entry { while (i < 7) { i = i + 1; } send this, e; }
    }
}
init-condition forall (m: M) :: m.i == 0;
`, why: "M never receives e in A"},
		{name: "initial set", src: `machine M {
    var s: set[int];
    start state A { entry { assert sizeof(s) < 2; } }
}
init-condition forall (m: M, x: int) :: x in m.s ==> (x == 1 || x == 2);
`, why: "assertion"},
		// quantified init conditions over nested sets: refined, the search still enumerates every initial state
		{name: "nested sets", src: nestedSets(3), o: oneMachine, checked: true},
		{name: "nested sets, off by one", src: nestedSets(2), o: oneMachine, why: "assertion"},
		{name: "keys a range", src: `machine M {
    var s: map[int, int];
    start state A { entry { assert sizeof(s) == 4 && s[4] == 0; } }
}
init-condition forall (a: M, i: int) :: (i in a.s) == (1 <= i && i <= 4) && (i in a.s ==> a.s[i] == 0);
`, o: oneMachine, checked: true},
		{name: "set in a tuple", src: tupleSet(2), checked: true},
		{name: "set in a tuple, off by one", src: tupleSet(1), why: "assertion"},
		// each table of a pure without a body is another initial state: lim() = 8 breaks the assert
		{name: "pure", src: `pure lim(): int;
axiom lim() >= 7;
machine M {
    var i: int;
    start state A { entry { while (i < lim()) { i = i + 1; } assert i == 7; } }
}
init-condition forall (m: M) :: m.i == 0;
`, why: "assertion"},
		{name: "pure of a set", src: `pure lim(): set[int];
axiom 7 in lim();
machine M {
    var i: int;
    start state A { entry { while (!(i in lim())) { i = i + 1; } assert i == 7; } }
}
init-condition forall (m: M) :: m.i == 0;
`, why: "pure function"},
		{name: "creates", src: `machine N { start state A {} }
machine M {
    var i: int;
    start state A {
        entry { while (i < 7) { i = i + 1; } new N(); assert i == 7; }
    }
}
init-condition forall (m: M) :: m.i == 0;
`, why: "creates"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			prog, err := parse(t, tc.src+"Proof { prove default; }\n")
			if err != nil {
				t.Fatal(err)
			}
			o := o
			if tc.o != nil {
				tc.o(&o)
			}
			res, err := prog.Verify(t.Context(), o)
			if err != nil {
				t.Fatal(err)
			}
			if res.OK() || res.Exhausted != tc.checked {
				t.Fatalf("ok %v, model-checked %v: want %v; search %+v, counterexamples %+v", res.OK(), res.Exhausted,
					tc.checked, res.Search, res.Counterexamples)
			}
			var got []string
			for _, c := range res.Counterexamples {
				got = append(got, c.What)
			}
			got = append(got, res.Search.Unexplored...)
			if tc.why != "" && !slices.ContainsFunc(got, func(s string) bool { return strings.Contains(s, tc.why) }) {
				t.Errorf("got %q, want one mentioning %q", got, tc.why)
			}
		})
	}
}

func oneMachine(o *p.VerifyOptions) { o.Machines = 1 }

// nestedSets starts with sets nested in maps over ints and machines, of up to two elements; it asserts fewer than lim.
func nestedSets(lim int) string {
	return fmt.Sprintf(`machine M {
    var m: map[int, set[int]];
    var v: map[machine, set[int]];
    start state A {
        entry { assert !(1 in m) || sizeof(m[1]) < %[1]d; assert !(this in v) || sizeof(v[this]) < %[1]d; }
    }
}
init-condition forall (a: M, k: int) :: k in a.m ==> k == 1;
init-condition forall (a: M, x: int) :: (1 in a.m) ==> (x in a.m[1] ==> (x == 1 || x == 2));
init-condition forall (a: M, b: machine, x: int) :: (b in a.v) ==> (x in a.v[b] ==> (x == 1 || x == 2));
`, lim)
}

// tupleSet starts with a set nested in a tuple, of up to two elements; it asserts at most lim.
func tupleSet(lim int) string {
	return fmt.Sprintf(`machine M {
    var t: (s: set[int], n: int);
    start state A { entry { assert sizeof(t.s) <= %d; } }
}
init-condition forall (a: M) :: a.t.n == 0;
init-condition forall (a: M, x: int) :: x in a.t.s ==> (x == 1 || x == 2);
`, lim)
}

// TestVerifyLoopsProved: a proof encodes a loop's first iterations and recursion's first calls exactly, so what they
// compute is proved, and one off is refuted; locals start at their defaults, as in P.
func TestVerifyLoopsProved(t *testing.T) {
	for _, tc := range []struct{ name, body string }{
		{"while", "var i: int; var n: int; while (i < 7) { i = i + 1; n = n + 2; } assert n == WANT;"},
		{"nested", `var i: int; var j: int; var n: int;
            while (i < 3) { j = 0; while (true) { if (j >= 4) { break; } j = j + 1; if (j == 2) { continue; } n = n + 1; } i = i + 1; }
            assert n == WANT;`},
		{"recursion", "assert fact(5) + calls * 1000 == WANT;"},
		{"set", "var s: set[int]; var x: int; var n: int; s += (1); s += (2); s += (3); foreach (x in s) { n = n + x; } assert n == WANT;"},
		{"map", "var m: map[int, int]; var k: int; var n: int; m[1] = 10; m[2] = 20; foreach (k in keys(m)) { n = n + m[k]; } assert n == WANT;"},
		{"seq", "var q: seq[int]; var x: int; var n: int; q += (0, 4); q += (1, 5); foreach (x in q) { n = n + x; } assert n == WANT;"},
	} {
		want := map[string]int{"while": 14, "nested": 9, "recursion": 5120, "set": 6, "map": 30, "seq": 9}[tc.name]
		for _, off := range []int{0, 1} {
			src := fmt.Sprintf(`machine M {
    var calls: int;
    start state A { entry { calls = 0; %s } }
    fun fact(n: int): int { calls = calls + 1; if (n <= 1) { return 1; } return n * fact(n - 1); }
}
Proof { prove default; }
`, strings.ReplaceAll(tc.body, "WANT", strconv.Itoa(want+off)))
			prog, err := parse(t, src)
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 10 * time.Second, Machines: 1, Depth: 2,
				SearchTimeout: searchTime, Explore: 1000, Unroll: 8})
			if err != nil {
				t.Fatal(err)
			}
			if ok := res.OK(); ok != (off == 0) || off == 1 && len(res.Counterexamples) == 0 {
				t.Errorf("%s, want %d: ok %v, counterexamples %d, failures %+v", tc.name, want+off, ok, len(res.Counterexamples), res.Failures())
			}
		}
	}
}

// TestUnrollBudget: a step whose obligations would send more queries than verify.unroll-budget unrolls its loops
// fewer times, and says so; without a budget it doesn't.
func TestUnrollBudget(t *testing.T) {
	src, err := os.ReadFile("../../testdata/pogo/repros/nested-loops.p")
	if err != nil {
		t.Fatal(err)
	}
	prog, err := parse(t, string(src))
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct {
		budget int
		want   string
	}{
		{0, ""},
		{1, "loops unrolled 1 time, not 8: at 8 its 110 MB of queries pass verify.unroll-budget 1 (MB)"},
	} {
		lowered, err := p.Lowered(prog, 8, c.budget)
		if err != nil {
			t.Fatal(err)
		}
		if got := lowered["Tester.Start on eGo"]; got != c.want || len(lowered) > 1 {
			t.Errorf("budget %d: %v, want %q", c.budget, lowered, c.want)
		}
	}
}

// TestNestedUnrollBudget: three loops deep (the repro), the innermost is cut at its havoc once the copies pass
// (Unroll+1)^2, so its scripts shrink; two deep still run exactly (TestVerifyNestedUnroll).
func TestNestedUnrollBudget(t *testing.T) {
	src, err := os.ReadFile("../../testdata/pogo/repros/nested-loops.p")
	if err != nil {
		t.Fatal(err)
	}
	prog, err := parse(t, string(src))
	if err != nil {
		t.Fatal(err)
	}
	whole, _, err := p.Scripts(prog, 8)
	if err != nil {
		t.Fatal(err)
	}
	size := 0
	for _, s := range whole {
		for _, c := range s {
			size += len(c)
		}
	}
	t.Logf("%d MB in %d scripts", size>>20, len(whole))
	if size > 200<<20 {
		t.Errorf("three deep: %d MB of scripts, want the innermost loop cut", size>>20)
	}
}
