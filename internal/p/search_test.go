package p_test

import (
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// searchTime is enough for a slow machine. A search that finds what its test wants ends long before.
const searchTime = time.Minute

// TestVerifySearch: what isn't proved comes with a counterexample: a trace from the initial states, or a step that
// breaks the induction.
func TestVerifySearch(t *testing.T) {
	for _, c := range []struct {
		name, dir, file, old, new string
		machines, depth           int
		what, induction           string // the counterexample wanted; induction "" for a trace
		steps                     int
		shows                     string // in its last state, or witnesses
	}{
		{"DieHard solved", "pogo/search", "DieHard.p", "", "", 1, 7,
			"invariant NotSolved_big_not_4", "", 7, "big = 4"},
		{"unsent votes", "pogo/tutorial/5_Consensus", "", "", "", 1, 0,
			"invariant quorum_votes_one_vote_per_node", "", 0, "never sent"},
		{"two owners at the start", "pogo/tutorial/7_ShardedKV", "", "", "", 2, 0,
			"invariant Safety_unique_owner", "", 0, "n2 = Node(2)"},
		{"lock kept on grant", "pogo/tutorial/6_DistributedLock", "PSrc/System.p", "held = false;", "", 1, 1,
			"invariant safety_no_lock_while_transfer", "Node.Act on eGrant", 1, "held = true"},
		{"commit before all prepared", "pogo/tla", "TwoPhase.p", "if (prepared == rms()) {", "if ($) {", 3, 4,
			"invariant Inv_tm_committed", "", 4, "TMCommitted"},
		// cvc5 gives the sent set with let bindings (one payload sent twice): the trace must still show the sends
		{"distance not counted", "pogo/tla", "SpanTree.p", "Reach(p.d + 1, p.from);", "Reach(p.d, p.from);", 2, 4,
			"invariant Tree_mom_closer", "", 4, "sends eDist"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			prog := mutated(t, c.dir, c.file, c.old, c.new)
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 2 * time.Second,
				Machines: c.machines, Depth: c.depth, Messages: 1, SearchTimeout: 90 * time.Second})
			if err != nil {
				t.Fatal(err)
			}
			i := slices.IndexFunc(res.Counterexamples, func(x p.Counterexample) bool { return x.What == c.what && x.Induction == c.induction })
			if i < 0 {
				t.Fatalf("no counterexample for %s (induction %q): %+v; search %+v", c.what, c.induction, res.Counterexamples, res.Search)
			}
			x := res.Counterexamples[i]
			for _, y := range res.Counterexamples {
				if !y.Replayed {
					t.Errorf("%s (induction %q) not replayed: %s", y.What, y.Induction, y.Unplayed)
				} else if !y.Broken {
					t.Errorf("%s (induction %q) replayed, but not broken in its last state: %s", y.What, y.Induction, y.Unbroken)
				}
			}
			if len(x.Steps)-1 != c.steps {
				t.Errorf("%d steps, want %d", len(x.Steps)-1, c.steps)
			}
			var text []string
			text = append(text, x.Witness...)
			for _, st := range x.Steps {
				text = append(text, st.State...)
				for _, m := range st.Sends {
					text = append(text, "sends "+m)
				}
			}
			if !strings.Contains(strings.Join(text, "\n"), c.shows) {
				t.Errorf("no %q in %q", c.shows, text)
			}
		})
	}
}

// TestVerifySearchUntraced: an invariant only two machines break, searched in worlds of one, has no counterexample;
// the search names it rather than staying silent.
func TestVerifySearchUntraced(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "untraced.p", Text: `
machine M {
    var x: int;
    start state A { entry { x = x + 1; } }
}
init-condition forall (m: M) :: m.x == 0;
Theorem T { invariant same: forall (a: M, b: M) :: a.x == b.x; }
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 2,
		Messages: 1, SearchTimeout: searchTime})
	if err != nil {
		t.Fatal(err)
	}
	if res.OK() || len(res.Counterexamples) > 0 || !slices.Equal(res.Search.Untraced, []string{"invariant T_same"}) {
		t.Errorf("verified %v, counterexamples %+v, untraced %q", res.OK(), res.Counterexamples, res.Search.Untraced)
	}
}

// TestVerifySearchNestedWitness: a forall under the outer forall's ==> gets a witness too (here an unsent label), so the
// report names it and the interpreter can evaluate the invariant at the trace's end.
func TestVerifySearchNestedWitness(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "nested.p", Text: `
event e: int;
machine M { start state A { } }
Theorem T { invariant none_to_me: forall (m: M) :: m is A ==> forall (l: e) :: !(l targets m); }
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 1,
		Messages: 1, SearchTimeout: searchTime})
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Counterexamples) == 0 {
		t.Fatalf("no counterexample: %+v", res.Search)
	}
	c := res.Counterexamples[0]
	if len(c.Witness) != 2 || !strings.Contains(c.Witness[1], "never sent") || !c.Broken {
		t.Errorf("witnesses %q, broken %v (%s)", c.Witness, c.Broken, c.Unbroken)
	}
}

// TestVerifyGotoIsAnEvent: to a proof, as in P, a goto on its way is an event of no kind. The interpreter doesn't range over those,
// so it leaves the rules that one could decide to the solver, whose traces name it.
func TestVerifyGotoIsAnEvent(t *testing.T) {
	for _, tc := range []struct {
		rule   string
		ranges bool // the explicit search evaluates it
		trace  bool
	}{
		{"forall (e: event) :: inflight e ==> e is eA", false, true},
		{"forall (e: event, f: event) :: inflight e && inflight f ==> e == f", false, true},
		{"forall (m: M) :: m.n == 1 || exists (e: event) :: inflight e && e targets m", false, false},
		{"forall (e: event) :: inflight e && !(e is eA) ==> e is eB", false, true},
		{"forall (e: event) :: inflight e ==> !(e is eB)", true, false},
		{"forall (e: event, m: M) :: inflight e && e targets m && (e is eA || e is eB) ==> m is S", true, false},
		{"forall (e: event) :: inflight e ==> forall (m: M) :: e is eA && e targets m ==> m is S", true, false},
		{"forall (m: M) :: m.n == 0 || exists (e: event) :: sent e && e is eA && e targets m", true, false},
		{"forall (e: event) :: inflight e ==> !(e is eA)", true, true},
	} {
		t.Run(tc.rule, func(t *testing.T) {
			t.Parallel()
			prog, err := parse(t, `event eA; event eB;
machine M { var n: int; start state S { entry { send this, eA; n = 1; } on eA do {} ignore eB; } }
init-condition forall (m: M) :: m.n == 0;
invariant rule: `+tc.rule+";\nProof { prove rule; }\n")
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 2, Depth: 2,
				Messages: 1, SearchTimeout: searchTime, Explore: 1000, Strategy: p.StrategySearch})
			if err != nil {
				t.Fatal(err)
			}
			left := slices.ContainsFunc(res.Search.Unexplored, func(u string) bool { return strings.Contains(u, " may be a goto on its way") })
			if left == tc.ranges || left && res.Exhausted {
				t.Errorf("left to the solver: %v, model-checked %v, want %v; %+v", left, res.Exhausted, !tc.ranges, res.Search)
			}
			if traced := len(res.Counterexamples) > 0; traced != tc.trace || traced && !res.Counterexamples[0].Broken {
				t.Errorf("want a trace: %v; %+v", tc.trace, res.Counterexamples)
			}
		})
	}
}

// TestVerifyEventDecides: where a sent event settles what is said about any event, no goto matters, and the explicit search goes on.
func TestVerifyEventDecides(t *testing.T) {
	c := oneTrace(t, `event eA;
machine M {
    var n: int;
    start state S {
        entry { send this, eA; }
        on eA do { assert exists (e: event) :: sent e && e targets this; n = n + 1; if (n < 9) { send this, eA; } }
    }
}
init-condition forall (m: M) :: m.n == 0;
invariant few: forall (m: M) :: m.n < 8;
Proof { prove few; }
`, p.VerifyOptions{Workers: 2, Timeout: 2 * time.Second, Machines: 1, Depth: 1, Messages: 1, SearchTimeout: searchTime, Explore: 1000})
	if c != nil && !c.Explicit {
		t.Errorf("counterexample %+v, want the explicit search's", c)
	}
}

// TestVerifySearchCallInQuantifier: a call in a quantifier's body leaves the path condition after it as it was, so the
// operator around the quantifier doesn't name its variable.
func TestVerifySearchCallInQuantifier(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "call.p", Text: `
fun at(m: map[int, int], k: int): int { if (k in m) { return m[k]; } return 0; }
machine M { var waiting: seq[int]; var top: map[int, int]; start state A { } }
Theorem T { invariant last: forall (m: M, a: int) ::
  at(m.top, a) == 0 || (exists (i: int) :: 0 <= i && i < sizeof(m.waiting) && m.waiting[i] == at(m.top, a)); }
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 1,
		Messages: 1, SearchTimeout: searchTime})
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Counterexamples) == 0 || len(res.Search.Unknown) > 0 {
		t.Errorf("counterexamples %+v, unknown %q", res.Counterexamples, res.Search.Unknown)
	}
}

// TestVerifySearchAssertion: a trace that breaks an assertion replays up to it and fails there in the interpreter, and
// no trace or induction step runs past a failed assertion (a P run stops there): x never reaches 3.
func TestVerifySearchAssertion(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "assert.p", Text: `
event e;
machine M {
    var x: int;
    start state A {
        entry { send this, e; }
        on e do { x = x + 1; assert x < 2, "x stays below 2"; send this, e; }
    }
}
init-condition forall (m: M) :: m.x == 0;
Theorem T { invariant small: forall (m: M) :: m.x < 3; }
Proof { prove T; prove default; }
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 4,
		Messages: 1, SearchTimeout: searchTime})
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Counterexamples) != 1 || res.Counterexamples[0].What != "assertion" || !res.Counterexamples[0].Broken {
		t.Errorf("counterexamples %+v, want one assertion, broken", res.Counterexamples)
	}
	if !slices.Equal(res.Search.Untraced, []string{"invariant T_small"}) {
		t.Errorf("untraced %q, want invariant T_small", res.Search.Untraced)
	}
}

// TestVerifySearchReceive: the search resumes a machine waiting in a receive, so it traces a bug past one.
func TestVerifySearchReceive(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "receive.p", Text: `
event eGo;
machine M {
    var n: int;
    start state A {
        entry {
            send this, eGo;
            receive { case eGo: { n = 1; assert n == 0; } }
        }
    }
}
Theorem T { invariant trivial: forall (m: M) :: m.n >= 0; }
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 3,
		Messages: 1, SearchTimeout: searchTime})
	if err != nil {
		t.Fatal(err)
	}
	var steps []int
	for _, c := range res.Counterexamples {
		if c.What == "assertion" && c.Broken {
			steps = append(steps, len(c.Steps)-1)
		}
	}
	if !slices.Equal(steps, []int{2}) {
		t.Errorf("replayed assertion traces of %v steps, want one of 2; counterexamples %+v", steps, res.Counterexamples)
	}
}

// TestVerifyTracesSideBySide: worlds searched at once have their traces put in order at once. What that reads of the program is shared, so
// with -race none may write it.
func TestVerifyTracesSideBySide(t *testing.T) {
	t.Parallel()
	const src = `event eGo;
machine A { start state S { entry { send this, eGo; } on eGo do { assert false; } } }
machine B { start state S { entry { send this, eGo; } on eGo do { assert false; raise halt; } } }
machine C { start state S { entry { send this, eGo; } on eGo do { assert false; } } }
machine D { start state S { entry { send this, eGo; } on eGo do { assert false; } } }
invariant some: forall (a: A) :: a is S;
`
	for _, explore := range []int{0, 1000} {
		res, err := program(t, src).Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 8, Timeout: time.Second, Machines: 2, Messages: 1,
			Depth: 2, SearchTimeout: searchTime, Explore: explore})
		if err != nil {
			t.Fatal(err)
		}
		if len(res.Counterexamples) != 4 {
			t.Errorf("explore %d: traces %+v, want one of each machine", explore, res.Counterexamples)
		}
	}
}

// TestVerifySearchOrder: what a statement evaluates before a call that waits is read before the call, so a resumed
// statement uses it as it was; the proof can't show it (values kept across a receive are arbitrary), the search can.
func TestVerifySearchOrder(t *testing.T) {
	for _, tc := range []struct {
		stmt  string
		fails bool
	}{{"c = n + bump();", false}, {"c = bump() + n;", true}} {
		prog, err := p.Parse(p.Source{Name: "order.p", Text: `
event eGo;
machine M {
    var n: int;
    var c: int;
    start state A {
        entry { ` + tc.stmt + ` assert c == 0; }
    }
    fun bump(): int {
        n = 10;
        send this, eGo;
        receive { case eGo: { } }
        return 0;
    }
}
init-condition forall (a: M) :: a.n == 0 && a.c == 0;
Theorem T { invariant trivial: forall (m: M) :: m.n >= 0; }
Proof { prove T; }
`})
		if err != nil {
			t.Fatal(err)
		}
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 3,
			Messages: 1, SearchTimeout: searchTime})
		if err != nil {
			t.Fatal(err)
		}
		fails := slices.ContainsFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.What == "assertion" })
		if fails != tc.fails {
			t.Errorf("%s: assertion trace %v, want %v; counterexamples %+v", tc.stmt, fails, tc.fails, res.Counterexamples)
		}
	}
}

// TestVerifyExplicit: the explicit search finds a trace deeper than the solver's unrolling, the shortest, replayed
// and broken in the interpreter.
func TestVerifyExplicit(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "deep.p", Text: `
event e;
machine M {
    var x: int;
    start state A {
        entry { send this, e; }
        on e do { if ($) { x = x + 1; } send this, e; }
    }
}
init-condition forall (m: M) :: m.x == 0;
Theorem T { invariant small: forall (m: M) :: m.x < 12; }
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	for _, explore := range []int{0, 1000} {
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 2,
			Messages: 1, SearchTimeout: searchTime, Explore: explore})
		if err != nil {
			t.Fatal(err)
		}
		if explore == 0 {
			if slices.ContainsFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.Induction == "" }) ||
				res.Search.Explored > 0 {
				t.Errorf("explore 0: counterexamples %+v, explored %d", res.Counterexamples, res.Search.Explored)
			}
			continue
		}
		i := slices.IndexFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.Induction == "" })
		if i < 0 {
			t.Fatalf("counterexamples %+v, search %+v", res.Counterexamples, res.Search)
		}
		c := res.Counterexamples[i]
		if len(c.Steps)-1 != 13 || !c.Replayed || !c.Broken || !slices.Equal(c.Witness, []string{"m = M(1)"}) {
			t.Errorf("%d steps, replayed %v, broken %v, witness %q", len(c.Steps)-1, c.Replayed, c.Broken, c.Witness)
		}
		if last := c.Steps[len(c.Steps)-1].State; len(last) != 1 || !strings.Contains(last[0], "x = 12") {
			t.Errorf("last state %q", last)
		}
	}
}

// TestVerifySymmetry: three interchangeable counters reach 4^3 states, but 20 up to renaming; the reduced search
// still finds the state where all three are full, and a program that tells the counters apart isn't reduced. Auto
// turns it on where its probe finds enough states renamings of others, and not past a higher threshold.
func TestVerifySymmetry(t *testing.T) {
	src := `
event tick;
machine C {
    var n: int;
    start state A {
        entry { send this, tick; }
        on tick do { if (n < 3) { n = n + 1; send this, tick; } }
    }
}
init-condition forall (c: C) :: c.n == 0;
Theorem T { invariant notAllFull: exists (c: C) :: c.n < 3; }
Proof { prove T; }
`
	explore := func(src string, mode p.SymmetryMode, threshold float64) *p.VerifyResult {
		t.Helper()
		prog, err := p.Parse(p.Source{Name: "sym.p", Text: src})
		if err != nil {
			t.Fatal(err)
		}
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: time.Millisecond, Machines: 3,
			Messages: 1, SearchTimeout: searchTime, Explore: 1000000, Symmetry: mode, SymmetryThreshold: threshold})
		if err != nil {
			t.Fatal(err)
		}
		return res
	}
	full, reduced := explore(src, p.SymmetryOff, 0), explore(src, p.SymmetryOn, 0)
	for _, res := range []*p.VerifyResult{full, reduced} {
		if !slices.ContainsFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.Broken && c.Induction == "" }) {
			t.Fatalf("no trace to all full: %+v", res.Search)
		}
	}
	safe := strings.Replace(src, "c.n < 3", "c.n <= 3", 1)
	full, reduced = explore(safe, p.SymmetryOff, 0), explore(safe, p.SymmetryOn, 0)
	if !full.Search.Exhausted || !reduced.Search.Exhausted || reduced.Search.Explored*2 > full.Search.Explored {
		t.Fatalf("full %+v, reduced %+v: want both exhausted, the reduced under half", full.Search, reduced.Search)
	}
	t.Logf("explored %d states, %d up to renaming", full.Search.Explored, reduced.Search.Explored)
	asym := strings.Replace(safe, "var n: int;", "var n: int;\n    var peers: set[C];\n    var p: C;", 1)
	asym = strings.Replace(asym, "c.n == 0;", "c.n == 0 && sizeof(c.peers) == 0;", 1)
	asym = strings.Replace(asym, "entry { send this, tick; }", "entry { send this, tick; foreach (p in peers) { break; } }", 1)
	if res := explore(asym, p.SymmetryOn, 0); res.Search.Explored != explore(asym, p.SymmetryOff, 0).Search.Explored {
		t.Fatalf("%+v: want not reduced", res.Search)
	}
	// counting to 20: past the probe's states in the world of three
	big := strings.Replace(strings.Replace(safe, "n < 3", "n < 20", 1), "c.n <= 3", "c.n <= 20", 1)
	full, auto := explore(big, p.SymmetryOff, 0), explore(big, p.SymmetryAuto, 0)
	if !auto.Search.Exhausted || len(auto.Search.Reduced) != 1 || auto.Search.Explored*2 > full.Search.Explored {
		t.Fatalf("full %+v, auto %+v: want the world of three reduced", full.Search, auto.Search)
	}
	t.Logf("auto: %d states of %d, reduced %v", auto.Search.Explored, full.Search.Explored, auto.Search.Reduced)
	if res := explore(big, p.SymmetryAuto, 100); len(res.Search.Reduced) != 0 || res.Search.Explored != full.Search.Explored {
		t.Fatalf("%+v: want no world reduced past a threshold of 100", res.Search)
	}
}

// TestVerifySymmetryPureTables: machines that a pure function without a body tells apart don't change places without it, and
// those that it doesn't still do.
func TestVerifySymmetryPureTables(t *testing.T) {
	// three machines announce in any order
	search := func(decl, holds string, mode p.SymmetryMode) *p.VerifyResult {
		t.Helper()
		prog, err := p.Parse(p.Source{Name: "swap.p", Text: `event eHi: W;
machine W { start state S { entry { announce eHi, this; } } }
spec Order observes eHi { var went: seq[W]; start state S { on eHi do (w: W) { went += (sizeof(went), w); } } }
init-condition Order.went == default(seq[W]);
Theorem T { invariant asked: sizeof(Order.went) == 3 ==> ` + strings.ReplaceAll(holds, "went[", "Order.went[") + `; }
Proof { prove T; }
` + decl})
		if err != nil {
			t.Fatal(err)
		}
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 1, Machines: 3, Messages: 1,
			SearchTimeout: searchTime, Explore: 100000, Initial: 100, Symmetry: mode})
		if err != nil {
			t.Fatal(err)
		}
		return res
	}
	const (
		param = "param one: W; init-condition one is W;"
		lit   = "pure lit(w: W): bool;"
		named = `pure named(w: W, s: string): bool; init-condition exists (w: W) :: named(w, "x");
init-condition forall (a: W, b: W) :: named(a, "x") && named(b, "x") ==> a == b;`
	)
	for _, c := range slices.Concat(swapCases, [][]string{
		{lit, "!(lit(went[0]) && lit(went[1]) && lit(went[2]))", "!lit(went[0]) || lit(went[2])", "lit(went[0]) || lit(went[1]) || lit(went[2])"},
		{lit + " param n: int; init-condition 0 <= n && n < 3;", "!lit(went[0]) || n != 0", "!lit(went[2]) || n != 2", "lit(went[2]) || n != 1"},
		{param, "went[0] != one", "went[2] != one"},
		{named, `!named(went[0], "x")`, `!named(went[1], "x")`, `!named(went[2], "x")`},
		// of null, which no table lists
		{pureNext + " init-condition next(default(W)) is W;", "next(default(W)) != went[0]", "next(default(W)) != went[1]", "next(default(W)) != went[2]"},
		{"pure near(a: W, b: W): bool; init-condition exists (w: W) :: near(default(W), w); init-condition forall (a: W, b: W) :: near(default(W), a) && near(default(W), b) ==> a == b;",
			"!near(default(W), went[0])", "!near(default(W), went[1])", "!near(default(W), went[2])"},
	}) {
		for _, holds := range c[1:] {
			res := search(c[0], holds, p.SymmetryOn)
			if !slices.ContainsFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.Explicit && c.Broken }) {
				t.Errorf("%s\n%s: no trace, search %+v", c[0], holds, res.Search)
			}
		}
	}
	for _, c := range []struct {
		decl, asks string
		most       int
	}{
		{"", "true", 9},
		{pureOne, "went[0] == one() || went[0] != one()", 16},
		{pureNext, "next(went[0]) != went[0]", 16}, // 6 would do: no renaming that leaves the table as it is is looked for
	} {
		res, all := search(c.decl, c.asks, p.SymmetryOn), search(c.decl, c.asks, p.SymmetryOff)
		t.Logf("%d states instead of %d: %s", res.Search.Explored, all.Search.Explored, c.asks)
		for _, r := range []*p.VerifyResult{res, all} {
			if len(r.Search.Unexplored) > 0 || len(r.Counterexamples) > 0 {
				t.Errorf("%s: %+v, %+v", c.asks, r.Search, r.Counterexamples)
			}
		}
		if res.Search.Explored > c.most || res.Search.Explored*2 > all.Search.Explored {
			t.Errorf("%s: %d states of %d, want at most %d", c.asks, res.Search.Explored, all.Search.Explored, c.most)
		}
	}
	for _, decl := range []string{param, named} { // neither is a part of a state that is renamed
		if res, all := search(decl, "true", p.SymmetryOn), search(decl, "true", p.SymmetryOff); res.Search.Explored != all.Search.Explored {
			t.Errorf("%s: %d states of %d, want all", decl, res.Search.Explored, all.Search.Explored)
		}
	}
}

// TestVerifyExplicitInitialStates: the explicit search starts from every initial state, maps included, each once.
func TestVerifyExplicitInitialStates(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "inits.p", Text: `
machine M {
    var first: int;
    var a: map[int, int];
    start state A { entry { a[0] = first + 1; } }
}
init-condition forall (m: M) :: 0 <= m.first && m.first < 3;
init-condition forall (m: M) :: 0 in m.a && m.a[0] == m.first;
Theorem T { invariant small: forall (m: M) :: m.a[0] < 3 || m.first != 2; }
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 0,
		Messages: 1, SearchTimeout: searchTime, Explore: 1000})
	if err != nil {
		t.Fatal(err)
	}
	i := slices.IndexFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.Induction == "" })
	if i < 0 || !res.Counterexamples[i].Broken || len(res.Counterexamples[i].Steps) != 2 {
		t.Fatalf("counterexamples %+v, search %+v", res.Counterexamples, res.Search)
	}
	if res.Search.Explored > 6 || len(res.Search.Unexplored) > 0 {
		t.Errorf("explored %d states, unexplored %q; want at most 6 (3 initial states, 1 step each)", res.Search.Explored,
			res.Search.Unexplored)
	}
}

// TestVerifyExplicitPureTables: a pure function without a body takes, in the explicit search, every table of values
// the init conditions allow, not one model's: only f(m) = 2 breaks the invariant.
func TestVerifyExplicitPureTables(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "tables.p", Text: `
pure f(m: machine): int;
machine M {
    var v: int;
    start state A { entry { v = f(this); } }
}
init-condition forall (m: M) :: m.v == 0 && 0 <= f(m) && f(m) < 3;
Theorem T { invariant not_two: forall (m: M) :: m.v != 2; }
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: 5 * time.Second,
		Machines: 1, Depth: 0, Messages: 1, SearchTimeout: searchTime, Explore: 1000})
	if err != nil {
		t.Fatal(err)
	}
	i := slices.IndexFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.Induction == "" && c.Explicit })
	if i < 0 || !res.Counterexamples[i].Broken {
		t.Fatalf("no explicit trace: counterexamples %+v, search %+v", res.Counterexamples, res.Search)
	}
}

// TestVerifyExplicitParams: the explicit search takes every value of the params, each from the start: the machines' states
// it saw with another value aren't seen.
func TestVerifyExplicitParams(t *testing.T) {
	for _, c := range []struct{ name, params, when string }{
		{"int", "param n: int; init-condition 0 <= n && n < 5;", "n == 0"},
		{"int's last", "param n: int; init-condition 0 <= n && n < 5;", "n == 4"},
		{"not in an init condition", "param armed: bool;", "armed"},
		{"false", "param armed: bool;", "!armed"},
		{"machine", "param one: M; init-condition one is M;", "this == one"},
		{"not that machine", "param one: M; init-condition one is M;", "this != one"},
		{"with a pure function", "param n: int; init-condition 0 <= n && n < 3; pure f(m: M): int; init-condition forall (m: M) :: 0 <= f(m) && f(m) < 3;", "f(this) == n + 1"},
	} {
		for _, mode := range []p.SymmetryMode{p.SymmetryOff, p.SymmetryOn} {
			prog, err := p.Parse(p.Source{Name: "params.p", Text: `event e;
machine M { var v: int; start state S { entry { send this, e; }
  on e do { v = v + 1; if (v < 3) { send this, e; } else if (` + c.when + `) { v = 100; } } } }
init-condition forall (m: M) :: m.v == 0;
Theorem T { invariant small: forall (m: M) :: m.v < 100; }
Proof { prove T; }
` + c.params})
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 1, Machines: 2, Messages: 1,
				SearchTimeout: searchTime, Explore: 100000, Initial: 100, Symmetry: mode})
			if err != nil {
				t.Fatal(err)
			}
			if !slices.ContainsFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.Explicit && c.Broken }) {
				t.Errorf("%s, symmetry %v: no trace, search %+v", c.name, mode, res.Search)
			}
		}
	}
}

// TestVerifyExplicitPureModelValues: a model's value of a body-less pure set over ints may be none (its sizeof apart
// from its members) or every int; the explicit search checks it against the init conditions and reports no trace of
// choose or foreach failing on it.
func TestVerifyExplicitPureModelValues(t *testing.T) {
	for _, name := range []string{"choose-pure-set.p", "foreach-pure-set.p"} {
		t.Run(name, func(t *testing.T) {
			src, err := os.ReadFile(filepath.Join("..", "..", "testdata", "pogo", "repros", name)) //nolint:gosec // the test's own files
			if err != nil {
				t.Fatal(err)
			}
			prog, err := p.Parse(p.Source{Name: name, Text: string(src)})
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: 5 * time.Second,
				Machines: 1, Depth: 3, Messages: 1, SearchTimeout: searchTime, Explore: 1000, Initial: 50})
			if err != nil {
				t.Fatal(err)
			}
			for _, c := range res.Counterexamples {
				if c.Explicit {
					t.Errorf("explicit trace from the model's pure values: %+v", c)
				}
			}
			if !strings.Contains(fmt.Sprint(res.Search), "pure functions without a body") {
				t.Errorf("the search doesn't say why it stopped: %+v", res.Search)
			}
		})
	}
}

// TestVerifyRejectedQuery: a query cvc5 rejects leaves its obligation unknown, with the solver's error, and the run
// goes on.
func TestVerifyRejectedQuery(t *testing.T) {
	const name = "solver-rejects-query.p"
	src, err := os.ReadFile(filepath.Join("..", "..", "testdata", "pogo", "repros", name))
	if err != nil {
		t.Fatal(err)
	}
	prog, err := p.Parse(p.Source{Name: name, Text: string(src)})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategyProof, Workers: 2, Timeout: 20 * time.Second,
		Unroll: 1})
	if err != nil {
		t.Fatal(err)
	}
	rejected := 0
	for _, o := range res.Failures() {
		if o.Verdict == p.Unknown && strings.Contains(o.Rejected, "write-chains") {
			rejected++
		}
	}
	if rejected != 1 {
		t.Errorf("%d obligations unknown for the rejection, want 1: %+v", rejected, res.Failures())
	}
}

// TestVerifyBigQuery: queries over 1 MB, and only those, go to a solver that doesn't simplify them first, and prove.
func TestVerifyBigQuery(t *testing.T) {
	dir := t.TempDir()
	prog, err := p.Parse(p.Source{Name: "big.p", Text: `
event eGo: set[int];
machine M {
    var todo: set[int];
    start state A {
        on eGo do (s: set[int]) {
            var had: set[int];
            todo = s;
            had = s;
` + strings.Repeat("if (sizeof(todo) > 0 && !(7 in todo)) { todo -= (7); }\n", 5000) + `
            assert had == s;
        }
    }
}
invariant all: forall (m: M) :: m is A;
Proof { prove all; }`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategyProof, Workers: 4, Timeout: 20 * time.Second, Dump: dir})
	if err != nil {
		t.Fatal(err)
	}
	if !res.OK() {
		t.Errorf("not proved: %q", failures(res))
	}
	scripts, _ := filepath.Glob(filepath.Join(dir, "*.smt2"))
	big := 0
	for _, s := range scripts {
		b, err := os.ReadFile(s) //nolint:gosec // the test's own dump
		if err != nil {
			t.Fatal(err)
		}
		raw := strings.Contains(string(b), "(set-option :simplification none)")
		if raw {
			big++
		}
		if raw != (len(b) > 1<<20) {
			t.Errorf("%s: %d bytes, simplification off: %v", filepath.Base(s), len(b), raw)
		}
	}
	if big == 0 || big == len(scripts) {
		t.Errorf("%d of %d scripts over 1 MB, want some", big, len(scripts))
	}
}

// TestVerifyExplicitStarted: the explicit search reads started from the pending gotos: false in the initial state,
// true once the entry ran, so the invariant breaks after the one step.
func TestVerifyExplicitStarted(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "started.p", Text: `
machine M {
    var x: int;
    start state A { entry { x = -1; } }
}
init-condition forall (m: M) :: m.x == 0;
Theorem T { invariant bad: forall (m: M) :: started m ==> m.x == 0; }
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: 5 * time.Second,
		Machines: 1, Depth: 0, Messages: 1, SearchTimeout: searchTime, Explore: 1000})
	if err != nil {
		t.Fatal(err)
	}
	i := slices.IndexFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.Induction == "" && c.Explicit })
	if i < 0 || !res.Counterexamples[i].Broken || len(res.Counterexamples[i].Steps) != 2 {
		t.Fatalf("no one-step explicit trace: counterexamples %+v, search %+v", res.Counterexamples, res.Search)
	}
}

// TestVerifyExplicitLazyChoice: the explicit search skips the alternatives of a choice no run reads, but a choice read
// only by an earlier run of its subtree (a, read when b is 0, not in the last run) is still enumerated: a = 4, b = 0.
func TestVerifyExplicitLazyChoice(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "lazy.p", Text: `
machine M {
    var v: int;
    start state A {
        entry {
            var a: int;
            var b: int;
            var c: int;
            a = choose(5);
            b = choose(2);
            c = choose(4);
            if (b == 0) { v = a; }
        }
    }
}
init-condition forall (m: M) :: m.v == 0;
Theorem T { invariant not_four: forall (m: M) :: m.v != 4; }
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 0,
		Messages: 1, SearchTimeout: searchTime, Explore: 1000})
	if err != nil {
		t.Fatal(err)
	}
	i := slices.IndexFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.Induction == "" && c.Explicit })
	if i < 0 || !res.Counterexamples[i].Broken {
		t.Fatalf("no explicit trace: counterexamples %+v, search %+v", res.Counterexamples, res.Search)
	}
}

// TestVerifyExplicitExhausts: an invariant that holds but isn't inductive has no trace; the explicit search covers
// each of the 3 initial states once and the state its entry leads to, and says it finished.
func TestVerifyExplicitExhausts(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "exhausts.p", Text: `
machine M {
    var first: int;
    var x: int;
    start state A { entry { x = x + 1; } }
}
init-condition forall (m: M) :: 0 <= m.first && m.first < 3 && m.x == m.first;
Theorem T { invariant x_first: forall (m: M) :: m.x == m.first || m.x == m.first + 1; }
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 0,
		Messages: 1, SearchTimeout: searchTime, Explore: 1000})
	if err != nil {
		t.Fatal(err)
	}
	if slices.ContainsFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.Induction == "" }) ||
		res.Search.Explored != 6 || len(res.Search.Unexplored) > 0 {
		t.Errorf("counterexamples %+v, search %+v; want no trace, 6 states explored", res.Counterexamples, res.Search)
	}
}

// TestVerifyExplicitParallel: levels wide enough for several workers (a 100 x 100 grid, up to 100 states a level) give
// the same answers as one: every state once, and the shortest trace to a broken invariant.
func TestVerifyExplicitParallel(t *testing.T) {
	grid := func(inv string) *p.Program {
		prog, err := p.Parse(p.Source{Name: "grid.p", Text: `
event e;
machine G {
    var x: int;
    var y: int;
    start state S {
        entry { send this, e; }
        on e do {
            if ($) { if (x < 99) { x = x + 1; } } else { if (y < 99) { y = y + 1; } }
            send this, e;
        }
    }
}
init-condition forall (g: G) :: g.x == 0 && g.y == 0;
Theorem T { invariant i: forall (g: G) :: ` + inv + `; }
Proof { prove T; }
`})
		if err != nil {
			t.Fatal(err)
		}
		return prog
	}
	o := p.VerifyOptions{Workers: 1, Timeout: 5 * time.Second, Machines: 1, Depth: 0, Messages: 1,
		SearchTimeout: searchTime, Explore: 100000}
	res, err := grid("g.x + g.y <= 198").Verify(t.Context(), o) // holds, not inductive
	if err != nil {
		t.Fatal(err)
	}
	if res.Search.Explored != 100*100+1 || len(res.Search.Unexplored) > 0 { // and the state before the entry
		t.Errorf("search %+v; want every state once", res.Search)
	}
	res, err = grid("!(g.x == 70 && g.y == 80)").Verify(t.Context(), o)
	if err != nil {
		t.Fatal(err)
	}
	i := slices.IndexFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.Explicit })
	if i < 0 {
		t.Fatalf("no explicit trace: counterexamples %+v, search %+v", res.Counterexamples, res.Search)
	}
	c := res.Counterexamples[i]
	if len(c.Steps)-1 != 151 || !strings.Contains(c.Steps[len(c.Steps)-1].State[0], "x = 70, y = 80") {
		t.Errorf("%d steps, last state %q; want the entry and 150 moves", len(c.Steps)-1, c.Steps[len(c.Steps)-1].State)
	}
	o.SearchMemory = 1 // past it at the first check
	res, err = grid("g.x + g.y <= 198").Verify(t.Context(), o)
	if err != nil {
		t.Fatal(err)
	}
	if !slices.ContainsFunc(res.Search.Unexplored, func(u string) bool { return strings.Contains(u, "MB of states") }) {
		t.Errorf("search %+v; want it stopped by memory", res.Search)
	}
}

// TestVerifyExplicitInitialCap: past verify.initial initial states the search stops, naming the variable no init condition
// mentions: each of its values is another initial state.
func TestVerifyExplicitInitialCap(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "free.p", Text: `
machine M {
    var x: int;
    var last: int;
    start state A { entry { last = x; x = x + 1; } }
}
init-condition forall (m: M) :: m.x == 0;
Theorem T { invariant i: forall (m: M) :: m.x >= 0 && m.x <= 1; }
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 0,
		Messages: 1, SearchTimeout: searchTime, Explore: 1000, Initial: 5})
	if err != nil {
		t.Fatal(err)
	}
	if !slices.ContainsFunc(res.Search.Unexplored, func(u string) bool {
		return strings.Contains(u, "more than 5 initial states") && strings.Contains(u, "mentions M.last:")
	}) {
		t.Errorf("unexplored %q; want the cap, naming M.last", res.Search.Unexplored)
	}
	res, err = prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 0,
		Messages: 1, SearchTimeout: 300 * time.Millisecond, Explore: 1000, Initial: 1 << 20})
	if err != nil {
		t.Fatal(err)
	}
	if !slices.ContainsFunc(res.Search.Unexplored, func(u string) bool { return strings.Contains(u, "(verify.search-timeout)") }) {
		t.Errorf("unexplored %q; want finding initial states stopped by the search timeout", res.Search.Unexplored)
	}
}

// TestVerifyExplicitTimeout: a queue that grows without end has no last state, so past verify.explore-timeout the world
// stops, said why, long before its million states.
func TestVerifyExplicitTimeout(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "grow.p", Text: `
event e;
machine M {
    var x: int;
    start state A {
        entry { send this, e; }
        on e do { x = x + 1; send this, e; send this, e; }
    }
}
init-condition forall (m: M) :: m.x == 0;
Theorem T { invariant i: forall (m: M) :: m.x >= 0; }
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	began := time.Now()
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: 5 * time.Second,
		Machines: 1, Depth: 0, Messages: 1, SearchTimeout: searchTime, Explore: 1000000,
		ExploreTimeout: 300 * time.Millisecond})
	if err != nil {
		t.Fatal(err)
	}
	if !slices.ContainsFunc(res.Search.Unexplored, func(u string) bool {
		return strings.Contains(u, "more than 300ms exploring (verify.explore-timeout)")
	}) {
		t.Errorf("unexplored %q; want the world stopped by verify.explore-timeout", res.Search.Unexplored)
	}
	if took := time.Since(began); took > 30*time.Second {
		t.Errorf("took %s; want it stopped near the 300ms cap", took)
	}
}

// A handler that writes its payload in place must not change the payload a later branch of the same state takes.
func TestVerifyExplicitPayloadCopied(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "payload.p", Text: `
event e: set[int];
machine M {
    var bad: bool;
    var y: int;
    start state A {
        entry { var q: set[int]; send this, e, q; }
        on e do (p: set[int]) {
            if (1 in p) { bad = true; }
            p += (1);
            if ($) { y = 1; }
        }
    }
}
init-condition forall (m: M) :: !m.bad && m.y == 0;
Theorem T { invariant not_bad: forall (m: M) :: !m.bad; }
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 0,
		Messages: 1, SearchTimeout: searchTime, Explore: 1000})
	if err != nil {
		t.Fatal(err)
	}
	if slices.ContainsFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.Explicit }) ||
		res.Search.Explored == 0 || len(res.Search.Unexplored) > 0 {
		t.Errorf("counterexamples %+v, search %+v; want no explicit trace", res.Counterexamples, res.Search)
	}
}

// TestVerifySearchWideInit: init conditions needing a map of more than finiteKeys keys, stated with a forall, still
// leave the search initial states (its key bound grows, cvc5 finds them by model-based instantiation): two of four
// processes turn Byzantine, past the bound of one. Both the SMT and the explicit search trace it.
func TestVerifySearchWideInit(t *testing.T) {
	src := `
enum tLoc { V0, BYZ }
event e;
pure proc(i: int): bool = 1 <= i && i <= 4;
machine M {
    var n: int;
    var pc: map[int, tLoc];
    start state A {
        entry { send this, e; }
        on e do {
            var i: int;
            i = choose(4) + 1;
            if (n <= 1 && pc[i] == V0) { n = n + 1; pc[i] = BYZ; }
            send this, e;
        }
    }
}
init-condition forall (m: M, i: int) :: (i in m.pc) == proc(i) && (proc(i) ==> m.pc[i] == V0);
init-condition forall (m: M) :: m.n == 0;
Theorem T { invariant byz: forall (m: M) :: m.n <= 1; }
Proof { prove T; }
`
	for _, explore := range []int{0, 1000} {
		if c := oneTrace(t, src, p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 3,
			Messages: 1, SearchTimeout: searchTime, Explore: explore}); c != nil && (c.Induction != "" || !c.Broken) {
			t.Errorf("explore %d: counterexample %+v, want a trace", explore, c)
		}
	}
}

// TestVerifySearchPureBound: the interpreter ranges an exists over int through a pure call bounding it (with another
// argument), so the trace replays to the broken invariant.
func TestVerifySearchPureBound(t *testing.T) {
	c := oneTrace(t, `
pure below(i: int, n: int): bool = 0 <= i && i < n;
machine M {
    var s: map[int, int];
    var n: int;
    start state A { entry { s[0] = 1; s[1] = 7; n = 2; } }
}
init-condition forall (m: M) :: m.n == 0 && sizeof(m.s) == 0;
Theorem T { invariant no7: forall (m: M) :: !(exists (i: int) :: below(i, m.n) && m.s[i] == 7); }
Proof { prove T; }
`, p.VerifyOptions{Workers: 2, Timeout: 2 * time.Second, Machines: 1, Depth: 1, Messages: 1,
		SearchTimeout: searchTime})
	if c != nil && (!c.Replayed || !c.Broken) {
		t.Errorf("counterexample %+v, want one replayed to the broken invariant", c)
	}
}

// TestVerifySearchGuardForms: the interpreter ranges a forall over int split into conjuncts, each guarded or not
// using the variable, through a disjunction of equalities in a pure call, so the explicit search finds the trace.
func TestVerifySearchGuardForms(t *testing.T) {
	c := oneTrace(t, `
pure two(t: int): bool = t == 1 || 2 == t;
machine M {
    var s: map[int, int];
    start state A { entry { s[1] = 1; s[2] = 7; } }
}
init-condition forall (m: M) :: sizeof(m.s) == 0;
Theorem T {
    invariant no7: forall (m: M, t: int) :: (two(t) ==> !(t in m.s) || m.s[t] != 7) && (t in m.s ==> two(t)) &&
        sizeof(m.s) <= 2;
}
Proof { prove T; }
`, p.VerifyOptions{Workers: 2, Timeout: 2 * time.Second, Machines: 1, Depth: 1, Messages: 1,
		SearchTimeout: searchTime, Explore: 1000})
	if c != nil && (!c.Replayed || !c.Broken) {
		t.Errorf("counterexample %+v, want one explored to the broken invariant", c)
	}
}

// TestVerifySearchGuardBodies: a forall over int ranges over the domain where its body can be false: g's for !g,
// !g || p and g ==> (h ==> p) (with h's), a side's for a == of bools; so the explicit search finds the deep trace.
func TestVerifySearchGuardBodies(t *testing.T) {
	for _, inv := range []string{"!(x in m.a && x in m.b)", "!(x in m.a) || !(x in m.b)",
		"0 <= x ==> (x < 7 ==> !(x in m.a && x in m.b))", "(x in m.b) == (x == 6 && m.n >= 2 && m.n < 5)"} {
		prog, err := p.Parse(p.Source{Name: "neg.p", Text: `
event e;
machine M {
    var a: set[int]; var b: set[int]; var n: int;
    start state A {
        entry { send this, e; }
        on e do { if (n < 6) { n = n + 1; a += (n); if (n == 2) { b += (6); } } send this, e; }
    }
}
init-condition forall (m: M) :: sizeof(m.a) == 0 && sizeof(m.b) == 0 && m.n == 0;
Theorem T { invariant disjoint: forall (m: M, x: int) :: ` + inv + `; }
Proof { prove T; }
`})
		if err != nil {
			t.Fatal(err)
		}
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 2 * time.Second, Machines: 1,
			Messages: 1, SearchTimeout: searchTime, Explore: 1000})
		if err != nil {
			t.Fatal(err)
		}
		if len(res.Search.Unexplored) > 0 || len(res.Counterexamples) != 1 || !res.Counterexamples[0].Explicit {
			t.Errorf("%s: search %+v, counterexamples %+v: want the world explored to a trace", inv, res.Search,
				res.Counterexamples)
		}
	}
}

// TestVerifySearchGuardOffsets: a guard on the variable plus or minus a literal, on either side, bounds it too; past an
// int64 it bounds nothing.
func TestVerifySearchGuardOffsets(t *testing.T) {
	for guard, ranged := range map[string]bool{
		"0 <= x && x + 1 < m.n": true, "0 <= x && 1 + x < m.n": true, "m.n > x + 1 && x >= 0": true,
		"-1 <= x - 1 && x - 1 < m.n - 2": true, "x + 2 == 5": true, "5 == x + 2": true,
		"0 <= x && 1 - x < m.n": false, "0 <= x && x + m.n < 9": false,
		"0 <= x && x - 9 < 2147483647 * 2147483647 * 2 + 2147483647 * 4 + 1": false, // 2^63 - 1
	} {
		prog, err := p.Parse(p.Source{Name: "offset.p", Text: `
event e;
machine M {
    var k: int; var n: int;
    start state A {
        entry { send this, e; }
        on e do { if (n < 6) { n = n + 1; if (n == 5) { k = 3; } } send this, e; }
    }
}
init-condition forall (m: M) :: m.k == 0 && m.n == 0;
Theorem T { invariant no3: forall (m: M, x: int) :: ` + guard + ` ==> x != m.k || x != 3; }
Proof { prove T; }
`})
		if err != nil {
			t.Fatal(err)
		}
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: 2 * time.Second,
			Machines: 1, Messages: 1, SearchTimeout: searchTime, Explore: 1000})
		if err != nil {
			t.Fatal(err)
		}
		found := len(res.Counterexamples) == 1 && res.Counterexamples[0].Explicit
		unranged := slices.ContainsFunc(res.Search.Unexplored, func(u string) bool { return strings.Contains(u, "can't range x") })
		if found != ranged || unranged == ranged {
			t.Errorf("%s: search %+v, counterexamples %+v; want x ranged over: %v", guard, res.Search, res.Counterexamples, ranged)
		}
	}
}

// TestVerifyExplicitIdleEntry: entering a state without entry code is no step of the explicit search, which breaks the
// same invariants as with a step for it, in fewer states: also those that only break between two machines' steps.
func TestVerifyExplicitIdleEntry(t *testing.T) {
	search := func(entry string) (broken map[string]int, states int) {
		prog, err := p.Parse(p.Source{Name: "idle.p", Text: strings.ReplaceAll(`
event e;
machine M {
    var n: int;
    start state Init { entry { send this, e; goto A; } }
    state A {
        ENTRY
        on e do { if (n == 0) { n = 1; send this, e; goto B; } }
    }
    state B {
        ENTRY
        on e do { send this, e; n = 2; goto C; }
    }
    state C {
        ENTRY
        on e do { n = 3; goto A; }
    }
}
init-condition forall (m: M) :: m.n == 0;
Theorem T {
    invariant both1: forall (a: M, b: M) :: a != b ==> !(a.n == 1 && b.n == 1);
    invariant apart: forall (a: M, b: M) :: !(a.n == 0 && b.n == 3);
    invariant mixed: forall (a: M, b: M) :: !(a is B && b is C);
    invariant fine: forall (m: M) :: m is B == (m.n == 1) && m is C == (m.n == 2);
}
Proof { prove T; }
`, "ENTRY", entry)})
		if err != nil {
			t.Fatal(err)
		}
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: 5 * time.Second,
			Machines: 2, Messages: 2, SearchTimeout: searchTime, Explore: 100000})
		if err != nil {
			t.Fatal(err)
		}
		if len(res.Search.Unexplored) > 0 {
			t.Errorf("%q: search %+v; want it finished", entry, res.Search)
		}
		broken = map[string]int{}
		for _, c := range res.Counterexamples {
			broken[c.What] = len(c.Steps) - 1
		}
		return broken, res.Search.Explored
	}
	want, all := search("entry { var x: int; x = 1; }")
	if len(want) != 3 {
		t.Errorf("with a step per entry: broken %v; want all but fine", want)
	}
	for _, entry := range []string{"", "entry { }"} {
		got, states := search(entry)
		if !maps.EqualFunc(got, want, func(g, w int) bool { return g <= w }) || got["invariant T_mixed"] >= want["invariant T_mixed"] {
			t.Errorf("%q: broken after %v steps; want those of %v, in fewer", entry, got, want)
		}
		if states >= all {
			t.Errorf("%q: %d states; want fewer than %d", entry, states, all)
		}
	}
}

// TestVerifyExplicitHalt: the step that halts a machine keeps what it did, the machine takes no other, and in the states
// where it didn't halt it goes on.
func TestVerifyExplicitHalt(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "halt.p", Text: `
event eHalt; event eGo; event eOut;
machine M {
    var n: int;
    start state A {
        entry { if ($) { send this, eGo; send this, eHalt; } else { send this, eHalt; send this, eGo; } }
        on eHalt do { n = n + 1; send this, eOut; raise halt; }
        on eGo do { n = n + 2; goto B; }
        ignore eOut;
    }
    state B { entry { n = n + 4; } ignore eHalt, eOut; }
}
spec S observes eOut {
    var n: int;
    start state W { on eOut do { n = n + 1; } }
}
init-condition forall (m: M) :: m.n == 0;
init-condition S.n == 0;
Theorem T {
    invariant out: S.n == 0;
    invariant enters: forall (m: M) :: m.n != 6;
    invariant moves: forall (m: M) :: !(m is B);
    invariant dead: forall (m: M) :: m.n == 0 || m.n == 1 || m.n == 2 || m.n == 6;
}
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	for range 5 { // the workers share the states out differently
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: 5 * time.Second,
			Machines: 1, Messages: 2, SearchTimeout: searchTime, Explore: 100000})
		if err != nil {
			t.Fatal(err)
		}
		got := map[string]int{}
		for _, c := range res.Counterexamples {
			got[c.What] = len(c.Steps) - 1
		}
		if want := map[string]int{"invariant T_out": 2, "invariant T_enters": 3, "invariant T_moves": 2}; !maps.Equal(got, want) {
			t.Fatalf("broken after %v steps, want %v; search %+v", got, want, res.Search)
		}
		if len(res.Search.Unexplored) > 0 {
			t.Fatalf("search %+v; want it finished", res.Search)
		}
	}
}

// TestVerifySearchGuardEmpty: a forall whose guard's domain is empty still evaluates its body once, so a conjunct
// that doesn't read the bound variable is checked: the explicit search finds the trace breaking it.
func TestVerifySearchGuardEmpty(t *testing.T) {
	c := oneTrace(t, `
event e;
machine M {
    var s: set[int]; var n: int;
    start state A {
        entry { send this, e; }
        on e do { if (n < 3) { n = n + 1; } send this, e; }
    }
}
init-condition forall (m: M) :: sizeof(m.s) == 0 && m.n == 0;
Theorem T { invariant small: forall (m: M, x: int) :: (x in m.s ==> x > 0) && m.n < 2; }
Proof { prove T; }
`, p.VerifyOptions{Workers: 2, Timeout: 2 * time.Second, Machines: 1, Messages: 1, SearchTimeout: searchTime,
		Explore: 1000})
	if c != nil && !c.Explicit {
		t.Errorf("counterexample %+v, want the explicit search's", c)
	}
}

// TestVerifySearchGuardSides: where one side of an || or ==> reads the bound variable and the other doesn't, the second gives no
// domain: a rule broken only past the first's isn't model-checked.
func TestVerifySearchGuardSides(t *testing.T) {
	for rule, ranged := range map[string]bool{
		"x > 5 ==> m.n < 2":                               false,
		"m.n < 2 || x <= 5":                               false,
		"(!(x == 7) && m.n < 2) || x == 7 || x == 0":      false,
		"m.n >= 2 ==> x <= 5":                             false,
		"x == 7 ==> m.n < 2":                              true,
		"m.n < 2 || !(x == 7)":                            true,
		"(x == 7 ==> m.n < 9) && (m.n < 2 || !(x == 7))":  true,
		"m.n < 9 ==> (m.n < 2 && (x == 7 ==> m.n < 100))": true,
	} {
		prog, err := parse(t, `event e;
machine M { var n: int; start state A { entry { send this, e; } on e do { if (n < 3) { n = n + 1; } send this, e; } } }
init-condition forall (m: M) :: m.n == 0;
invariant rule: forall (m: M, x: int) :: `+rule+";\nProof { prove rule; }\n")
		if err != nil {
			t.Fatal(err)
		}
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: 2 * time.Second,
			Machines: 1, Messages: 1, Depth: 3, SearchTimeout: searchTime, Explore: 1000})
		if err != nil {
			t.Fatal(err)
		}
		if res.Exhausted || len(res.Search.Unexplored) == 0 != ranged || len(res.Counterexamples) != 1 {
			t.Errorf("%s: model-checked %v, %q unexplored, traces %+v; want one, ranged over: %v", rule, res.Exhausted,
				res.Search.Unexplored, res.Counterexamples, ranged)
		}
	}
}

// TestVerifySearchAssume: the explicit search stops at an assume that the interpreter can't evaluate: a run may not go past it.
func TestVerifySearchAssume(t *testing.T) {
	prog, err := parse(t, `event e;
machine M { var bad: bool; start state A { entry { send this, e; } on e do { assume forall (i: int) :: i * i > 3; bad = true; } } }
init-condition forall (m: M) :: !m.bad;
invariant ok: forall (m: M) :: !m.bad;
Proof { prove ok; }
`)
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: 2 * time.Second, Machines: 1,
		Messages: 1, Depth: 3, SearchTimeout: searchTime, Explore: 1000})
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Counterexamples) > 0 || res.Exhausted || len(res.Search.Unexplored) == 0 {
		t.Errorf("traces %+v, model-checked %v, search %+v; want none, stopped at the assume", res.Counterexamples, res.Exhausted, res.Search)
	}
}

// TestVerifySearchSeqModel: the explicit search reads a seq's model (its length and array) into a seq, so an
// invariant over a seq that holds on every run gets no trace.
func TestVerifySearchSeqModel(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "seq.p", Text: `
event e;
machine M {
    var s: seq[int]; var n: int;
    start state A {
        entry { send this, e; }
        on e do { if (n < 2) { s += (sizeof(s), 5); n = n + 1; } send this, e; }
    }
}
init-condition forall (m: M) :: sizeof(m.s) == 0 && m.n == 0;
Theorem T {
    invariant fives: forall (m: M, i: int) :: 0 <= i && i < sizeof(m.s) ==> m.s[i] == 5;
    invariant short: forall (m: M) :: sizeof(m.s) <= 2;
}
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 4,
		Messages: 1, SearchTimeout: searchTime, Explore: 1000})
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range res.Counterexamples {
		if c.Induction == "" {
			t.Errorf("a trace breaks %s: %+v", c.What, c)
		}
	}
	if res.Search.Explored == 0 {
		t.Errorf("the explicit search visited nothing: %+v", res.Search)
	}
}

// TestVerifySearchEmptySet: a searched state's sets may hold none of their bounded keys, so init conditions asking
// for an empty set leave initial states, and both searches trace the bug (an explicit search that found no initial
// state doesn't count as covering its world).
func TestVerifySearchEmptySet(t *testing.T) {
	src := `
event e;
machine M {
    var s: set[int];
    start state A {
        entry { send this, e; }
        on e do { s += (1); send this, e; }
    }
}
init-condition forall (m: M) :: sizeof(m.s) == 0;
Theorem T { invariant no_one: forall (m: M) :: !(1 in m.s); }
Proof { prove T; }
`
	for _, explore := range []int{0, 1000} {
		if c := oneTrace(t, src, p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 3,
			Messages: 1, SearchTimeout: searchTime, Explore: explore}); c != nil && (c.Induction != "" || !c.Broken) {
			t.Errorf("explore %d: counterexample %+v, want a trace", explore, c)
		}
	}
}

// TestVerifySearchNoInitialState: the search names the worlds without an initial state, and with none in any says it
// checked nothing. A machine quantifier ranges over null, so "no machine is null" leaves none; "no peer is null" does.
func TestVerifySearchNoInitialState(t *testing.T) {
	const src = `
event e;
machine M {
    var peer: machine; var n: int;
    start state A { entry { send this, e; } on e do { n = n + 1; } }
}
init-condition forall (m: M) :: m.n == 0 && %s;
Theorem T { invariant small: forall (m: M) :: m.n < 2; }
Proof { prove T; }
`
	for _, tc := range []struct {
		name, init string
		empty      []int
	}{
		{"none", "(forall (x: machine) :: x != null)", []int{1, 2}},
		{"only worlds of two", "(exists (x: M) :: x != m)", []int{1}},
		{"every world", "m.peer == m", nil},
		{"never null", "m.peer != null", nil},
	} {
		for _, explore := range []int{0, 1000} {
			prog, err := p.Parse(p.Source{Name: "empty.p", Text: fmt.Sprintf(src, tc.init)})
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Strategy: p.StrategySearch, Machines: 2, Depth: 3,
				Messages: 1, SearchTimeout: searchTime, Explore: explore})
			if err != nil {
				t.Fatal(err)
			}
			if !slices.Equal(res.Search.Empty, tc.empty) || res.Search.Nothing() != (len(tc.empty) == 2) || res.OK() ||
				res.Exhausted && tc.empty != nil || len(res.Counterexamples) > 0 {
				t.Errorf("%s, explore %d: search %+v, counterexamples %+v; want empty %v", tc.name, explore, res.Search,
					res.Counterexamples, tc.empty)
			}
		}
	}
}

// TestVerifySearchNull: a searched world's null is none of its machines, for the explicit search and the unrolling: a
// send to it fails, an invariant over machine is checked at it, and a set, map or pure function can hold it.
func TestVerifySearchNull(t *testing.T) {
	const src = `
event e;
pure peer(m: machine): machine;
machine M {
    var q: machine; var n: int; var s: set[machine]; var f: map[int, machine];
    start state A { entry { %s } on e do { } }
}
init-condition forall (m: M) :: m.n == 0 && m.q == m && sizeof(m.s) == 0 && sizeof(m.f) == 0;
%s
Theorem T { invariant i: %s; }
Proof { prove T; }
`
	for _, tc := range []struct{ name, entry, init, inv, breaks string }{
		{"send to null", "q = null; send q, e;", "", "forall (m: M) :: m.n == 0", "the target isn't null"},
		{"send to itself", "send q, e;", "", "forall (m: M) :: m.n == 0", ""},
		{"invariant at null", "", "", "forall (x: machine) :: x is M", "invariant T_i"},
		{"null in a set", "q = null; s += (q);", "", "forall (m: M, x: machine) :: x in m.s ==> x is M", "invariant T_i"},
		{"null in a map", "q = null; f[1] = q;", "", "forall (m: M) :: !(1 in m.f)", "invariant T_i"},
		{"peers not null", "q = peer(this);", "init-condition forall (m: M) :: peer(m) != null;", "forall (m: M) :: m.q != null", ""},
		{"peers null", "q = peer(this);", "init-condition forall (m: M) :: peer(m) == null;", "forall (m: M) :: m.q != null", "invariant T_i"},
	} {
		for _, explore := range []int{0, 1000} {
			prog, err := p.Parse(p.Source{Name: "null.p", Text: fmt.Sprintf(src, tc.entry, tc.init, tc.inv)})
			if err != nil {
				t.Fatalf("%s: %v", tc.name, err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Strategy: p.StrategySearch, Machines: 2, Depth: 2,
				Messages: 1, SearchTimeout: searchTime, Explore: explore})
			if err != nil {
				t.Fatal(err)
			}
			var got []string
			for _, c := range res.Counterexamples {
				got = append(got, c.What)
				if !c.Broken && !c.Explicit {
					t.Errorf("%s, explore %d: %s not replayed to where it breaks: %s%s", tc.name, explore, c.What, c.Unplayed, c.Unbroken)
				}
			}
			if strings.Join(got, "; ") != tc.breaks || len(res.Search.Empty) > 0 {
				t.Errorf("%s, explore %d: breaks %q, want %q; search %+v", tc.name, explore, got, tc.breaks, res.Search)
			}
		}
	}
}

// TestVerifySearchTyped: a searched state's values are of their declared machine kinds or null, wherever they are held,
// as in a proof: no trace starts from a Node variable holding a Client.
func TestVerifySearchTyped(t *testing.T) {
	const src = `
event e;
pure next(m: machine): Node;
pure root(): Node;
machine Client { start state A { entry { } ignore e; } }
machine Node {
    var v: %s;
    start state A { entry (arg: Node) { assert !((arg as machine) is Client); } ignore e; }
}
Theorem T { invariant i: %s; }
Proof { prove T; }
`
	for _, tc := range []struct{ ty, inv string }{
		{"Node", "forall (n: Node) :: !(n.v is Client)"},
		{"(int, Node)", "forall (n: Node) :: !(n.v.1 is Client)"},
		{"set[Node]", "forall (n: Node, x: machine) :: (x as Node) in n.v ==> !(x is Client)"},
		{"map[Node, int]", "forall (n: Node, x: machine) :: (x as Node) in n.v ==> !(x is Client)"},
		{"map[Node, Node]", "forall (n: Node, x: Node) :: x in n.v ==> !(n.v[x] is Client)"},
		{"map[int, Node]", "forall (n: Node) :: 1 in n.v ==> !(n.v[1] is Client)"},
		{"seq[Node]", "forall (n: Node) :: sizeof(n.v) > 0 ==> !(n.v[0] is Client)"},
		{"map[int, seq[Node]]", "forall (n: Node) :: (1 in n.v && sizeof(n.v[1]) > 0) ==> !(n.v[1][0] is Client)"},
		{"set[(int, Node)]", "forall (n: Node, x: machine) :: (1, x as Node) in n.v ==> !(x is Client)"},
		{"int", "forall (m: machine) :: !(next(m) is Client)"},
		{"int", "!(root() is Client)"},
	} {
		for _, explore := range []int{0, 200} {
			prog, err := p.Parse(p.Source{Name: "typed.p", Text: fmt.Sprintf(src, tc.ty, tc.inv)})
			if err != nil {
				t.Fatalf("%s: %v", tc.ty, err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Strategy: p.StrategySearch, Machines: 2, Depth: 1,
				Messages: 1, SearchTimeout: 2 * time.Second, Explore: explore, Initial: 20})
			if err != nil {
				t.Fatal(err)
			}
			for _, c := range res.Counterexamples {
				t.Errorf("%s, explore %d: %s (%s) breaks from an ill-typed state: %+v", tc.ty, explore, c.What, tc.inv, c.Steps[0])
			}
			if len(res.Search.Unknown) > 0 || len(res.Search.Empty) > 0 || explore > 0 && res.Search.Explored == 0 {
				t.Errorf("%s, explore %d: not searched: %+v", tc.ty, explore, res.Search)
			}
		}
	}
}

// TestVerifySearchRing: both searches trace the ring tutorial's leader election where a server wins on a smaller
// vote, though its init conditions say no server's neighbour is null.
func TestVerifySearchRing(t *testing.T) {
	prog := mutated(t, "pogo/tutorial/3_RingLeaderVerification", "PSrc/System.p", "if (n.voteFor == this)", "if (le(n.voteFor, this))")
	for _, explore := range []int{0, 10000} {
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 4, Strategy: p.StrategySearch, Machines: 3, Depth: 3,
			Messages: 1, SearchTimeout: 30 * time.Second, Explore: explore})
		if err != nil {
			t.Fatal(err)
		}
		if !slices.ContainsFunc(res.Counterexamples, func(c p.Counterexample) bool {
			return c.What == "invariant lemmas_LeaderMax" && len(c.Steps) == 4 && (c.Explicit || c.Broken)
		}) {
			t.Errorf("explore %d: counterexamples %+v, search %+v; want LeaderMax broken in 3 steps", explore, res.Counterexamples, res.Search)
		}
	}
}

// TestVerifySearchUnstarted: an induction search in worlds too small for any state its step runs from says so,
// instead of counting the step as searched.
func TestVerifySearchUnstarted(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "unstarted.p", Text: `
event e;
machine M {
    var n: int;
    start state A { entry { send this, e; } on e do { n = n + 1; } }
}
init-condition forall (m: M) :: m.n == 0;
init-condition exists (a: M, b: M) :: a != b;
Theorem T {
    invariant two: exists (a: M, b: M) :: a != b;
    invariant small: forall (m: M) :: m.n < 2;
}
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	for n, want := range map[int]int{1: 0, 2: 1} {
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: time.Second, Strategy: p.StrategyProofFirst,
			Machines: n, Depth: 2, Messages: 1, SearchTimeout: searchTime})
		if err != nil {
			t.Fatal(err)
		}
		if res.Search.Induction != want || (len(res.Search.Unstarted) > 0) != (want == 0) {
			t.Errorf("%d machines: search %+v; want %d steps searched, the rest unstarted", n, res.Search, want)
		}
	}
}

// oneTrace verifies src, which should give exactly one counterexample, and returns it (nil, failing t, otherwise).
func oneTrace(t *testing.T, src string, o p.VerifyOptions) *p.Counterexample {
	t.Helper()
	prog, err := p.Parse(p.Source{Name: t.Name() + ".p", Text: src})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), o)
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Counterexamples) != 1 {
		t.Errorf("counterexamples %+v, search %+v: want one", res.Counterexamples, res.Search)
		return nil
	}
	return &res.Counterexamples[0]
}

// TestVerifySearchQuantifiedInits: init conditions quantified over ints, which the solver seldom finds models of, still
// leave the explicit search initial states to start from, so a mutation of these programs has a trace.
func TestVerifySearchQuantifiedInits(t *testing.T) {
	for _, c := range []struct {
		name, dir, file, old, new, what string
	}{
		// the occurrence table is fixed at Init by a recurrence over nested maps
		{"Majority", "pogo/search", "Majority.p", "cnt = cnt + 1;", "cnt = cnt - 1;", "invariant Inv_cand"},
		// four maps whose domains are Proc
		{"cf1s-folklore", "pogo/search", "cf1s_folklore.p", "nSnt1 = nSnt1 + 1;\n                    contrib[self] = 1;",
			"nSnt1 = nSnt1 + 1;", "invariant TypeOK_counts"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			prog := mutated(t, c.dir, c.file, c.old, c.new)
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 2 * time.Second, Machines: 1,
				Depth: 2, Messages: 1, SearchTimeout: 30 * time.Second, Explore: 100000}) // Majority has a query that takes it all
			if err != nil {
				t.Fatal(err)
			}
			if !slices.ContainsFunc(res.Counterexamples, func(x p.Counterexample) bool {
				return x.What == c.what && x.Induction == "" && x.Broken
			}) {
				t.Errorf("no trace breaking %s: %+v; search %+v", c.what, res.Counterexamples, res.Search)
			}
		})
	}
}

// TestVerifySearchEagerInstances: MCEWD687a's one initial state is fixed by init conditions over Proc and the edges;
// instantiated there up front, the search shows there's no other within the default budget and exhausts its states.
func TestVerifySearchEagerInstances(t *testing.T) {
	t.Parallel()
	prog := mutated(t, "pogo/search", "EWD687a.p", "", "")
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 8, Timeout: time.Second, Machines: 1,
		SearchTimeout: searchTime, Explore: 100000})
	if err != nil {
		t.Fatal(err)
	}
	if !res.Search.Exhausted {
		t.Errorf("search not exhausted: %+v", res.Search)
	}
}

// TestVerifyRaisedFailure: a raise in a function runs in two states, so its two obligations share a position; the
// interpreter names the one a trace breaks, which stops that proof.
func TestVerifyRaisedFailure(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "raise.p", Text: `
event e; event go2; event r;
machine M {
    var n: int;
    fun kick() { raise r; }
    start state A {
        entry { send this, e; }
        on e do { n = n + 1; if (n > 2) { goto B; } else { send this, e; } }
        on r do { send this, e; }
    }
    state B {
        entry { send this, go2; }
        on go2 do { kick(); }
    }
}
init-condition forall (a: M) :: a.n == 0;
Theorem T { invariant t: forall (a: M) :: a.n >= 0; }
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 20 * time.Second, Machines: 1, Explore: 1000})
	if err != nil {
		t.Fatal(err)
	}
	const what = "M handles raised r in B"
	if !slices.ContainsFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.What == what }) {
		t.Fatalf("no trace breaking %q: %+v", what, res.Counterexamples)
	}
	if !slices.ContainsFunc(res.Failures(), func(o p.Obligation) bool { return o.What == what && o.Verdict == p.Refuted }) {
		t.Errorf("%q not refuted: %+v", what, res.Failures())
	}
}

// TestVerifyFailureOneCommand: a runtime failure one sound command rules out holds, though another command can't
// prove it; a command with a goal not proved rules out nothing.
func TestVerifyFailureOneCommand(t *testing.T) {
	const src = `
event e;
machine M {
    var a: map[int, int];
    var x: int;
    start state A {
        entry { send this, e; }
        on e do { a[0] = a[0] + 1; x = x + 1; send this, e; }
    }
}
init-condition forall (m: M) :: 0 in m.a && m.x == 0;
Theorem Dom { invariant key: forall (m: M) :: 0 in m.a; }
Theorem X { invariant nat: forall (m: M) :: m.x >= 0; }
Theorem Bad { invariant small: forall (m: M) :: m.x < 1; }
`
	for _, tc := range []struct {
		name, proofs string
		ok           bool
	}{
		{"sound", "Proof { prove Dom; } Proof { prove X; }", true},
		{"unsound", "Proof { prove Dom, Bad; } Proof { prove X; }", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			prog, err := p.Parse(p.Source{Name: "one.p", Text: src + tc.proofs})
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second})
			if err != nil {
				t.Fatal(err)
			}
			key := slices.ContainsFunc(res.Failures(), func(o p.Obligation) bool { return o.What == "the map has the key" })
			if res.OK() != tc.ok || key == tc.ok {
				t.Errorf("ok %v, map key failure %v; failures %+v", res.OK(), key, res.Failures())
			}
		})
	}
}

// TestVerifyStrategies: each strategy proves, searches, or both, as it says; proof-first's search sees only what the
// finished proof left, and search proves nothing but still model-checks.
func TestVerifyStrategies(t *testing.T) {
	src := func(inv string) string {
		return `
machine M {
    var first: int;
    var x: int;
    start state A { entry { x = x + 1; } }
}
init-condition forall (m: M) :: 0 <= m.first && m.first < 3 && m.x == m.first;
Theorem T {
    invariant up: forall (m: M) :: m.x >= m.first;
    invariant bad: ` + inv + `;
}
Proof { prove T; }
`
	}
	holds := src("forall (m: M) :: m.x == m.first || m.x == m.first + 1") // true but not inductive
	broken := src("forall (m: M) :: m.x == m.first")
	o := p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 2, Messages: 1,
		SearchTimeout: searchTime, Explore: 1000}
	for _, tc := range []struct {
		name     string
		src      string
		strategy p.Strategy
		proved   bool // up proved
		searched bool // the search ran
		trace    bool // a trace breaks bad
		checked  bool // model-checked
	}{
		{"race holds", holds, p.StrategyRace, true, true, false, true},
		{"proof holds", holds, p.StrategyProof, true, false, false, false},
		{"proof-first holds", holds, p.StrategyProofFirst, true, true, false, true},
		{"search holds", holds, p.StrategySearch, false, true, false, true},
		{"race broken", broken, p.StrategyRace, true, true, true, false},
		{"proof broken", broken, p.StrategyProof, true, false, false, false},
		{"proof-first broken", broken, p.StrategyProofFirst, true, true, true, false},
		{"search broken", broken, p.StrategySearch, false, true, true, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			prog, err := p.Parse(p.Source{Name: "strategy.p", Text: tc.src})
			if err != nil {
				t.Fatal(err)
			}
			o := o
			o.Strategy = tc.strategy
			res, err := prog.Verify(t.Context(), o)
			if err != nil {
				t.Fatal(err)
			}
			if res.OK() {
				t.Fatal("verified: bad isn't inductive")
			}
			if got := slices.Contains(res.Results[0].Proved, "T_up"); got != tc.proved {
				t.Errorf("up proved %v, want %v", got, tc.proved)
			}
			for _, ob := range res.Failures() {
				switch {
				case tc.strategy == p.StrategySearch && ob.Verdict != p.Unchecked:
					t.Errorf("%s at %s: %s, want unchecked", ob.What, ob.Step, ob.Verdict)
				case tc.strategy != p.StrategySearch && ob.Verdict == p.Unchecked:
					t.Errorf("%s at %s: unchecked", ob.What, ob.Step)
				case tc.strategy != p.StrategyRace && ob.Verdict == p.Refuted: // only the race stops a check
					t.Errorf("%s at %s: refuted", ob.What, ob.Step)
				}
			}
			if got := res.Search.Explored > 0; got != tc.searched {
				t.Errorf("searched %v (%+v), want %v", got, res.Search, tc.searched)
			}
			trace := slices.ContainsFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.Induction == "" })
			if trace != tc.trace || res.Exhausted != tc.checked {
				t.Errorf("trace %v, model-checked %v; want %v, %v (%+v)", trace, res.Exhausted, tc.trace, tc.checked,
					res.Counterexamples)
			}
			if tc.strategy == p.StrategySearch && len(res.Unproven) > 0 {
				t.Errorf("unproven %v: search checks premises", res.Unproven)
			}
		})
	}
	o.Strategy, o.Machines = p.StrategySearch, 0
	prog, err := p.Parse(p.Source{Name: "strategy.p", Text: holds})
	if err != nil {
		t.Fatal(err)
	}
	if _, err := prog.Verify(t.Context(), o); err == nil {
		t.Error("search with no world: no error")
	}
}

// TestVerifySearchNullHint: a counterexample to induction from a state with null in a set or a map's keys names the
// variable and the invariant ruling it out; with that invariant, the proof goes through.
func TestVerifySearchNullHint(t *testing.T) {
	const src = `
event eBoarded: (c: Car);
event eStep: Person;
machine Person { start state S { ignore eBoarded; } }
machine Car {
    var load: %s;
    start state Open { on eStep do (q: Person) { if (q in load) { send q, eBoarded, (c = this,); } } }
}
init-condition forall (c: Car) :: sizeof(c.load) == 0;
Lemma cars {
    invariant boarded_to: forall (e: eBoarded, m: machine) :: sent e && e targets m ==> m is Person;
    invariant loading: %s;
}
Proof P { prove cars; }
`
	const vacuous = "forall (c: Car, q: Person) :: q in c.load ==> q != default(Person)"
	const want = "Car(1).load holds null; if it never does, add invariant forall (c: Car) :: !(default(Person) in c.load);"
	for _, typ := range []string{"set[Person]", "map[Person, int]"} {
		for _, inv := range []string{vacuous, "forall (c: Car) :: !(default(Person) in c.load)"} {
			prog, err := p.Parse(p.Source{Name: "hint.p", Text: fmt.Sprintf(src, typ, inv)})
			if err != nil {
				t.Fatal(err)
			}
			// the vacuous invariant leaves the send unknown: the timeout is what the search waits for
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Machines: 1, Depth: 2, Messages: 3,
				SearchTimeout: searchTime, Timeout: time.Second})
			if err != nil {
				t.Fatal(err)
			}
			i := slices.IndexFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.Induction != "" })
			switch {
			case inv == vacuous && (i < 0 || res.Counterexamples[i].Hint != want):
				t.Errorf("%s: counterexamples %+v, want one to induction with hint %q", typ, res.Counterexamples, want)
			case inv != vacuous && (!res.OK() || len(res.Counterexamples) > 0):
				t.Errorf("%s, with the hint: not proved, counterexamples %+v", typ, res.Counterexamples)
			}
		}
	}
}

// TestVerifySearchPureOfSets: the explicit search asks the solver for a pure function's value at sets of any type, empty
// or not.
func TestVerifySearchPureOfSets(t *testing.T) {
	for _, c := range []struct{ name, set, fill string }{
		{"empty set of ints", "set[int]", ""},
		{"empty set of sets", "set[set[int]]", ""},
		{"empty set of sets of machines", "set[set[M]]", ""},
		{"empty set of machines", "set[M]", ""},
		{"ints", "set[int]", "s += (3); s += (-1);"},
		{"machines", "set[M]", "s += (this);"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			prog, err := p.Parse(p.Source{Name: "sets.p", Text: fmt.Sprintf(`
machine M { var x: int; start state S { entry { var s: %[1]s; %[2]s x = g(s); } } }
pure g(s: %[1]s): int;
init-condition forall (m: M) :: m.x == 1;
invariant ok: forall (m: M) :: m.x == 1;
`, c.set, c.fill)})
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 2 * time.Second,
				Machines: 1, Depth: 1, Messages: 1, SearchTimeout: searchTime, Explore: 1000})
			if err != nil {
				t.Fatal(err)
			}
			if res.Search.Explored == 0 {
				t.Error("nothing explored")
			}
			for _, why := range res.Search.Unexplored {
				if !strings.Contains(why, "takes one model's values") {
					t.Errorf("stopped: %s", why)
				}
			}
		})
	}
}

// TestVerifyReplayFormat: a trace confirms only what format gives in a run, not the text that the solver made up, in both searches.
func TestVerifyReplayFormat(t *testing.T) {
	for _, c := range []struct {
		name, code     string
		broken, search bool // search: the explicit one goes past it
	}{
		{"a text that it gives", `assert format("{0}-{1}", 1, "a") == "1-a";`, false, true},
		{"a text that it doesn't give", `assert format("{0}-{1}", 1, "a") != "1-a";`, true, true},
		{"a text that is only printed", `print format("{0} {1}", this, s); assert false;`, true, false},
		{"a text that a set gives", `s += (1); assert format("{0}", s) != "";`, false, false},
		{"a text that a set doesn't give", `s += (1); assert format("{0}", s) == "";`, true, false},
	} {
		for _, explore := range []int{0, 1000} {
			t.Run(fmt.Sprintf("%s, explore %d", c.name, explore), func(t *testing.T) {
				t.Parallel()
				prog, err := p.Parse(p.Source{Name: "format.p", Text: `machine Main { start state S { entry { var s: set[int]; ` + c.code + ` } } }
invariant holds: true;`})
				if err != nil {
					t.Fatal(err)
				}
				res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 2 * time.Second,
					Machines: 1, Depth: 2, Messages: 1, SearchTimeout: searchTime, Explore: explore})
				if err != nil {
					t.Fatal(err)
				}
				broken := slices.ContainsFunc(res.Counterexamples, func(x p.Counterexample) bool { return x.Replayed && x.Broken })
				if broken != c.broken {
					t.Errorf("broken %v, want %v: %+v", broken, c.broken, res.Counterexamples)
				}
				if explore > 0 && c.search != (len(res.Search.Unexplored) == 0) {
					t.Errorf("unexplored %q, want none: %v", res.Search.Unexplored, c.search)
				}
			})
		}
	}
}

// TestVerifyEntersWith: both searches say what a machine enters a state with, if the entry takes something.
func TestVerifyEntersWith(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "enters.p", Text: `machine M { start state S { entry (m: M) { goto T, 5; } } state T { entry (n: int) { goto U; } }
  state U { entry { assert false; } } }
invariant holds: true;`})
	if err != nil {
		t.Fatal(err)
	}
	for _, explore := range []int{0, 1000} {
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 2 * time.Second,
			Machines: 1, Depth: 3, Messages: 1, SearchTimeout: searchTime, Explore: explore})
		if err != nil {
			t.Fatal(err)
		}
		i := slices.IndexFunc(res.Counterexamples, func(x p.Counterexample) bool { return x.Induction == "" && len(x.Steps) == 4 })
		if i < 0 {
			t.Fatalf("explore %d: no trace: %+v", explore, res.Counterexamples)
		}
		var did []string
		for _, st := range res.Counterexamples[i].Steps[1:] {
			did = append(did, st.Action)
		}
		got := strings.Join(did, ", ")
		if !strings.HasPrefix(got, "M(1) enters S with ") || !strings.HasSuffix(got, ", M(1) enters T with 5, M(1) enters U") {
			t.Errorf("explore %d: %s", explore, got)
		}
	}
}

// TestVerifyReplayNew: a trace that makes a machine is replayed, but not where the model took one no run could have made
// there: in the model all are there from the start.
func TestVerifyReplayNew(t *testing.T) {
	for _, c := range []struct{ name, src, unplayed string }{
		{"made", `machine Main { start state S { entry { var b: B; b = new B(); send b, eGo; } ignore eGo; } }
machine B { start state S { on eGo do { assert false, "wrong"; } } }`, ""},
		{"made with a payload", `machine Main { start state S { entry { send new B(5), eGo; } ignore eGo; } }
machine B { var n: int; start state S { entry (k: int) { n = k; } on eGo do { assert n != 5, "wrong"; } } }`, ""},
		{"held by a variable written before it is read", `machine Main { var b: B; start state S { entry { b = new B(); send b, eGo; } ignore eGo; } }
machine B { start state S { on eGo do { assert false, "wrong"; } } }
init-condition forall (m: Main, b: B) :: m.b == b;`, ""},
		{"started with something else", `machine Main { start state S { entry { send new B(5), eGo; } ignore eGo; } }
machine B { var n: int; start state S { entry (k: int) { n = k; } on eGo do { assert n == 5, "wrong"; } } }`, "B(2), which already ran"},
		{"made twice", `machine Main { start state S { entry { var a: B; var b: B; a = new B(); b = new B(); assert a != b, "wrong"; } ignore eGo; } }
machine B { start state S { ignore eGo; } }`, "gives B(2), which an earlier new made"},
		{"held before", `machine Main { var old: B; start state S { entry { var b: B; b = new B(); assert b != old, "wrong"; } ignore eGo; } }
machine B { start state S { ignore eGo; } }`, "it reads Main(1).old, which held B(2) before a new made it"},
		{"in a local before", `machine Main { var old: B; start state S { entry { var o: B; o = old; assert o != new B(), "wrong"; } ignore eGo; } }
machine B { start state S { ignore eGo; } }`, "gives B(2), which the run knew before"},
		{"its start's argument", `machine Main { start state S { entry (o: B) { assert o != new B(), "wrong"; } ignore eGo; } }
machine B { start state S { ignore eGo; } }`, "gives B(2), which the run knew before"},
		{"a pure function's value", `pure last(): B;
machine Main { start state S { entry { var o: B; o = last(); assert o != new B(), "wrong"; } ignore eGo; } }
machine B { start state S { ignore eGo; } }`, "gives B(2), which the run knew before"},
		{"sent to before", `machine Main { var old: B; start state S { entry { var o: B; o = old; send o, eGo; assert o != new B(), "wrong"; } ignore eGo; } }
machine B { start state S { ignore eGo; } }`, "gives B(2), which an earlier event went to or carried"},
		{"ran before", `event eHi: B; pure boss(): Main;
machine Main { start state S { entry { } on eHi do (x: B) { assert x != new B(), "wrong"; } ignore eGo; } }
machine B { start state S { entry { send boss(), eHi, this; } ignore eGo; } }
init-condition boss() != default(Main);`, "gives B(2), which already ran"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			prog, err := p.Parse(p.Source{Name: "new.p", Text: "event eGo;\n" + c.src + "\ninvariant holds: true;"})
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 2 * time.Second,
				Machines: 2, Depth: 3, Messages: 2, SearchTimeout: searchTime})
			if err != nil {
				t.Fatal(err)
			}
			i := slices.IndexFunc(res.Counterexamples, func(x p.Counterexample) bool { return x.What == "assertion" && x.Induction == "" })
			if i < 0 {
				t.Fatalf("no trace: %+v; search %+v", res.Counterexamples, res.Search)
			}
			x := res.Counterexamples[i]
			if x.Replayed != (c.unplayed == "") || x.Broken != x.Replayed || !strings.Contains(x.Unplayed, c.unplayed) {
				t.Errorf("replayed %v, broken %v, %q; want %q", x.Replayed, x.Broken, x.Unplayed, c.unplayed)
			}
		})
	}
}
