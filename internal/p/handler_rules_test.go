package p_test

import (
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// TestVerifyRulesInHandlers: a rule in the middle of a handler reads what the handler did so far. Each program holds with is,
// and fails with isnt: the proof says so without the search, and the interpreter agrees.
func TestVerifyRulesInHandlers(t *testing.T) {
	t.Parallel()
	const zero = "\ninit-condition forall (m: M) :: m.x == 0;\ninvariant zero: forall (m: M) :: m.x == 0;\n"
	for _, tc := range []struct {
		name, src, is, isnt string
	}{
		{"a variable", `machine M { var x: int; start state S { entry { x = 1; assert RULE; x = 0; } } }`,
			"forall (m: M) :: m == this ==> m.x == 1", "forall (m: M) :: m.x == 0"},
		{"a variable one path wrote", `machine M { var x: int; start state S { entry { if ($) { x = 2; } assert RULE; x = 0; } } }`,
			"forall (m: M) :: m.x == 0 || m == this && m.x == 2", "forall (m: M) :: m.x == 0"},
		{"in a function", `machine M { var x: int; start state S { entry { x = 1; look(); x = 0; } } fun look() { assert RULE; } }`,
			"exists (m: M) :: m.x == 1", "forall (m: M) :: m.x == 0"},
		{"a pure function's", `pure ones(): bool = exists (m: M) :: m.x == 1;
machine M { var x: int; start state S { entry { x = 1; assert RULE; x = 0; } } }`, "ones()", "!ones()"},
		{"in a spec", `event eTell; machine M { var x: int; start state S { entry { x = 1; announce eTell; x = 0; } ignore eTell; } }
spec W observes eTell { start state S { on eTell do { assert RULE; } } }`, "exists (m: M) :: m.x == 1", "forall (m: M) :: m.x == 0"},
		{"a loop's", `machine M { var x: int; start state S { entry { var i: int; var s: seq[int]; s += (0, 5); x = 1;
  foreach (i in s) invariant RULE; { } x = 0; } } }`,
			"forall (m: M) :: m == this ==> m.x == 1", "forall (m: M) :: m == this ==> m.x == 0"},
		{"after a receive", `event eGo; machine M { var x: int; start state S { defer eGo;
  entry { send this, eGo; receive { case eGo: { x = 1; assert RULE; x = 0; } } } } }`,
			"forall (m: M) :: m == this ==> m.x == 1", "forall (m: M) :: m.x == 0"},
		{"that it waits no more", `event eGo; machine M { var x: int; start state S { defer eGo;
  entry { send this, eGo; receive { case eGo: { assert RULE; } } } } }`,
			"!(waiting this)", "waiting this for eGo"},
		{"an assumption", `machine M { var x: int; start state S { entry { x = 1; assume exists (m: M) :: m.x == 1; assert RULE; x = 0; } } }`,
			"x == 1", "x == 2"},
		{"the event it takes", `event eGo; machine M { var x: int; start state S { entry { send this, eGo; } on eGo do { assert RULE; } } }
invariant one: forall (e: eGo, f: eGo, m: M) :: inflight e && inflight f && e targets m && f targets m ==> e == f;
invariant after: forall (e: eGo, m: M) :: inflight e && e targets m ==> started m;`,
			"forall (e: eGo) :: inflight e ==> !(e targets this)", "exists (e: eGo) :: inflight e && e targets this"},
	} {
		for _, rule := range []string{tc.is, tc.isnt} {
			t.Run(tc.name+"/"+rule, func(t *testing.T) {
				t.Parallel()
				for _, how := range []p.Strategy{p.StrategyProof, p.StrategySearch} {
					if how == p.StrategySearch && strings.Contains(tc.src, "invariant RULE") {
						continue // a run doesn't check a loop's
					}
					prog, err := parse(t, strings.Replace(tc.src, "RULE", rule, 1)+zero)
					if err != nil {
						t.Fatal(err)
					}
					res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: how, Workers: 2, Timeout: 5 * time.Second,
						Machines: 1, Messages: 1, SearchTimeout: searchTime, Explore: 1000})
					if err != nil {
						t.Fatal(err)
					}
					holds := res.OK()
					if how == p.StrategySearch {
						holds = len(res.Counterexamples) == 0
					}
					if holds != (rule == tc.is) {
						t.Errorf("%s: holds is %v, want %v: %v", how, holds, rule == tc.is, failures(res))
					}
				}
			})
		}
	}
}

// TestVerifyWaitingInRecursion: past verify.unroll calls deep, one wait stands for each receive of a recursion. The proof may only
// use what all of them take, and a wait after another may be in another receive.
func TestVerifyWaitingInRecursion(t *testing.T) {
	t.Parallel()
	const src = `event eA; event eB; event eC;
pure pick(): M;
machine M {
  start state S { defer eA, eB, eC; entry { send this, eA; down(20); } }
  fun down(k: int) {
    if (k > 0) { down(k - 1); k = 0; }
    else { receive { case eA: { } } receive { case eB: { } case eC: { } } }
  }
}
machine N { var w: M; start state S { entry { w = pick(); assume waiting w for eA; } } }
init-condition forall (n: N) :: n.w == default(M);
invariant started: forall (n: N) :: n.w != default(M) ==> started n.w;
`
	const deep = "M.S receive inside down at "
	for _, tc := range []struct{ rule, unproved string }{ // the step where it isn't
		{"forall (m: M) :: waiting m ==> !(waiting m for eNever)", ""},
		{"forall (m: M) :: waiting m ==> waiting m for eB", "M.S entry: "},
		{"forall (m: M) :: waiting m ==> waiting m for eA && waiting m for eB", "M.S entry: "},
		{"forall (n: N) :: n.w != default(M) && waiting n.w ==> waiting n.w for eA", deep}, // so once, but not after eA
	} {
		t.Run(tc.rule, func(t *testing.T) {
			t.Parallel()
			prog, err := parse(t, "event eNever;\n"+src+"invariant rule: "+tc.rule+";\n")
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategyProof, Workers: 2, Timeout: 2 * time.Second, Unroll: 8})
			if err != nil {
				t.Fatal(err)
			}
			fails := slices.ContainsFunc(failures(res), func(f string) bool {
				return strings.HasPrefix(f, tc.unproved) && strings.Contains(f, "invariant rule")
			})
			if fails != (tc.unproved != "") {
				t.Errorf("unproved is %v, want it %q: %v", fails, tc.unproved, failures(res))
			}
		})
	}
}
