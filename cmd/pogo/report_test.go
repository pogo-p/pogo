package main

import (
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
)

// TestSearchReportSharedTrace: a trace that breaks two rules is printed once, and other steps, or the same ones to
// another verdict, keep theirs.
func TestSearchReportSharedTrace(t *testing.T) {
	steps := func(last string) []p.Step {
		return []p.Step{{State: []string{"Bank(1) Open"}}, {Action: last}}
	}
	at := func(line int) p.Pos { return p.Pos{File: "shop.p", Line: line, Col: 1} }
	r := &p.VerifyResult{Search: p.Search{Machines: 1}, Counterexamples: []p.Counterexample{
		{What: "invariant one", At: at(1), Steps: steps("charge"), Unplayed: "why"},
		{What: "assertion", At: at(2), Steps: steps("charge"), Unplayed: "why"},
		{What: "invariant two", At: at(3), Steps: steps("refund"), Unplayed: "why"},
		{What: "invariant three", At: at(4), Steps: steps("charge"), Induction: "Bank.Open entry", Unplayed: "why"},
	}}
	var b strings.Builder
	searchReport(&b, r)
	got := b.String()
	for want, n := range map[string]int{
		"COUNTEREXAMPLE ": 3, "NOT INDUCTIVE ": 1, "NOT REPLAYED": 3, "1. charge": 2, "1. refund": 1,
		"COUNTEREXAMPLE shop.p:2:1: assertion breaks after 1 step (0 machines)\n     the same steps as for shop.p:1:1 above\n": 1,
	} {
		if strings.Count(got, want) != n {
			t.Errorf("%q isn't there %d times:\n%s", want, n, got)
		}
	}
}

// TestLintHelp: lint's help says what it finds in P, beside the Go analyzers.
func TestLintHelp(t *testing.T) {
	var out, errs strings.Builder
	run(t.Context(), []string{"lint", "--help"}, &out, &errs)
	for _, want := range []string{"pogo lint shop.p", "never handles", "ctxroot"} {
		if got := out.String() + errs.String(); !strings.Contains(got, want) {
			t.Errorf("no %q in:\n%s", want, got)
		}
	}
}

// TestVerifyStopsBeatenWorlds: both of the shop's rules break in 2 machines, so the search doesn't finish those of 3;
// a rule that never breaks keeps them going.
func TestVerifyStopsBeatenWorlds(t *testing.T) {
	args := append(vset("timeout=1s", "machines=3", "depth=4", "explore=0", "search-timeout=1m"), "-f", "json")
	runVariants(t, example(t, "p/shop"), []variant{
		{"both break", "b.charges <= 1;", "b.charges < 1;", args, 1, `"Reached":[4,4,-1]`},
		{"one holds", "invariant chargedOnce", "invariant idle: forall (b: Bank) :: b.charges < 100;\ninvariant chargedOnce",
			args, 1, `"Reached":[4,4,4]`},
	})
}

// TestVerifyReplaysNew: pogo confirms the quick start's trace, in which the shop makes the bank.
func TestVerifyReplaysNew(t *testing.T) {
	runVariants(t, example(t, "p/shop"), []variant{
		{"shop", "", "", vset("timeout=1s", "machines=2", "depth=4", "explore=0"), 1, "replayed: the interpreter runs these steps"},
	})
}

// TestVerifyReplaysFailure: a trace to a step that fails, here a send to null, says so; one to a broken invariant names that.
func TestVerifyReplaysFailure(t *testing.T) {
	const replayed = "the interpreter runs these steps to the same states, and the "
	runVariants(t, `
event eGo;
machine M { var peer: machine; start state S { entry { send peer, eGo; } ignore eGo; } }
invariant one: forall (m: M) :: m.peer != null;
`, []variant{
		{"a failure", "m.peer != null;", "m is M;", vset("machines=1", "depth=1", "explore=0"), 1, replayed + "last one fails\n"},
		{"an invariant", "send peer, eGo;", "", vset("machines=1", "depth=1", "explore=0"), 1, replayed + "invariant fails in the last\n"},
	})
}

// TestVerifyKeepsTraceUnderFalsePremise: an assertion proved only by assuming a rule that breaks still fails, in more
// machines than the rule takes to break: its trace is printed too.
func TestVerifyKeepsTraceUnderFalsePremise(t *testing.T) {
	runVariants(t, `
event eGo;
machine M { var x: int; start state S { entry { x = -1; } on eGo do { assert x >= 0; } } }
machine N { start state I { entry { var m: M; m = new M(); send m, eGo; } ignore eGo; } }
init-condition forall (m: M) :: m.x == 0;
Lemma L { invariant nonneg: forall (m: M) :: m.x >= 0; }
Proof P { prove L; prove default using L; }
`, []variant{{"premise", "", "", vset("machines=2", "depth=4", "explore=0"), 1, "assertion breaks after 3 steps (2 machines)"}})
}
