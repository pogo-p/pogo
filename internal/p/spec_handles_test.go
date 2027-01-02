package p_test

import (
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// TestVerifySpecHandles: a spec that sees an event which its state has no handler for fails the run, as check and P's checker say: no
// proof of the program holds, and both searches have the trace. One that ignores it, or sees it only where it has a handler, is proved.
func TestVerifySpecHandles(t *testing.T) {
	t.Parallel()
	const idle = "start state Idle { }"
	const once = "start state Idle { on eSeen goto Done; } state Done { }"
	for _, c := range []struct{ name, does, states, fails string }{
		{"announced", "announce eSeen;", idle, "Idle"},
		{"sent", "send this, eSeen;", idle, "Idle"},
		{"of a variable", "ev = eSeen; announce ev;", idle, "Idle"},
		{"in a function", "tell();", idle, "Idle"},
		{"in a loop", "while (n < 2) { n = n + 1; announce eSeen; }", once, "Done"},
		{"after a goto", "announce eSeen; announce eSeen;", once, "Done"},
		{"on a choice", "if ($) { announce eSeen; }", idle, "Idle"},
		{"ignored", "announce eSeen; announce eSeen;", "start state Idle { ignore eSeen; }", ""},
		{"handled", "announce eSeen;", once, ""},
		{"not reached", "if (n > 0) { announce eSeen; }", idle, ""},
		{"halt", "announce halt;", idle, ""}, // the spec halts
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			src := `event eSeen;
machine M { var n: int; var ev: event; start state S { entry { ` + c.does + ` } ignore eSeen; } fun tell() { announce eSeen; } }
spec Sees observes eSeen, halt { ` + c.states + ` }
spec Other observes eSeen { start state S { ignore eSeen; } }
pure m(): M;
axiom forall (x: M) :: x == m();
init-condition forall (x: M) :: x.n == 0;
invariant seen: !started m() ==> Sees is Idle && m().n == 0;
Proof { prove seen; }
Proof { prove default using seen; }
test run [main=M]: assert Sees, Other in { M };
`
			prog := program(t, src)
			if r := prog.Check(t.Context(), prog.Tests[0], p.Options{Exhaustive: true, Workers: 1, MaxSteps: 50}); (r.Bug != nil) != (c.fails != "") {
				t.Errorf("check: %+v", r.Bug)
			}
			for _, o := range []p.VerifyOptions{{Strategy: p.StrategyProof}, {Strategy: p.StrategySearch, Explore: 1000}, {Strategy: p.StrategySearch, Depth: 2}} {
				o.Workers, o.Timeout, o.Machines, o.Messages, o.SearchTimeout, o.Unroll = 2, 5*time.Second, 1, 1, 20*time.Second, 3
				res, err := prog.Verify(t.Context(), o)
				if err != nil {
					t.Fatal(err)
				}
				failed := func(what string) bool {
					return strings.HasSuffix(what, " never receives eSeen in "+c.fails)
				}
				found := slices.ContainsFunc(res.Failures(), func(f p.Obligation) bool { return failed(f.What) })
				if o.Strategy == p.StrategySearch {
					found = slices.ContainsFunc(res.Counterexamples, func(x p.Counterexample) bool { return failed(x.What) && x.Broken })
				}
				if found != (c.fails != "") || c.fails == "" && !res.OK() && o.Strategy == p.StrategyProof {
					t.Errorf("%+v: found %v: %+v %+v", o, found, res.Failures(), res.Counterexamples)
				}
			}
		})
	}
}

// TestObservesTwice: P's observes is a set, so a spec sees an event once, however often it is named there.
func TestObservesTwice(t *testing.T) {
	t.Parallel()
	for observes, does := range map[string]string{"eSeen": "announce eSeen;", "eSeen, halt, eSeen": "announce eSeen;", "eSeen, eSeen": "send this, eSeen;"} {
		for _, want := range []string{"n == 1", "n == 2"} {
			prog := program(t, `event eSeen;
machine M { start state S { entry { `+does+` } ignore eSeen; } }
spec Once observes `+observes+` { var n: int; start state S { on eSeen do { n = n + 1; assert `+want+`; } } }
test run [main=M]: assert Once in { M };
`)
			if r := prog.Check(t.Context(), prog.Tests[0], p.Options{Exhaustive: true, Workers: 1, MaxSteps: 50}); (r.Bug != nil) != (want == "n == 2") {
				t.Errorf("observes %s, %s: %+v", observes, want, r.Bug)
			}
		}
	}
}
