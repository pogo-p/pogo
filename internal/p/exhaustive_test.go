package p_test

import (
	"runtime"
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
)

// TestExhaustiveTellsStatesApart: states that differ only in how far a step got, in a machine's kind or in whether a
// monitor has halted aren't taken for one: that would skip schedules with a bug, or close a cycle that isn't there.
func TestExhaustiveTellsStatesApart(t *testing.T) {
	for _, c := range []struct{ name, src, bug string }{
		{"pauses between sends", `event eEcho; event eLast; event eAsk;
machine Main { start state S { entry { new Sender(new B()); } } }
machine Sender { start state S { entry (b: B) { send b, eEcho; send b, eEcho; send b, eLast; } } }
machine B {
  start state S { on eEcho do { if ($) { send this, eAsk; goto Asked; } } ignore eLast; }
  state Asked { on eAsk goto Answered; on eEcho, eLast goto Over; }
  state Answered { on eEcho goto Over; on eLast do { assert false, "asked on the second eEcho"; } }
  state Over { ignore eEcho, eLast, eAsk; }
}`, "asked on the second eEcho"},
		{"no cycle in a step of sends", `event eEcho; event eDone;
machine Main { start state S { entry { var b: machine; b = new B(); send b, eEcho; send b, eEcho; send b, eEcho; announce eDone; } } }
machine B { start state S { ignore eEcho; } }
spec Done observes eDone { start hot state Waiting { on eDone goto Over; } state Over { } }
test tc [main=Main]: assert Done in { Main, B };`, ""},
		{"kinds", `event eGo; event eNext;
machine Good { start state S { ignore eGo; } }
machine Bad { start state S { on eGo do { assert false, "Bad got eGo"; } } }
machine Main {
  var m: machine;
  start state S {
    entry { if ($) { m = new Bad(); } else { m = new Good(); } send this, eNext; }
    on eNext do { send m, eGo; }
  }
}`, "Bad got eGo"},
		{"a halted monitor", `event eMaybe: bool; event eNext; event eBad;
spec Once observes eMaybe, eBad {
  start state S {
    on eMaybe do (stop: bool) { if (stop) { raise halt; } }
    on eBad do { assert false, "still observing"; }
  }
}
machine Main {
  start state S { entry { announce eMaybe, !$; send this, eNext; } on eNext do { send this, eBad; } ignore eBad; }
}
test tc [main=Main]: assert Once in { Main };`, "still observing"},
	} {
		prog, err := parse(t, c.src)
		if err != nil {
			t.Fatal(err)
		}
		for tc, err := range prog.Checks() {
			if err != nil {
				t.Fatal(err)
			}
			r := prog.Check(t.Context(), tc, p.Options{Exhaustive: true, Workers: 1})
			if (r.Bug != nil) != (c.bug != "") || r.Bug != nil && !strings.Contains(r.Bug.Msg, c.bug) {
				t.Errorf("%s: %d states, got %+v, want %q", c.name, r.States, r.Bug, c.bug)
			}
		}
	}
}

// TestExhaustiveMemoryIsItsOwn: garbage the last GC still counted, such as an earlier search's states, doesn't stop a search.
func TestExhaustiveMemoryIsItsOwn(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "small.p", Text: `event ping;
machine Main { var n: int; start state S { entry { send this, ping; } on ping do { n = 3 * n + choose(3); if (n >= 5000) { n = 0; } send this, ping; } } }
test T [main = Main]: { Main };`})
	if err != nil {
		t.Fatal(err)
	}
	earlier := make([]byte, 256<<20)
	runtime.GC()
	runtime.KeepAlive(earlier)
	o := p.DefaultOptions()
	o.Exhaustive, o.SearchMemory, o.Schedules = true, 128<<20, 0
	if r := prog.Check(t.Context(), prog.Tests[0], o); r.Bug != nil || r.OutOfMemory || !r.Complete {
		t.Errorf("stopped by memory: %v, complete: %v, bug: %v, %d states", r.OutOfMemory, r.Complete, r.Bug, r.States)
	}
}
