package p_test

import (
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
)

// TestMachinesReused: machines ended in every way (halted, idle, in a receive, inside a send deep in a recursion, failed)
// leave nothing of theirs to the next schedule's.
func TestMachinesReused(t *testing.T) {
	src := `event ePing: machine; event ePong; event eNever;
fun deepSend(n: int, dst: machine, me: machine) { if (n == 0) { send dst, ePing, me; return; } deepSend(n - 1, dst, me); }
machine Halter { start state S { on ePing do (peer: machine) { send peer, ePong; raise halt; } } }
machine Waiter { start state S { on ePing do (peer: machine) { send peer, ePong; receive { case eNever: {} } } } }
machine Idler { start state S { ignore ePing; } }
machine Main {
  var got: int;
  start state S {
    entry {
      var h: machine; var w: machine; var i: machine;
      h = new Halter(); w = new Waiter(); i = new Idler();
      deepSend(700, h, this);
      deepSend(700, i, this);
      WAIT
      deepSend(700, i, this);
    }
    on ePong do { got = got + 1; CHECK }
  }
}`
	for _, c := range []struct{ name, wait, check, bug string }{
		{"passes", "", "", ""},
		{"deadlocks", "send w, ePing, this;", "", "deadlock: Waiter(3) is blocked in receive"},
		{"fails", "send w, ePing, this;", "assert got < 1;", "assert"},
	} {
		prog, err := parse(t, strings.NewReplacer("WAIT", c.wait, "CHECK", c.check).Replace(src))
		if err != nil {
			t.Fatal(err)
		}
		for _, o := range []p.Options{
			{Schedules: 200, MaxSteps: 1000, Workers: 4},
			{Exhaustive: true, MaxSteps: 1000, Workers: 4},
			{Exhaustive: true, MaxSteps: 1, Workers: 4}, // every schedule cut inside Main's entry, before any bug
		} {
			want, cut := c.bug, o.MaxSteps == 1
			if cut {
				want = ""
			}
			r := prog.Check(t.Context(), prog.DefaultTest(), o)
			if (r.Bug != nil) != (want != "") || r.Bug != nil && !strings.Contains(r.Bug.Msg, want) || (r.Cut > 0) != cut {
				t.Errorf("%s, %+v: %d cut, got %+v, want %q", c.name, o, r.Cut, r.Bug, want)
			}
		}
	}
}
