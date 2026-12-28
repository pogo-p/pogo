package p_test

import (
	"fmt"
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
)

// TestExhaustiveWalks: a bug under the first choice's last way, which the search comes to after all of the other ways, is
// found by its random schedules, and replays, with the reduction and without.
func TestExhaustiveWalks(t *testing.T) {
	const alone = `event tick;
machine Main { var n: int; var bad: bool; var seen: seq[int];
  start state S { entry { bad = choose(3) == 2; send this, tick; }
    on tick do { n = n + 1; seen += (0, choose(8)); if (n < 8) { send this, tick; } else { assert !bad, "late"; } } } }
test T [main = Main]: { Main };`
	// many machines, some with local steps, that can move at once
	const many = `event tick; event eHit: int; event go;
machine Hit { var h: machine; var k: int; start state S { entry (a: (machine, int)) { h = a.0; k = a.1; send this, go; } on go do { send h, eHit, k; } } }
machine Sink { var v: int; start state S { on tick do { v = choose(3); } } }
machine Main { var bad: bool; var last: int; var s: machine; var i: int;
  start state S { entry { bad = choose(%[1]d) == %[1]d - 1; new Hit((this, 1)); new Hit((this, 2)); new Hit((this, 3));
      while (i < 3) { s = new Sink(); send s, tick; send s, tick; send s, tick; i = i + 1; } }
    on eHit do (k: int) { assert !(bad && k == 1 && last == 3), "late"; last = k; } } }
test T [main = Main]: { Main, Hit, Sink };`
	srcs := []string{alone}
	for n := 30; n < 70; n += 5 {
		srcs = append(srcs, fmt.Sprintf(many, n))
	}
	for i, src := range srcs {
		prog, err := p.Parse(p.Source{Name: "late.p", Text: src})
		if err != nil {
			t.Fatal(err)
		}
		for _, whole := range []bool{false, true} {
			r := prog.Check(t.Context(), prog.Tests[0], p.Options{Exhaustive: true, Schedules: 200000, Workers: 1, SearchMemory: searchMemory, NoReduce: whole})
			if r.Bug == nil || !strings.HasSuffix(r.Bug.Msg, "late") || strings.Contains(r.Bug.Msg, "internal") || len(r.Bug.Trace) < 8 {
				t.Errorf("model %d, no reduction %v: want the late bug, got %+v after %d schedules", i, whole, r.Bug, r.Schedules)
			}
		}
	}
}
