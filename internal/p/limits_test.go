package p_test

import (
	"context"
	"fmt"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
	"github.com/pogo-p/pogo/internal/pload"
)

func parse(t *testing.T, src string) (*p.Program, error) {
	t.Helper()
	return p.Parse(p.Source{Name: "t.p", Text: src})
}

// TestParamsAreReadOnly: a test param is shared by every schedule and worker, so writing it is a load error and a
// local copy can change freely.
func TestParamsAreReadOnly(t *testing.T) {
	for _, stmt := range []string{"pm[1] = 2;", "pm += (1, 2);", "pm -= 1;", "pm = default(map[int,int]);"} {
		_, err := parse(t, "param pm: map[int,int];\nmachine Main { start state S { entry { "+stmt+" } } }")
		if err == nil || !strings.Contains(err.Error(), "can't assign to pm") {
			t.Errorf("%s: err %v", stmt, err)
		}
	}
	prog, err := parse(t, `param pm: map[int,int];
machine Main { start state S { entry { var m: map[int,int]; var i: int;
  while (i < 100) { m = pm; m[i] = i; assert sizeof(pm) == 0; i = i + 1; } } } }`)
	if err != nil {
		t.Fatal(err)
	}
	if r := prog.Check(t.Context(), prog.DefaultTest(), p.Options{Schedules: 50, Workers: 8}); r.Bug != nil {
		t.Fatal(r.Bug.Msg)
	}
}

// TestDeep: recursion, nesting and size are bounded by memory alone, not by Go's per-goroutine stack.
func TestDeep(t *testing.T) {
	chain := strings.TrimSuffix(strings.Repeat("1 + ", 200000), " + ")
	parens := strings.Repeat("(", 100000) + "1" + strings.Repeat(")", 100000)
	elif := strings.Repeat("if (n == -1) { n = 0; } else ", 20000) + "{ n = n + 1; }"
	src := `event eGrow;
fun down(n: int): int { if (n == 0) { return 0; } return down(n - 1) + 1; }
fun elif(n: int): int { ` + elif + ` return n; }
machine Main {
  var s: seq[int];
  start state S {
    entry {
      assert down(300000) == 300000;
      assert ` + chain + ` == 200000;
      assert ` + parens + ` == 1;
      assert elif(1) == 2;
      send this, eGrow;
    }
    on eGrow do { var i: int; while (i < 100000) { s += (sizeof(s), i); i = i + 1; } if (sizeof(s) < 1500000) { send this, eGrow; } }
  }
}`
	prog, err := parse(t, src)
	if err != nil {
		t.Fatal(err)
	}
	if r := prog.Check(t.Context(), prog.DefaultTest(), p.Options{Schedules: 1}); r.Bug != nil {
		t.Fatal(r.Bug.Msg)
	}
	// Endless recursion is still a bug: the step's statement budget catches it, not a stack overflow.
	prog, err = parse(t, "fun f(n: int): int { return f(n + 1); }\nmachine Main { start state S { entry { f(0); } } }")
	if err != nil {
		t.Fatal(err)
	}
	if r := prog.Check(t.Context(), prog.DefaultTest(), p.Options{Schedules: 1}); r.Bug == nil ||
		!strings.Contains(r.Bug.Msg, "infinite loop") {
		t.Fatalf("endless recursion: %+v", r.Bug)
	}
}

// TestParamsLazy: a product of domains far too big to hold starts yielding tests at once, plain and t-wise.
func TestParamsLazy(t *testing.T) {
	decl := func(n int, values string) (string, string) {
		var params, domain []string
		for i := range n {
			params = append(params, fmt.Sprintf("p%d", i))
			domain = append(domain, fmt.Sprintf("p%d in [%s]", i, values))
		}
		return strings.Join(params, ", "), strings.Join(domain, ", ")
	}
	for _, twise := range []string{"", "(2 wise) "} {
		params, domain := decl(12, "0,1,2,3,4,5,6,7,8,9") // 10^12 assignments
		if twise != "" {
			params, domain = decl(6, "0,1,2,3,4,5,6") // each greedy round scans all 7^6
		}
		prog, err := parse(t, "param "+params+": int;\nmachine Main { start state S { } }\ntest param ("+domain+") "+twise+"T [main=Main]: { Main };")
		if err != nil {
			t.Fatal(err)
		}
		n := 0
		for tc, err := range prog.Checks() {
			if err != nil {
				t.Fatal(err)
			}
			if n++; n == 3 {
				t.Logf("%s%s", twise, tc.Name)
				break
			}
		}
		if n != 3 {
			t.Fatalf("%s: %d tests", twise, n)
		}
	}
}

// TestCancelMidSchedule: cancelling stops a long schedule at its next step, in both searches.
func TestCancelMidSchedule(t *testing.T) {
	prog, err := parse(t, `event eTick;
machine Main { start state S { entry { send this, eTick; } on eTick do { send this, eTick; } } }`)
	if err != nil {
		t.Fatal(err)
	}
	for _, o := range []p.Options{{Schedules: 1, MaxSteps: 1 << 30}, {Exhaustive: true, MaxSteps: 1 << 30}} {
		ctx, cancel := context.WithTimeout(t.Context(), 200*time.Millisecond)
		start := time.Now()
		r := prog.Check(ctx, prog.DefaultTest(), o)
		cancel()
		if took := time.Since(start); took > 5*time.Second || r.Bug != nil {
			t.Errorf("%+v: took %s, bug %v", o, took, r.Bug)
		}
	}
}

// TestParallelLivenessCycle: workers sharing the visited set still see every hot cycle. A worker that skipped a state
// another was still exploring missed this program's cycle a few times in a hundred.
func TestParallelLivenessCycle(t *testing.T) {
	prog, err := pload.Load([]string{"../../testdata/pogo/check/hot-cycle"}, nil)
	if err != nil {
		t.Fatal(err)
	}
	for i := range 100 {
		if r := prog.Check(t.Context(), prog.DefaultTest(), p.Options{Exhaustive: true, Workers: 4}); r.Bug == nil {
			t.Fatalf("run %d: no bug", i)
		}
	}
}

// TestForeachItem: a foreach variable is a declared local or machine var, and the loop writes that variable.
func TestForeachItem(t *testing.T) {
	prog, err := parse(t, `machine Main { var x: int;
  start state S { entry { var s: seq[int]; s += (0, 7); foreach (x in s) {} assert x == 7; x = 3; } } }`)
	if err != nil {
		t.Fatal(err)
	}
	if r := prog.Check(t.Context(), prog.DefaultTest(), p.Options{Schedules: 1}); r.Bug != nil {
		t.Fatal(r.Bug.Msg)
	}
	if _, err := parse(t, `machine Main { start state S { entry { var s: seq[int]; foreach (y in s) {} } } }`); err == nil {
		t.Fatal("undeclared foreach variable accepted")
	}
}

// TestDeepReceive: a receive below a stack hop parks and resumes the machine from the hop's goroutine.
func TestDeepReceive(t *testing.T) {
	src := `event eGo; event eTick;
fun wait(n: int): int { if (n == 0) { receive { case eGo: {} } return 0; } return wait(n - 1) + 1; }
machine Main {
  start state S {
    entry { var i: int; new Sender(this); while (i < 3) { assert wait(2500) == 2500; i = i + 1; } send this, eTick; }
    on eTick do { send this, eTick; }
  }
}
machine Sender { start state S { entry (m: Main) { var i: int; while (i < 3) { send m, eGo; i = i + 1; } } } }`
	prog, err := parse(t, src)
	if err != nil {
		t.Fatal(err)
	}
	// The ticks run to maxSteps, so stop also ends a machine parked deep (in the shorter runs).
	for _, steps := range []int{5, 50} {
		if r := prog.Check(t.Context(), prog.DefaultTest(), p.Options{Schedules: 20, Workers: 4, MaxSteps: steps}); r.Bug != nil {
			t.Fatal(r.Bug.Msg)
		}
	}
	// One eGo short: Main deadlocks parked deep, and stop ends it there.
	prog, err = parse(t, strings.Replace(src, "i < 3) { send", "i < 2) { send", 1))
	if err != nil {
		t.Fatal(err)
	}
	if r := prog.Check(t.Context(), prog.DefaultTest(), p.Options{Schedules: 20, Workers: 4, MaxSteps: 1000}); r.Bug == nil ||
		!strings.Contains(r.Bug.Msg, "deadlock") {
		t.Fatalf("want deadlock: %+v", r.Bug)
	}
}
