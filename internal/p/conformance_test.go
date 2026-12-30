package p_test

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
	"github.com/pogo-p/pogo/internal/pload"
)

var regressionRoot = filepath.Join(testcasesRoot, "p", "RegressionTests")

// regressionDirs lists P's regression programs whose expectation (an ancestor folder name) is one of exps, by
// directory; with no exps, Correct and DynamicError. Their verdicts are for `mise run test-functional` to judge.
func regressionDirs(t testing.TB, exps ...string) map[string]string {
	t.Helper()
	if len(exps) == 0 {
		exps = []string{"Correct", "DynamicError"}
	}
	needTestcases(t)
	out := map[string]string{}
	err := filepath.WalkDir(regressionRoot, func(path string, d os.DirEntry, err error) error {
		if err != nil || d.IsDir() || !strings.HasSuffix(path, ".p") {
			return err
		}
		dir := filepath.Dir(path)
		for _, exp := range exps {
			if strings.Contains(dir, string(filepath.Separator)+exp+string(filepath.Separator)) {
				out[dir] = exp
			}
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	return out
}

// TestScenarioCoverage: scenarios attach to every test, count schedules that reach a cold state, and are never
// liveness bugs.
func TestScenarioCoverage(t *testing.T) {
	prog, err := pload.Load([]string{"../../testdata/pogo/check/scenario"}, nil)
	if err != nil {
		t.Fatal(err)
	}
	o := p.DefaultOptions()
	o.Schedules = 50
	r := prog.Check(t.Context(), prog.DefaultTest(), o)
	want := []p.Coverage{{Scenario: "ReadAfterWrite", Satisfied: 50}, {Scenario: "NeverCovered", Satisfied: 0}}
	if r.Bug != nil || !slices.Equal(r.Coverage, want) {
		t.Fatalf("bug %v, coverage %v, want %v", r.Bug, r.Coverage, want)
	}
}

// TestExhaustive: a bug one random schedule in a million hits is found at once, and the bug-free model's endless
// retry loop is cut as a revisit, so the search completes.
func TestExhaustive(t *testing.T) {
	load := func(dir string) (*p.Program, *p.TestDecl) {
		prog, err := pload.Load([]string{filepath.Join("..", "..", "testdata", "pogo", "check", dir)}, nil)
		if err != nil {
			t.Fatal(err)
		}
		return prog, prog.DefaultTest()
	}
	prog, tc := load("retry")
	if r := prog.Check(t.Context(), tc, p.DefaultOptions()); r.Bug != nil {
		t.Fatalf("random search found the rare bug in 1000 schedules (seed %d): pick a rarer one", r.Bug.Seed)
	}
	r := prog.Check(t.Context(), tc, p.Options{Exhaustive: true, Workers: 8})
	if r.Bug == nil || !strings.Contains(r.Bug.Msg, "6 requests lost") || len(r.Bug.Trace) == 0 {
		t.Fatalf("exhaustive search: bug %+v", r.Bug)
	}
	prog, tc = load("retry-ok")
	if r := prog.Check(t.Context(), tc, p.Options{Exhaustive: true, Workers: 8}); r.Bug != nil || !r.Complete || r.Cut > 0 {
		t.Fatalf("exhaustive search of the fixed model: %+v", r)
	}
}

// TestSchedulers: a bug that needs one machine starved for 50 steps, which random schedules all but never do, is
// found by PCT, fair PCT and the probabilistic scheduler in a few schedules, and one that needs two sends to a machine
// in one order by POS; the failing seed replays the same trace, whatever the worker count.
func TestSchedulers(t *testing.T) {
	starve, err := pload.Load([]string{filepath.Join("..", "..", "testdata", "pogo", "check", "starve")}, nil)
	if err != nil {
		t.Fatal(err)
	}
	if r := starve.Check(t.Context(), starve.DefaultTest(), p.Options{Schedules: 10000, Workers: 8}); r.Bug != nil {
		t.Fatalf("random search found the starvation bug (seed %d): starve it longer", r.Bug.Seed)
	}
	order, err := p.Parse(p.Source{Name: "order.p", Text: `
event eA; event eB;
machine Main {
    start state S { entry { var r: machine; r = new Recv(); new A(r); new B(r); } }
}
machine A { start state S { entry (r: machine) { send r, eA; } } }
machine B { start state S { entry (r: machine) { send r, eB; } } }
machine Recv {
    start state S {
        on eA goto Got;
        on eB do { assert false, "eB before eA"; }
    }
    state Got { ignore eB; }
}
`})
	if err != nil {
		t.Fatal(err)
	}
	cases := []struct {
		prog *p.Program
		o    p.Options
		want string
	}{
		{starve, p.Options{Scheduler: p.Scheduler{Kind: p.SchedPCT, N: 1}}, "counted to 50"},
		{starve, p.Options{Scheduler: p.Scheduler{Kind: p.SchedPCT, N: 3}}, "counted to 50"},
		{starve, p.Options{Scheduler: p.Scheduler{Kind: p.SchedFairPCT, N: 1}}, "counted to 50"},
		{starve, p.Options{Scheduler: p.Scheduler{Kind: p.SchedFairPCT, N: 3}}, "counted to 50"},
		{starve, p.Options{Scheduler: p.Scheduler{Kind: p.SchedProbabilistic, N: 6}}, "counted to 50"},
		{order, p.Options{Scheduler: p.Scheduler{Kind: p.SchedPOS}}, "eB before eA"},
	}
	for _, c := range cases {
		tc := c.prog.DefaultTest()
		o := c.o
		o.Schedules, o.Workers = 100, 1
		r := c.prog.Check(t.Context(), tc, o)
		if r.Bug == nil || !strings.Contains(r.Bug.Msg, c.want) || r.Scheduler != o.Scheduler {
			t.Fatalf("%+v: %+v", c.o, r)
		}
		o.Workers = 8
		par := c.prog.Check(t.Context(), tc, o)
		o.Schedules, o.Seed, o.Workers = 1, r.Bug.Seed, 1
		again := c.prog.Check(t.Context(), tc, o)
		if par.Bug == nil || par.Bug.Seed != r.Bug.Seed || again.Bug == nil || !slices.Equal(again.Bug.Trace, r.Bug.Trace) {
			t.Fatalf("%+v: seed %d doesn't replay (8 workers: %+v; replay: %+v)", c.o, r.Bug.Seed, par.Bug, again.Bug)
		}
	}
}

// TestFairSchedulers: a spec hot forever is a liveness bug the fair schedulers (random, fair PCT, probabilistic) find
// by its heat; PCT and POS are unfair, as in P, so they don't check it.
func TestFairSchedulers(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "hot.p", Text: `
event ping; event never;
spec Live observes never {
    start hot state Waiting { on never goto Done; }
    cold state Done { }
}
machine Main {
    start state S {
        entry { send this, ping; }
        on ping do { send this, ping; }
    }
}
`})
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct {
		o    p.Options
		fair bool
	}{
		{p.Options{}, true}, {p.Options{Scheduler: p.Scheduler{Kind: p.SchedFairPCT, N: 2}}, true}, {p.Options{Scheduler: p.Scheduler{Kind: p.SchedProbabilistic, N: 3}}, true},
		{p.Options{Scheduler: p.Scheduler{Kind: p.SchedPCT, N: 2}}, false}, {p.Options{Scheduler: p.Scheduler{Kind: p.SchedPOS}}, false},
	} {
		o := c.o
		o.Schedules, o.MaxSteps, o.Workers = 3, 100, 1
		r := prog.Check(t.Context(), prog.DefaultTest(), o)
		if found := r.Bug != nil && strings.Contains(r.Bug.Msg, "liveness"); found != c.fair {
			t.Errorf("%+v: liveness bug found %v, want %v: %+v", c.o, found, c.fair, r.Bug)
		}
	}
}

// TestCheckLimits: with FailOnMaxSteps a schedule still running at max-steps is a bug (an exhaustive search: one that
// returns to a state on its path), and its seed replays it; a timeout stops the search early and says so.
func TestCheckLimits(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "ping.p", Text: `
event ping;
machine Main {
    start state S {
        entry { send this, ping; }
        on ping do { send this, ping; }
    }
}
`})
	if err != nil {
		t.Fatal(err)
	}
	tc := prog.DefaultTest()
	if r := prog.Check(t.Context(), tc, p.Options{Schedules: 5, MaxSteps: 50}); r.Bug != nil {
		t.Fatalf("without FailOnMaxSteps: %+v", r.Bug)
	}
	for _, o := range []p.Options{{Schedules: 5, MaxSteps: 50, FailOnMaxSteps: true},
		{Schedules: 5, MaxSteps: 50, FailOnMaxSteps: true, Scheduler: p.Scheduler{Kind: p.SchedPCT, N: 2}},
		{MaxSteps: 50, FailOnMaxSteps: true, Exhaustive: true}} {
		r := prog.Check(t.Context(), tc, o)
		if r.Bug == nil || r.Bug.Internal || !strings.Contains(r.Bug.Msg, "(check.fail-on-maxsteps)") || len(r.Bug.Trace) == 0 {
			t.Fatalf("%+v: %+v", o, r)
		}
		if !o.Exhaustive {
			o.Schedules, o.Seed = 1, r.Bug.Seed
			if again := prog.Check(t.Context(), tc, o); again.Bug == nil || !slices.Equal(again.Bug.Trace, r.Bug.Trace) {
				t.Fatalf("%+v: seed %d doesn't replay", o, r.Bug.Seed)
			}
		}
	}
	start := time.Now()
	r := prog.Check(t.Context(), tc, p.Options{Schedules: 1 << 30, MaxSteps: 100, Timeout: 200 * time.Millisecond})
	if !r.TimedOut || r.Bug != nil || r.Schedules == 0 || r.Schedules >= 1<<30 || time.Since(start) > 10*time.Second {
		t.Fatalf("timeout: %+v after %s", r, time.Since(start))
	}
	if r := prog.Check(t.Context(), tc, p.Options{Schedules: 3, MaxSteps: 10, Timeout: time.Minute}); r.TimedOut || r.Schedules != 3 {
		t.Fatalf("no timeout: %+v", r)
	}
}

// TestActivityReceives: a machine's receive cases, nested ones too, count the schedules that took them; global
// functions' are listed apart.
func TestActivityReceives(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "recv.p", Text: `
event req: machine; event a; event b; event never;
fun wait() { receive { case b: { } case never: { } } }
machine Main {
    start state S {
        entry {
            var s: machine;
            s = new Server();
            send s, req, this;
            receive { case a: { send s, b; } case never: { receive { case never: { } } } }
        }
    }
}
machine Server {
    start state S {
        on req do (c: machine) { send c, a; wait(); }
    }
}
`})
	if err != nil {
		t.Fatal(err)
	}
	for _, o := range []p.Options{{Schedules: 10, Activity: true}, {Exhaustive: true, Activity: true}} {
		r := prog.Check(t.Context(), prog.DefaultTest(), o)
		var got []string
		for _, a := range r.Activity {
			for _, c := range a.Receives {
				got = append(got, fmt.Sprintf("%s %s %v %v", a.Machine, c.At, c.Events, c.Ran > 0))
			}
		}
		for _, c := range r.Receives {
			got = append(got, fmt.Sprintf("global %s %v %v", c.At, c.Events, c.Ran > 0))
		}
		want := []string{"Main recv.p:10:13 [a] true", "Main recv.p:10:13 [never] false", "Main recv.p:10:60 [never] false",
			"global recv.p:3:14 [b] true", "global recv.p:3:14 [never] false"}
		if r.Bug != nil || !slices.Equal(got, want) {
			t.Errorf("%+v: receives %q, want %q", o, got, want)
		}
	}
}

// TestActivityNeverCreated: a kind the test's machines could create counts, one only another test creates doesn't.
func TestActivityNeverCreated(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "kinds.p", Text: `
machine A { start state S { entry { if (1 > 2) { make(); } } } }
machine B { start state S { entry { if (1 > 2) { new C(); } } } }
machine C { start state S { } }
machine D { start state S { entry { new A(); } } }
fun make() { new B(); }
test one [main=A]: { A, B, C };
test two [main=D]: { A, B, C, D };
`})
	if err != nil {
		t.Fatal(err)
	}
	r := prog.Check(t.Context(), prog.Test("one"), p.Options{Schedules: 1, Activity: true})
	var got []string
	for _, a := range r.Activity {
		got = append(got, fmt.Sprint(a.Machine, a.Created))
	}
	if want := []string{"A1", "B0", "C0"}; !slices.Equal(got, want) {
		t.Errorf("got %q, want %q", got, want)
	}
}

// TestActivity: every handler kind is counted in the schedules that ran it (defer: that held an event back), the
// unreached ones count 0, and the totals don't depend on the search or the worker count.
func TestActivity(t *testing.T) {
	prog, err := p.Parse(p.Source{Name: "activity.p", Text: `
event a; event b; event unused;
machine Main {
    start state Wait {
        entry { send this, b; send this, a; }
        defer b;
        on a goto Got;
        on unused do { }
    }
    state Got {
        on b do { }
        on null goto End;
    }
    state End { ignore a; }
    state Never { }
}
`})
	if err != nil {
		t.Fatal(err)
	}
	type row struct {
		state, handler string
		n              int
	}
	rows := []row{{"Wait", "", 1}, {"Wait", "on a goto Got", 1}, {"Wait", "on b defer", 1},
		{"Wait", "on unused do", 0}, {"Got", "", 1}, {"Got", "on b do", 1}, {"Got", "on null goto End", 1},
		{"End", "", 1}, {"End", "on a ignore", 0}, {"Never", "", 0}}
	for _, o := range []p.Options{{Schedules: 20, Workers: 1}, {Schedules: 20, Workers: 4}, {Schedules: 20, Scheduler: p.Scheduler{Kind: p.SchedPCT, N: 1}},
		{Schedules: 20, Scheduler: p.Scheduler{Kind: p.SchedFairPCT, N: 1}}, {Schedules: 20, Scheduler: p.Scheduler{Kind: p.SchedProbabilistic, N: 2}}, {Schedules: 20, Scheduler: p.Scheduler{Kind: p.SchedPOS}},
		{Exhaustive: true, Schedules: 20}} {
		o.Activity = true
		r := prog.Check(t.Context(), prog.DefaultTest(), o)
		if r.Bug != nil || len(r.Activity) != 1 || r.Activity[0].Created != r.Schedules {
			t.Fatalf("%+v: %+v", o, r)
		}
		var want []row // exhaustive search has one schedule to run
		for _, w := range rows {
			want = append(want, row{w.state, w.handler, w.n * r.Schedules})
		}
		var got []row
		for _, s := range r.Activity[0].States {
			got = append(got, row{s.State, "", s.Entered})
			for _, h := range s.Handlers {
				got = append(got, row{s.State, h.String(), h.Ran})
			}
		}
		if !slices.Equal(got, want) {
			t.Errorf("%+v:\n got %v\nwant %v", o, got, want)
		}
	}
}
