package main

import (
	"fmt"
	"os"
	"path/filepath"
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

// TestCheckHelp: check's help, also by `pogo help check`, says what it takes and what -x is for.
func TestCheckHelp(t *testing.T) {
	for _, args := range [][]string{{"check", "-h"}, {"help", "check"}} {
		var out, errs strings.Builder
		if code := run(t.Context(), args, &out, &errs); code != 0 {
			t.Errorf("%v: exit %d", args, code)
		}
		for _, want := range []string{"[.p files or directories]", "pogo check -x model", "check.timeout=30s", "Exits 0", "--tests"} {
			if got := out.String() + errs.String(); !strings.Contains(got, want) {
				t.Errorf("%v: no %q in:\n%s", args, want, got)
			}
		}
	}
	for _, args := range [][]string{{"help"}, {"help", "help"}, {"help", "--help"}} {
		var out, errs strings.Builder
		if code := run(t.Context(), args, &out, &errs); code != 0 || out.String() != usage {
			t.Errorf("%v: exit %d:\n%s%s", args, code, out.String(), errs.String())
		}
	}
}

// TestCheckShortNames: check leaves out the parameters with one value, in text, and selects tests by both names.
func TestCheckShortNames(t *testing.T) {
	const prog = `
param shops: int;
param lost: bool;
machine Main { start state S { entry { assert shops < 3 || !lost, "three shops"; } } }
test param (shops in [2, 3], lost in [true]) orders [main=Main]: { Main };
test param (shops in [1], lost in [true]) small [main=Main]: { Main };
`
	runVariants(t, prog, []variant{
		{"only what differs", "", "", []string{"check", "-x"}, 1, "ok   orders___shops_2: no bug"},
		{"nothing differs", "", "", []string{"check", "-x"}, 1, "ok   small: no bug"},
		{"trace file", "", "", []string{"check", "-x"}, 1, "trace-orders___shops_3.txt"},
		{"all in JSON", "", "", []string{"check", "-x", "-f", "json"}, 1, `"test":"orders___shops_3__lost_true"`},
		{"all in the list", "", "", []string{"check", "--list"}, 0, "small___shops_1__lost_true"},
		{"takes the short name", "", "", []string{"check", "-x", "-t", "^small$"}, 0, "ok   small: no bug"},
		{"takes the full name", "", "", []string{"check", "-x", "-t", "^orders___shops_2__lost_true$"}, 0, "ok   orders___shops_2: no bug"},
		{"globs take the short name", "", "", []string{"check", "-x", "--set", "check.tests.disable=orders___shops_3"}, 0, "ok   small: no bug"},
	})
}

// TestCheckExpectBug: a test that must find a bug passes when it does, and fails when it doesn't.
func TestCheckExpectBug(t *testing.T) {
	const prog = `
param fixed: bool;
event eRun;
machine Main { start state S { entry { send this, eRun; } on eRun do { assert fixed || $, "broken"; } } }
test param (fixed in [false]) old [main=Main]: { Main };
test param (fixed in [true]) fresh [main=Main]: { Main };
`
	x := func(args ...string) []string { return append([]string{"check", "-x"}, args...) }
	runVariants(t, prog, []variant{
		{"found", "", "", x("--expect-bug", "^old"), 0, "ok   old: finds a bug, as expected: "},
		{"found in JSON", "", "", x("--expect-bug", "^old", "-f", "json"), 0, `"bugExpected":true`},
		{"not found", "", "", x("--expect-bug", "."), 1, "FAIL fresh: expected a bug, but there is none in 1 schedules"},
		{"not found at random", "", "", []string{"check", "--expect-bug", "."}, 1, "pogo check -x tries every order"},
		{"another one", "", "", x("--expect-bug", "^fresh"), 1, "BUG  old: "},
		{"no such test", "", "", x("--expect-bug", "^nil", "-t", "fresh"), 0, "no test has a name that matches check.expect-bug, ^nil"},
		{"not a regexp", "", "", x("--expect-bug", "("), 2, "check.expect-bug: error parsing regexp"},
	})
	runVariants(t, `
event eRun;
pure n(): int;
init-condition n() != n();
machine Main { start state S { entry { send this, eRun; } on eRun do { assert n() > 0; } } }
test t [main=Main]: { Main };
`, []variant{{"can't begin", "", "", x("--expect-bug", "."), 1, "satisfy the init conditions"}})
}

// TestCheckNoteRandom: only random schedules that find nothing end with the note about -x.
func TestCheckNoteRandom(t *testing.T) {
	const note = "pogo check -x tries every one"
	t.Chdir(t.TempDir())
	write(t, "ok.p", "machine M { start state S { entry { } } }\ntest one [main=M]: { M };\n", "bad.p", "machine M { start state S { entry { assert false; } } }\ntest one [main=M]: { M };\n")
	for _, c := range []struct {
		args string
		want int
	}{{"check ok.p", 1}, {"check -x ok.p", 0}, {"check bad.p", 0}, {"check -f json ok.p", 0}, {"check -l ok.p", 0}} {
		var out, errs strings.Builder
		run(t.Context(), strings.Fields(c.args), &out, &errs)
		if strings.Count(out.String(), note) != c.want {
			t.Errorf("%s: want the note %d times:\n%s%s", c.args, c.want, out.String(), errs.String())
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

// TestCheckBugSteps: check prints the steps of the first bug with its choices, and where they leave each machine, the one that failed too.
func TestCheckBugSteps(t *testing.T) {
	const src = `
event eGo: int; event eSeen: int;
spec Small observes eSeen { var seen: int; start state Watching { on eSeen do (n: int) { seen = n; assert n < 3, "too much"; } } }
machine Ends { start state S { entry { raise halt; } } }
machine M {
  var n: int;
  start state S {
    entry { new Ends(); send this, eGo, choose(1) + 1; if ($) { send this, eGo, 3; } send this, eGo, 9; }
    on eGo do (k: int) { var two: seq[int]; n = k; if (k == 1) { two += (0, 2); two[0] = choose(two); } announce eSeen, k; }
  }
}
test one [main=M]: assert Small in { M, Ends };
test two [main=M]: assert Small in { M, Ends };
`
	t.Chdir(t.TempDir())
	write(t, "prog.p", src)
	check := func(args ...string) string {
		var out, errs strings.Builder
		if code := run(t.Context(), append([]string{"check", "-x"}, append(args, "prog.p")...), &out, &errs); code != exitFound {
			t.Fatalf("exit %d: %s%s", code, out.String(), errs.String())
		}
		return out.String()
	}
	got := check()
	for want, n := range map[string]int{
		"BUG ": 2, "     at the end:\n": 1, "error:": 0, "Ends(2) in": 0,
		"M(1) chooses 0 at prog.p:8\n": 1, "M(1) creates Ends(2) at prog.p:8\n": 1, "M(1) chooses 2 of [2] at prog.p:9\n": 1, "M(1) sends eGo 1 to M(1) at prog.p:8\n": 1,
		"M(1) announces eSeen 1 at prog.p:9\n": 1, "       Small in Watching, seen = ": 1, "       M(1) in S, n = ": 1,
	} {
		if strings.Count(got, want) != n {
			t.Errorf("%q isn't there %d times:\n%s", want, n, got)
		}
	}
	if !strings.Contains(got, "M(1) chooses true") && !strings.Contains(got, "M(1) chooses false") {
		t.Errorf("no answer to $:\n%s", got)
	}
	if strings.Contains(got, "M(1) chooses true") && !strings.Contains(got, "n = 3; not taken yet: eGo 9\n") {
		t.Errorf("M's inbox isn't there:\n%s", got)
	}
	if got := check("-f", "json"); strings.Contains(got, "at the end") {
		t.Errorf("steps in JSON:\n%s", got)
	}
}

// TestCheckBugManySteps: of a long schedule, check prints the last steps.
func TestCheckBugManySteps(t *testing.T) {
	var b strings.Builder
	bug := &p.Bug{}
	for i := range maxTold + 5 {
		bug.Trace = append(bug.Trace, fmt.Sprintf("step %d.", i))
	}
	writeSteps(&b, bug)
	got := b.String()
	if !strings.HasPrefix(got, "       (4 steps before, see the trace)\n       step 4.\n") || !strings.HasSuffix(got, fmt.Sprintf("step %d.\n", maxTold+3)) {
		t.Errorf("got:\n%s", got)
	}
}

// TestCheckBugState: the end of a schedule names the machines that wait in a receive, and those that haven't started.
func TestCheckBugState(t *testing.T) {
	runVariants(t, `
event eGo; event eBack;
machine Other { start state S { on eGo do { } } }
machine M { var n: int; start state S { entry { var o: Other; o = new Other(); n = 4; GO } } }
test one [main=M]: { M, Other };
`, []variant{
		{"in a receive", "GO", "receive { case eBack: { } }", []string{"check", "-x"}, 1, "       M(1) in S, waiting, n = 4\n       Other(2) in S\n"},
		{"not started", "GO", "assert false;", []string{"check", "-x"}, 1, "       M(1) in S, n = 4\n       Other(2) hasn't started\n"},
	})
}

// TestTraceFolderIgnored: git leaves out the folder that pogo makes for its traces, and one that was there stays as it is.
func TestTraceFolderIgnored(t *testing.T) {
	t.Chdir(t.TempDir())
	write(t, "bad.p", "machine M { start state S { entry { assert false; } } }\ntest one [main=M]: { M };\n", "mine/notes.txt", "keep")
	for dir, want := range map[string]bool{"pogo-out": true, "deep/er": true, "mine": false, ".": false} {
		for range 2 {
			var out, errs strings.Builder
			if code := run(t.Context(), []string{"check", "--set", "output.dir=" + dir, "bad.p"}, &out, &errs); code != exitFound {
				t.Fatalf("%s: exit %d: %s", dir, code, errs.String())
			}
		}
		got, err := os.ReadFile(filepath.Join(dir, ".gitignore")) //nolint:gosec // a folder of the test
		if (err == nil) != want || want && string(got) != "*\n" {
			t.Errorf("%s: %q, %v", dir, got, err)
		}
	}
}
