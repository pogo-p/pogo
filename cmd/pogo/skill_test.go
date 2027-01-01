package main

import (
	"os"
	"regexp"
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/config"
	"github.com/pogo-p/pogo/skills"
)

// skillText is what `pogo skill name` prints.
func skillText(t *testing.T, name string) string {
	t.Helper()
	var out, errb strings.Builder
	if code := run(t.Context(), []string{"skill", name}, &out, &errb); code != 0 {
		t.Fatalf("%s: exit %d: %s", name, code, errb.String())
	}
	return out.String()
}

// program is the n-th block of P in a skill.
func program(t *testing.T, name string, n int) string {
	t.Helper()
	ms := regexp.MustCompile("(?s)```c\n(.*?)```").FindAllStringSubmatch(skillText(t, name), -1)
	if len(ms) <= n {
		t.Fatalf("%s: %d programs", name, len(ms))
	}
	return ms[n][1]
}

// TestSkillExamples: the programs in the skills do what the skills say.
func TestSkillExamples(t *testing.T) {
	const charge, once = "charges = charges + 1;", "if (charges == 0) { charges = charges + 1; }"
	runVariants(t, program(t, "modeling", 0), []variant{
		{"the bug", "", "", []string{"check", "-x"}, 1, "charged twice"},
		{"the fix", charge, once, []string{"check", "-x"}, 0, "proven: every schedule explored to its end"},
	})
	const main = `
event eAccepted; event ePosted;
machine Main { start state S { entry { new Box(); } } }
machine Box { start state S { entry { announce eAccepted; if ($) { announce ePosted; } } } }
machine Chat { start state S {} }
`
	runVariants(t, main+program(t, "modeling", 1), []variant{
		{"lost", "", "", []string{"check", "-x"}, 1, "ended in hot state"},
		{"never lost", "if ($) { announce ePosted; }", "announce ePosted;", []string{"check", "-x"}, 0, "proven"},
	})

	const setup = `
event eAsk: Request; event eAnswer;
machine Db { start state S { on eAsk do (r: Request) { send r, eAnswer; } } }
machine Request { start state S { entry (db: Db) { send db, eAsk, this; if (answerLost && $) { raise halt; } } on eAnswer do {} } }
machine Main { start state S { entry { var i: int; var db: Db; db = new Db(); while (i < requests) { new Request(db); i = i + 1; } } } }
`
	runVariants(t, program(t, "modeling", 2)+setup, []variant{
		{"a test for each combination", "", "", []string{"check", "-x"}, 0, "ok   withFix___requests_3__answerLost_true__fixed_true"},
	})
	pool := strings.Replace(program(t, "go", 0), "    on ePut do {", "    on eTake do { free = free - 1; }\n    on ePut do {", 1)
	runVariants(t, "event eTake;\n"+pool, []variant{
		{"a loop around Wait", "", "", []string{"check", "-x"}, 0, "proven: every schedule explored to its end"},
		{"an if around Wait", "on eWoken do { send pool, eGet, this; }", "on eWoken do { send pool, eTake; goto Using; }",
			[]string{"check", "-x"}, 1, "more connections in use than there are"},
	})
	runVariants(t, program(t, "go", 1)+`
event eClaim: Request; event eClaimed: bool; event eGone: Request; event eHolds: bool; event eEnd;
pure db(): Db; axiom db() is Db;
machine Request { start state S { entry { send db(), eClaim, this; }
  on eClaimed do (ok: bool) { if (ok) { announce eHolds, true; send this, eEnd; } }
  on eEnd do { announce eHolds, false; send db(), eGone, this; } } }
spec One observes eHolds { var n: int; start state S { on eHolds do (b: bool) { if (b) { n = n + 1; } assert n <= 1, "two owners"; if (!b) { n = n - 1; } } } }
machine Main { start state S { entry { new Db(); new Request(); new Request(); } } }
test dead [main=Main]: assert One in { Main, Db, Request };
test param (slow in [true]) late [main=Main]: assert One in { Main, Db, Request };
`, []variant{
		{"a slow owner", "", "", []string{"check", "-x"}, 1, "two owners"},
		{"dead owners only", "slow in [true]", "slow in [false]", []string{"check", "-x"}, 0, "proven"},
	})
	runVariants(t, program(t, "go", 2)+`
event eStarts: (key: int, id: int); event eDone: (key: int, id: int);
machine Main { start state S { entry { announce eStarts, (key = 7, id = 0); announce eDone, (key = 7, id = 0); announce eStarts, (key = 7, id = 1); } } }
test t [main=Main]: assert InOrder in { Main };
`, []variant{
		{"in order", "", "", []string{"check", "-x"}, 0, "proven"},
		{"not in order", "announce eDone, (key = 7, id = 0);", "", []string{"check", "-x"}, 1, "event 1 of key 7 isn't the next"},
	})
	runVariants(t, program(t, "go", 3)+`
event eGetStarts: Get; event eGetReturns: (get: Get, value: int); event eInvalidateReturns: int;
machine Get { start state S { entry { announce eGetStarts, this; announce eGetReturns, (get = this, value = 1); } } }
machine Main { start state S { entry { announce eInvalidateReturns, 1; new Get(); } } }
test t [main=Main]: assert NeverStale in { Main, Get };
`, []variant{
		{"the new value", "", "", []string{"check", "-x"}, 0, "proven"},
		{"the old value", "value = 1)", "value = 0)", []string{"check", "-x"}, 1, "an old value"},
	})

	const rule = "invariant granted: "
	lock := program(t, "verify", 0)
	_, why, _ := strings.Cut(lock, "// why")
	runVariants(t, lock, []variant{
		{"proved", "", "", []string{"verify"}, 0, "verified"},
		{"without a reason", why, "", []string{"verify", "--dev", "--set", "verify.machines=3"}, 1, "NOT INDUCTIVE"},
		{"a wrong reason", rule + "forall", rule + "!forall", []string{"verify", "--dev"}, 1, "granted"},
	})
}

// TestVerifySkillList: the proof about a list in the verify skill, which takes longer than the rest.
func TestVerifySkillList(t *testing.T) {
	runVariants(t, program(t, "verify", 1), []variant{
		{"a list", "", "", []string{"verify"}, 0, "verified"},
		{"takes the wrong one", "has -= (waiting[i]);", "has -= (i);", []string{"verify", "--dev", "--set", "verify.strategy=proof"}, 1, "noneLost"},
	})
}

// TestSkillNames: the list has every file, a page names only skills, flags and settings that exist.
func TestSkillNames(t *testing.T) {
	var out, errb strings.Builder
	if code := run(t.Context(), []string{"skill"}, &out, &errb); code != 0 {
		t.Fatalf("exit %d: %s", code, errb.String())
	}
	files, err := os.ReadDir("../../skills/pogo")
	if err != nil || len(files) != len(skills.All) {
		t.Errorf("%d files, %d skills (%v)", len(files), len(skills.All), err)
	}
	named, set := regexp.MustCompile("`pogo skill ([a-z]+)`"), regexp.MustCompile(`--set ([a-z.-]+)=`)
	for _, s := range skills.All {
		if !strings.Contains(out.String(), "  "+s.Name+" ") {
			t.Errorf("the list lacks %s", s.Name)
		}
		text := skillText(t, s.Name)
		for _, m := range named.FindAllStringSubmatch(text, -1) {
			if _, ok := skills.Find(m[1]); !ok {
				t.Errorf("%s: no skill %s", s.Name, m[1])
			}
		}
		for _, m := range set.FindAllStringSubmatch(text, -1) {
			if !config.IsKey(m[1]) {
				t.Errorf("%s: no setting %s", s.Name, m[1])
			}
		}
		for i, line := range strings.Split(text, "\n") {
			if len(line) > 140 && !strings.HasPrefix(line, "|") && !strings.HasPrefix(line, "description:") {
				t.Errorf("%s:%d: %d characters", s.Name, i+1, len(line))
			}
		}
	}
	if skillText(t, "modelling") != skillText(t, "modeling") {
		t.Error("modelling isn't modeling")
	}
	if code := run(t.Context(), []string{"skill", "nope"}, &out, &errb); code != exitUsage || !strings.Contains(errb.String(), "modeling") {
		t.Errorf("an unknown skill: exit %d: %s", code, errb.String())
	}
}
