package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/config"
	"github.com/pogo-p/pogo/internal/p"
)

// TestExitCodes: the exit code tells a bug, a wrong command and a wrong program apart, with every command that reads P.
func TestExitCodes(t *testing.T) {
	t.Chdir(t.TempDir())
	entry := func(body string) string { return "machine Main { start state S { entry { " + body + " } } }\n" }
	write(t, "ok.p", entry(""), "bug.p", entry("assert false;"), "syntax.p", entry("assert ;"), "type.p", entry("assert 1;"),
		"foreign.p", "fun F(): int;\n"+entry("F();"),
		"assume.p", "param n: int;\n"+entry("")+"test param (n in [0]) assume (1 / n == 1) t [main=Main]: { Main };\n",
		"quantified.p", "pure f(): bool;\naxiom f() || $;\ninvariant i: f();\n"+entry(""),
		"good.go", "package main\n\nfunc main() {}\n", "go.mod", genMod)
	for _, tc := range []struct {
		args string
		code int
	}{
		{"check ok.p", 0},
		{"check bug.p", exitFound},
		{"check none.p", exitUsage},
		{"check --none ok.p", exitUsage},
		{"check --set check.none=1 ok.p", exitUsage},
		{"check -t none ok.p", exitUsage},
		{"check syntax.p", exitProgram},
		{"check type.p", exitProgram},
		{"check foreign.p", exitProgram},
		{"check assume.p", exitProgram},
		{"verify ok.p", exitUsage}, // nothing to verify
		{"verify type.p", exitProgram},
		{"verify quantified.p", exitProgram},
		{"lint type.p", exitProgram},
		{"gen --format json", 0},
		{"none", exitUsage},
	} {
		var out, errs strings.Builder
		if code := run(t.Context(), strings.Fields(tc.args), &out, &errs); code != tc.code {
			t.Errorf("%s: exit %d, want %d\n%s%s", tc.args, code, tc.code, out.String(), errs.String())
		}
	}
}

// TestCheckSays: what check says when it has nothing to run names the reason, and a byte order mark is no reason.
func TestCheckSays(t *testing.T) {
	t.Chdir(t.TempDir())
	body := "machine Main { start state S { } }\n"
	write(t, "ok.p", body, "mark.p", "\ufeff"+body, "none.p", "machine M { start state S { } }\n", "foreign.p", "fun F(): int;\n"+body)
	for _, tc := range []struct {
		args string
		code int
		says string
	}{
		{"check mark.p", 0, ""},
		{"check none.p", exitUsage, "no test declaration and no machine Main"},
		{"check -t none ok.p", exitUsage, "none of the program's tests is selected (1); --list names them"},
		{"check --set check.schedule=1 ok.p", exitUsage, "no setting check.schedule;"},
		{"check --set check.schedules ok.p", exitUsage, "want key=value"},
		{"check foreign.p", exitProgram, "can't run foreign functions, give them a body in P: F"},
	} {
		var out, errs strings.Builder
		if code := run(t.Context(), strings.Fields(tc.args), &out, &errs); code != tc.code || !strings.Contains(errs.String(), tc.says) {
			t.Errorf("%s: exit %d, want %d and %q\n%s%s", tc.args, code, tc.code, tc.says, out.String(), errs.String())
		}
	}
}

// TestInternalError: pogo's own failure isn't told as the program's bug.
func TestInternalError(t *testing.T) {
	r := p.Result{Test: "t", Schedules: 1, Bug: &p.Bug{Msg: "internal error in M: boom", Internal: true}}
	var text, line strings.Builder
	cfg := &config.Config{}
	report(&text, cfg, "", r, 0, "", &p.Program{}, false)
	if got := text.String(); !strings.HasPrefix(got, "FAIL t: pogo failed, not your program") || strings.Contains(got, "BUG") {
		t.Errorf("got %q", got)
	}
	cfg.Output.Format = formatJSON
	report(&line, cfg, "", r, 0, "", &p.Program{}, false)
	var got struct{ Bug, InternalError *struct{ Msg string } }
	if err := json.Unmarshal([]byte(line.String()), &got); err != nil || got.Bug != nil || got.InternalError == nil {
		t.Errorf("%v: %s", err, line.String())
	}
	for err, want := range map[error]int{
		io.EOF: exitUsage, &p.Error{Msg: "x"}: exitProgram, &p.Error{Msg: "x", Internal: true}: exitInternal,
		fmt.Errorf("a.p: %w", &p.Error{Msg: "x"}): exitProgram, errors.Join(&p.Error{Msg: "x"}, io.EOF): exitProgram,
	} {
		if code := exitOf(err); code != want {
			t.Errorf("%v: exit %d, want %d", err, code, want)
		}
	}
}

// TestGenJSON: gen --format json has a line for each question, and nothing else on stdout.
func TestGenJSON(t *testing.T) {
	for _, tc := range []struct {
		name, body string
		code       int
		want       string // verdict of Shutdown
		last       string // what it says still waits
	}{
		{"proven", "\t<-ctx.Done()\n}\n", 0, "proven", ""},
		{"bug", "\t<-ctx.Done()\n\t<-make(chan int)\n}\n", exitFound, "bug", "<-make(chan int)"},
		{"possible", "\tc := make(chan int, 2)\n\tc <- 1\n\tif len(c) != 1 {\n\t\tselect {}\n\t}\n\t<-ctx.Done()\n}\n", exitFound, "possible", "select"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Chdir(t.TempDir())
			write(t, "go.mod", genMod, "main.go", genHead+tc.body)
			var got struct {
				Program, Test, Verdict, Msg, TraceFile string
				Last                                   []string
				States                                 int
			}
			out := pogo(t, tc.code, "gen", "--format", "json")
			first, _, _ := strings.Cut(out, "\n")
			if err := json.Unmarshal([]byte(first), &got); err != nil {
				t.Fatalf("%v: %s", err, out)
			}
			if got.Program != "demo" || got.Test != "Shutdown" || got.Verdict != tc.want || got.States == 0 ||
				(got.TraceFile != "") != (tc.code != 0) || !strings.Contains(strings.Join(got.Last, "\n"), tc.last) {
				t.Errorf("got %s", out)
			}
			for line := range strings.Lines(out) {
				if !json.Valid([]byte(line)) {
					t.Errorf("not JSON: %s", line)
				}
			}
		})
	}
}
