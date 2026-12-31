package smt

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

func TestParse(t *testing.T) {
	got, err := Parse(`; comment
(declare-const |a b| Int) (assert (= s "say ""hi"" ; not a comment"))
((x 4) (y (- 1)))`)
	if err != nil {
		t.Fatal(err)
	}
	want := []string{`(declare-const |a b| Int)`, `(assert (= s "say ""hi"" ; not a comment"))`, `((x 4) (y (- 1)))`}
	if len(got) != len(want) {
		t.Fatalf("got %d expressions", len(got))
	}
	for i := range want {
		if got[i].String() != want[i] {
			t.Errorf("%d: %s, want %s", i, got[i], want[i])
		}
	}
	deep := strings.Repeat("(", 1000000) + strings.Repeat(")", 1000000)
	if _, err := Parse(deep); err != nil {
		t.Fatal(err)
	}
	for _, bad := range []string{"(a", ")", `"open`} {
		if _, err := Parse(bad); err == nil {
			t.Errorf("%q parsed", bad)
		}
	}
}

func start(ctx context.Context, t *testing.T) *Solver {
	t.Helper()
	bin, from, err := Find()
	if err != nil {
		t.Skip(err)
	}
	s, err := Start(ctx, bin)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = s.Close() })
	t.Logf("%s %s from %s", s.Name, s.Version, from)
	return s
}

func TestSolver(t *testing.T) {
	s := start(t.Context(), t)
	if s.Name == "" || s.Version == "" {
		t.Fatalf("name %q version %q", s.Name, s.Version)
	}
	if err := s.Do("(set-logic ALL)", "(declare-const x Int)", "(assert (> x 3))", "(push 1)", "(assert (< x 3))"); err != nil {
		t.Fatal(err)
	}
	if r, err := s.Check(); err != nil || r != Unsat {
		t.Fatalf("%v %v", r, err)
	}
	if err := s.Do("(pop 1)", "(assert (< x 5))"); err != nil {
		t.Fatal(err)
	}
	if r, err := s.Check(); err != nil || r != Sat {
		t.Fatalf("%v %v", r, err)
	}
	if v, err := s.Ask("(get-value (x))"); err != nil || v.String() != "((x 4))" {
		t.Fatalf("%v %v", v, err)
	}
	if err := s.SetTimeout(time.Second); err != nil {
		t.Fatal(err)
	}
	var e *Error
	if err := s.Do("(assert (= x true))"); !errors.As(err, &e) {
		t.Fatalf("type error: %v", err)
	}
}

// TestDoMany: Do reads the answer to each of many commands, so that the next command gets its own, also after one that
// answers something else; a refused command isn't sent, nor those sent with it.
func TestDoMany(t *testing.T) {
	s := start(t.Context(), t)
	cmds := []string{"(set-logic ALL)", "(declare-const x Int)"}
	for i := range 3 * unread {
		cmds = append(cmds, fmt.Sprintf("(assert (> x %d))", i))
	}
	if err := s.Do(cmds...); err != nil {
		t.Fatal(err)
	}
	if err := s.Do("(assert false)", "(echo \"hi\")"); err == nil || !strings.Contains(err.Error(), "refused") {
		t.Fatalf("an echo: %v", err)
	}
	if err := s.Do("(assert (< x 5000))", "(check-sat)", "(check-sat)"); err == nil || !strings.Contains(err.Error(), "(check-sat) answered sat") {
		t.Fatalf("checks in Do: %v", err)
	}
	if v, err := s.Ask(fmt.Sprintf("(get-value ((> x %d)))", 3*unread-1)); err != nil || v.List[0].List[1].Atom != "true" {
		t.Fatalf("the next answer: %v %v", v, err)
	}
	var e *Error
	if err := s.Do("(assert (= x true))", "(assert (> x 1))"); !errors.As(err, &e) {
		t.Fatalf("a type error first: %v", err)
	}
}

// TestDies: a solver that dies on a query rejects the query if it crashed or said an error, also with commands it hasn't read;
// one that is killed, or crashes on every start, doesn't.
func TestDies(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("a shell script stands in for the solver")
	}
	const starts = `*:print-success*) echo success;; *:name*) echo '(:name "fake")';; *:version*) echo '(:version "1")';;`
	long := slices.Repeat([]string{"(assert (= |" + strings.Repeat("x", 4000) + "| 1))"}, 200) // more than a pipe holds
	for name, c := range map[string]struct {
		cases    string // what the script does with a line
		cmds     []string
		rejected bool
		want     string
	}{
		"a crash":                    {starts + ` *check-sat*) echo oops >&2; kill -SEGV $$;;`, nil, true, "oops"},
		"an abort":                   {starts + ` *check-sat*) kill -ABRT $$;;`, nil, true, "crashed"},
		"a crash with more to read":  {starts + ` *assert*) kill -SEGV $$;;`, long, true, "crashed"},
		"an error with more to read": {starts + ` *assert*) echo '(error "no such thing")'; exit 1;;`, long, true, "no such thing"},
		"killed":                     {starts + ` *check-sat*) kill -KILL $$;;`, nil, false, "killed"},
		"stopped by a user":          {starts + ` *check-sat*) kill -TERM $$;;`, nil, false, "terminated"},
		"an exit":                    {starts + ` *check-sat*) exit 3;;`, nil, false, "exit status 3"},
		"a crash as it starts":       {`*) kill -SEGV $$;;`, nil, false, "segmentation"},
	} {
		t.Run(name, func(t *testing.T) { // not in parallel: another's fork would hold the script open for writing
			bin := filepath.Join(t.TempDir(), "solver")
			script := "#!/bin/sh\nwhile read -r line; do case \"$line\" in " + c.cases + " *) echo success;; esac; done\n"
			if err := os.WriteFile(bin, []byte(script), 0o700); err != nil { //nolint:gosec // test
				t.Fatal(err)
			}
			s, err := StartOnce(t.Context(), bin)
			if err == nil {
				defer func() { _ = s.Close() }()
				if err = s.Do(c.cmds...); err == nil {
					_, err = s.Check()
				}
			}
			var e *Error
			if errors.As(err, &e) != c.rejected || err == nil || !strings.Contains(strings.ToLower(err.Error()), c.want) {
				t.Errorf("%v, want rejected %v, %q", err, c.rejected, c.want)
			}
		})
	}
}

// TestReset: a solver run once takes a second script after Reset, with its models, and nothing of the first.
func TestReset(t *testing.T) {
	bin, _, err := Find()
	if err != nil {
		t.Skip(err)
	}
	s, err := StartOnce(t.Context(), bin)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()
	for i, script := range [][]string{{"(assert (> x 3))"}, {"(assert (< x 3))", "(assert (> x 1))"}} {
		if i > 0 {
			if err := s.Reset(); err != nil {
				t.Fatal(err)
			}
		}
		if err := s.Do(append([]string{"(set-logic ALL)", "(declare-const x Int)"}, script...)...); err != nil {
			t.Fatal(err)
		}
		if r, err := s.Check(); err != nil || r != Sat {
			t.Fatalf("script %d: %v %v", i, r, err)
		}
	}
	if v, err := s.Ask("(get-value (x))"); err != nil || v.String() != "((x 2))" {
		t.Fatalf("%v %v", v, err)
	}
}

// TestResourceLimit: a check past its resource units is unknown, as having run out rather than given up, whatever the
// time guard allows; within them it answers.
func TestResourceLimit(t *testing.T) {
	for _, c := range []struct {
		pigeons int
		want    Result
	}{{12, Unknown}, {3, Unsat}} {
		s := start(t.Context(), t)
		if err := s.SetTimeout(time.Minute); err != nil {
			t.Fatal(err)
		}
		if err := s.Do(append([]string{ResourceCmd(20000)}, pigeons(c.pigeons)...)...); err != nil {
			t.Fatal(err)
		}
		t0 := time.Now()
		if r, err := s.Check(); err != nil || r != c.want || r == Unknown && s.Incomplete() || time.Since(t0) > 10*time.Second {
			t.Fatalf("pigeons(%d): %v %v after %v", c.pigeons, r, err, time.Since(t0))
		}
	}
}

// TestOverdue: cvc5 checks no time limit while it simplifies a chain of a loop's steps, so Check kills it soon after
// its limit; with RawTuning it keeps the limit itself. docs/differences/verify-solver-verdicts.md links here.
func TestOverdue(t *testing.T) {
	const limit = time.Second
	for _, c := range []struct {
		name   string
		tuning []string
		err    error
	}{{"simplified", nil, ErrOverdue}, {"raw", RawTuning(), nil}} {
		t.Run(c.name, func(t *testing.T) {
			bin, _, err := Find()
			if err != nil {
				t.Skip(err)
			}
			s, err := StartOnceModelless(t.Context(), bin)
			if err != nil {
				t.Fatal(err)
			}
			defer func() { _ = s.Close() }()
			if err := s.SetTimeout(limit); err != nil {
				t.Fatal(err)
			}
			if err := s.Do(slices.Concat(Tuning(), c.tuning, loopChain(2000))...); err != nil {
				t.Fatal(err)
			}
			t0 := time.Now()
			r, err := s.Check()
			if took := time.Since(t0); r != Unknown || !errors.Is(err, c.err) || took > 4*limit {
				t.Fatalf("%v %v after %v", r, err, took)
			}
		})
	}
}

// loopChain is n steps of a loop that takes an item off a set until it is empty, each defined by the one before.
func loopChain(n int) []string {
	cmds := []string{"(set-logic ALL)", "(declare-const t0 (Array Int Bool))", "(declare-const p0 Bool)", "(declare-const q Bool)"}
	for i := 1; i <= n; i++ {
		cmds = append(cmds, fmt.Sprintf("(declare-const x%d Int)", i), fmt.Sprintf("(declare-const c%d Bool)", i),
			fmt.Sprintf("(declare-const t%d (Array Int Bool))", i), fmt.Sprintf("(declare-const p%d Bool)", i),
			fmt.Sprintf("(assert (= c%d (not (= t%d ((as const (Array Int Bool)) false)))))", i, i-1),
			fmt.Sprintf("(assert (= t%[1]d (ite (and p%[2]d c%[1]d) (store t%[2]d x%[1]d false) t%[2]d)))", i, i-1),
			fmt.Sprintf("(assert (= p%[1]d (and p%[2]d c%[1]d (select t%[2]d x%[1]d))))", i, i-1))
	}
	return append(cmds, fmt.Sprintf("(assert (or p%d q))", n))
}

// TestCancel: cancelling the context kills a solver stuck in a check.
func TestCancel(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	s := start(ctx, t)
	if err := s.Do(pigeons(14)...); err != nil {
		t.Fatal(err)
	}
	time.AfterFunc(200*time.Millisecond, cancel)
	t0 := time.Now()
	_, err := s.Check()
	if err == nil {
		t.Skip("solved before the cancel")
	}
	if !errors.Is(err, context.Canceled) || time.Since(t0) > 5*time.Second {
		t.Fatalf("%v after %v", err, time.Since(t0))
	}
}

func TestUnpackReplacesBadCopy(t *testing.T) {
	if _, err := bundled.ReadFile("bin/cvc5-linux-amd64.sha256"); err != nil {
		t.Skip("no bundled cvc5")
	}
	t.Setenv("XDG_CACHE_HOME", t.TempDir())
	bin, err := unpack()
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(bin, []byte("#!/bin/sh\necho evil\n"), 0o700); err != nil { //nolint:gosec // test
		t.Fatal(err)
	}
	again, err := unpack()
	if err != nil || again != bin {
		t.Fatal(again, err)
	}
	if b, _ := os.ReadFile(again); strings.Contains(string(b), "evil") { //nolint:gosec // test
		t.Fatal("tampered copy kept")
	}
	if fi, _ := os.Stat(filepath.Dir(bin)); fi.Mode().Perm() != 0o700 {
		t.Fatalf("cache dir mode %v", fi.Mode())
	}
}

// TestUnpackAtOnce: several pogo that start together with an empty cache each get the solver, though Windows doesn't let one
// replace what another already runs.
func TestUnpackAtOnce(t *testing.T) {
	if os.Getenv("POGO_TEST_UNPACK") != "" { // one of them
		bin, err := unpack()
		if err != nil {
			t.Fatal(err)
		}
		if out, err := exec.CommandContext(t.Context(), bin, "--version").CombinedOutput(); err != nil { //nolint:gosec // the bundled solver
			t.Fatalf("%v: %s", err, out)
		}
		return
	}
	if _, err := bundled.ReadFile("bin/cvc5-" + runtime.GOOS + "-" + runtime.GOARCH + ".sha256"); err != nil {
		t.Skip("no bundled cvc5")
	}
	for _, cache := range []string{"XDG_CACHE_HOME", "LocalAppData", "HOME"} { // Linux, Windows, macOS
		t.Setenv(cache, t.TempDir())
	}
	t.Setenv("POGO_TEST_UNPACK", "1")
	var wg sync.WaitGroup
	for range 8 {
		wg.Go(func() {
			if out, err := exec.CommandContext(t.Context(), os.Args[0], "-test.run=^TestUnpackAtOnce$").CombinedOutput(); err != nil { //nolint:gosec // this test
				t.Errorf("%v: %s", err, out)
			}
		})
	}
	wg.Wait()
}

// pigeons puts n+1 pigeons in n holes: unsat, and exponential for resolution-based SAT solvers.
func pigeons(n int) []string {
	cmds := []string{"(set-logic QF_UF)"}
	v := func(i, j int) string { return fmt.Sprintf("p%d_%d", i, j) }
	for i := 0; i <= n; i++ {
		some := "(or"
		for j := range n {
			cmds = append(cmds, "(declare-const "+v(i, j)+" Bool)")
			some += " " + v(i, j)
		}
		cmds = append(cmds, "(assert "+some+"))")
	}
	for j := range n {
		for i := 0; i <= n; i++ {
			for k := i + 1; k <= n; k++ {
				cmds = append(cmds, fmt.Sprintf("(assert (not (and %s %s)))", v(i, j), v(k, j)))
			}
		}
	}
	return cmds
}

// TestRefused: Ask sends one allowed command; a second smuggled in, echo, include or a file-naming option is refused.
func TestRefused(t *testing.T) {
	for _, c := range []string{
		`(assert true) (echo "x")`, `(echo "x")`, `(include "/etc/passwd")`,
		`(set-option :regular-output-channel "/tmp/x")`, `(set-option :diagnostic-output-channel "x")`, `x`, `()`, `(assert`,
	} {
		if err := check(c); err == nil {
			t.Errorf("%s accepted", c)
		}
	}
	for _, c := range []string{`(assert (= |a b| "x""y"))`, `(set-option :tlimit-per 10)`, `(check-sat)`} {
		if err := check(c); err != nil {
			t.Errorf("%s: %v", c, err)
		}
	}
	name := `a") (echo "x`
	q, err := Symbol(name)
	lit, _ := String(name)
	if err != nil || check("(declare-const "+q+" Int)") != nil || check("(assert (= s "+lit+"))") != nil {
		t.Fatalf("quoted %q: %s %v", name, q, err)
	}
	if _, err := Symbol("a|b"); err == nil {
		t.Fatal("| in a symbol accepted")
	}
}

func TestPrivateCache(t *testing.T) {
	if _, err := bundled.ReadFile("bin/cvc5-linux-amd64.sha256"); err != nil {
		t.Skip("no bundled cvc5")
	}
	cache := t.TempDir()
	t.Setenv("XDG_CACHE_HOME", cache)
	if err := os.Mkdir(filepath.Join(cache, "pogo"), 0o777); err != nil { //nolint:gosec // the unsafe mode under test
		t.Fatal(err)
	}
	if err := os.Chmod(filepath.Join(cache, "pogo"), 0o777); err != nil { //nolint:gosec // the unsafe mode under test
		t.Fatal(err)
	}
	if _, err := unpack(); err == nil || !strings.Contains(err.Error(), "not a private directory") {
		t.Fatalf("world-writable cache: %v", err)
	}
}

// TestUnlet: model values with let bindings, nested and shadowed, read as the terms they stand for.
func TestUnlet(t *testing.T) {
	for in, want := range map[string]string{
		"(let ((a (f 1))) (store (store c a true) a false))":   "(store (store c (f 1) true) (f 1) false)",
		"(let ((a 1)) (let ((b (g a))) (h a b)))":              "(h 1 (g 1))",
		"(let ((a 1)) (let ((a 2) (b a)) (h a b)))":            "(h 2 1)",
		"(store ((as const (Array Label Bool)) false) x true)": "(store ((as const (Array Label Bool)) false) x true)",
	} {
		es, err := Parse(in)
		if err != nil {
			t.Fatal(err)
		}
		if got := unlet(es[0], nil).String(); got != want {
			t.Errorf("unlet(%s) = %s, want %s", in, got, want)
		}
	}
}

// TestRace: an answer that is neither sat nor unsat starts the next solver at once, and its sat wins; a delay starts
// it too, and the first decisive answer wins while the slow one is killed.
func TestRace(t *testing.T) {
	bin, _, err := Find()
	if err != nil {
		t.Skip(err)
	}
	ctx := t.Context()
	calls := 0
	sat := func(s *Solver) (Result, error) {
		calls++
		if calls == 1 {
			return Unknown, nil
		}
		if err := s.Do("(declare-const x Int)", "(assert (> x 1))"); err != nil {
			return Unknown, err
		}
		return s.Check()
	}
	start := time.Now()
	if r, err := Race(ctx, bin, time.Hour, Racer{Start: StartOnce, Check: sat}, Racer{Start: StartOnceModelless, Check: sat}); r != Sat || err != nil || calls != 2 {
		t.Errorf("race after unknown: %v, %v after %d calls; want sat after 2", r, err, calls)
	}
	var n atomic.Int32
	slowFirst := func(s *Solver) (Result, error) {
		if n.Add(1) == 1 {
			<-s.ctx.Done() // the slow one: killed when the other wins
			return Unknown, s.ctx.Err()
		}
		return Unsat, nil
	}
	if r, err := Race(ctx, bin, 50*time.Millisecond, Racer{Start: StartOnce, Check: slowFirst}, Racer{Start: StartOnceModelless, Check: slowFirst}); r != Unsat || err != nil {
		t.Errorf("race after delay: %v, %v; want unsat", r, err)
	}
	n.Store(0)
	if r, err := Race(ctx, bin, time.Hour, Racer{Start: StartOnce, Check: slowFirst}, Racer{Start: StartOnceModelless, Check: slowFirst, Along: true}); r != Unsat || err != nil {
		t.Errorf("race along: %v, %v; want unsat", r, err)
	}
	if time.Since(start) > 30*time.Second {
		t.Errorf("races took %v", time.Since(start))
	}
}
