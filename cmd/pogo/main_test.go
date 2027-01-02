package main

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

	"golang.org/x/sync/errgroup"

	"github.com/pogo-p/pogo/internal/config"
	"github.com/pogo-p/pogo/internal/p"
)

// TestWriteTraceSymlinks: links planted in the output directory can't redirect a trace outside the config's directory.
func TestWriteTraceSymlinks(t *testing.T) {
	outside := filepath.Join(t.TempDir(), "victim")
	if err := os.WriteFile(outside, []byte("keep"), 0o600); err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	cfg := config.Default(dir)
	r := p.Result{Test: "Main", Bug: &p.Bug{Msg: "boom"}}
	if err := os.MkdirAll(filepath.Join(dir, cfg.Output.Dir), 0o750); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(outside, filepath.Join(dir, cfg.Output.Dir, traceFile("Main", map[string]bool{}))); err != nil {
		t.Fatal(err)
	}
	path, err := writeTrace(cfg, r, "", map[string]bool{})
	if err != nil {
		t.Fatal(err)
	}
	if b, _ := os.ReadFile(outside); string(b) != "keep" { //nolint:gosec // the test's own temp file
		t.Fatalf("followed the file symlink: victim now %q", b)
	}
	if st, err := os.Lstat(path); err != nil || !st.Mode().IsRegular() {
		t.Fatalf("trace %s: %v %v", path, st, err)
	}

	dir = t.TempDir() // the output directory itself a link to elsewhere
	cfg = config.Default(dir)
	if err := os.Symlink(filepath.Dir(outside), filepath.Join(dir, cfg.Output.Dir)); err != nil {
		t.Fatal(err)
	}
	if _, err := writeTrace(cfg, r, "", map[string]bool{}); err == nil {
		t.Fatal("wrote through a directory link that leaves the config's directory")
	}
}

func TestTraceFile(t *testing.T) {
	traces := map[string]bool{}
	if a, b := traceFile("Foo", traces), traceFile("foo", traces); a == b || traceFile("CON", traces) != "trace-CON.txt" {
		t.Fatalf("Foo %s, foo %s", a, b)
	}
}

// TestTracePath: check and gen print a trace's path relative to the working directory, or in full when it is outside it,
// and always in full in json.
func TestTracePath(t *testing.T) {
	dir, bug := t.TempDir(), filepath.Join("sub", "bug.p")
	t.Chdir(dir)
	write(t, ".pogo.yml", "", "go.mod", genMod, "main.go", genHead+"\t<-ctx.Done()\n\t<-make(chan int)\n}\n",
		bug, "machine Main { start state S { entry { assert false; } } }\n")
	mainTrace, genTrace := filepath.Join("pogo-out", "trace-Main.txt"), filepath.Join("pogo-out", "trace-demo.Shutdown.txt")
	for _, tc := range []struct {
		wd   string
		args []string
		want string
	}{
		{".", []string{"check", bug}, "; trace: " + mainTrace + "\n"},
		{".", []string{"gen"}, "; trace: " + genTrace + "\n"},
		{"sub", []string{"check", "bug.p"}, "; trace: " + filepath.Join(dir, mainTrace) + "\n"},
	} {
		t.Chdir(filepath.Join(dir, tc.wd))
		if out := pogo(t, 1, tc.args...); !strings.Contains(out, tc.want) {
			t.Errorf("%s in %s: no %q in\n%s", tc.args[0], tc.wd, tc.want, out)
		}
	}
	t.Chdir(dir)
	var got struct{ TraceFile string }
	if out := pogo(t, 1, "check", "-f", "json", bug); json.Unmarshal([]byte(out), &got) != nil || got.TraceFile != filepath.Join(dir, mainTrace) {
		t.Errorf("json: %q, want the full path in\n%s", got.TraceFile, out)
	}
}

// TestVersionCommand: version prints pogo's version, then the cvc5 it runs; the old solver command is gone.
func TestVersionCommand(t *testing.T) {
	var out, errb strings.Builder
	if code := run(t.Context(), []string{"version"}, &out, &errb); code != 0 {
		t.Skip(errb.String())
	}
	lines := strings.Split(strings.TrimSpace(out.String()), "\n")
	if len(lines) != 2 || lines[0] != "pogo "+version || !strings.HasPrefix(lines[1], "cvc5 ") {
		t.Fatalf("%q", out.String())
	}
	if code := run(t.Context(), []string{"solver"}, &out, &errb); code != 2 {
		t.Fatalf("solver: exit %d, want 2 (unknown command)", code)
	}
}

// TestLintCommand: lint on a fresh module passes, then a finding, --disable and a bad --enable.
func TestLintCommand(t *testing.T) {
	t.Chdir(t.TempDir())
	var out, errb strings.Builder
	must := func(want int, args ...string) {
		t.Helper()
		out.Reset()
		errb.Reset()
		if code := run(t.Context(), args, &out, &errb); code != want {
			t.Fatalf("%v: exit %d, want %d\n%s%s", args, code, want, out.String(), errb.String())
		}
	}
	for name, src := range map[string]string{
		"go.mod":  "module demo\n\ngo 1.27\n",
		"main.go": "package main\n\nimport (\n\t\"context\"\n\t\"os\"\n\t\"os/signal\"\n)\n\nfunc main() {\n\tctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)\n\tdefer stop()\n\t<-ctx.Done()\n}\n",
	} {
		if err := os.WriteFile(name, []byte(src), 0o600); err != nil { //nolint:gosec // the test's own files
			t.Fatal(err)
		}
	}
	must(0, "lint")
	if err := os.WriteFile("nap.go", []byte("package main\n\nimport (\"context\"; \"time\")\n\nfunc nap(ctx context.Context) { time.Sleep(1) }\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	must(1, "lint")
	if want := `nap.go:5:33: warning: time.Sleep ignores ctx (sleep)
    5 | func nap(ctx context.Context) { time.Sleep(1) }
      |                                 ^
  why: a shutdown waits until it is over
  fix: wait for ctx.Done() or a time.Timer in a select

`; out.String() != want {
		t.Fatalf("lint:\n%swant:\n%s", out.String(), want)
	}
	must(0, "lint", "--disable=sleep")
	must(2, "lint", "--enable=bogus")

	// what lint isn't sure about is only counted, and an ignore comment for it counts as used
	for _, c := range []struct{ body, more, strict string }{
		{"go f()", "pogo: 1 more that lint isn't sure about: --strict shows them\n", "nap.go:4:2: warning: goroutine without"},
		{"//pogo:ignore goctx f ends by itself\n\tgo f()", "", ""},
	} {
		if err := os.WriteFile("nap.go", []byte("package main\n\nfunc nap(f func()) {\n\t"+c.body+"\n}\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		must(0, "lint")
		if out.Len() > 0 || errb.String() != c.more {
			t.Errorf("lint: %s%s", out.String(), errb.String())
		}
		for _, strict := range []string{"--strict", "--set=lint.strict=true"} {
			must(min(1, len(c.strict)), "lint", strict)
			if !strings.HasPrefix(out.String(), c.strict) || errb.Len() > 0 {
				t.Errorf("lint %s: %s%s", strict, out.String(), errb.String())
			}
		}
	}
}

// TestLintIgnore: a //pogo:ignore comment silences its rule on its line and no more, and one that does nothing is a finding.
func TestLintIgnore(t *testing.T) {
	t.Chdir(t.TempDir())
	const slept, left = "time.Sleep ignores ctx (sleep)", "sleep has nothing to warn of here (ignore)"
	const form = "this silences nothing without a rule and a reason (ignore)"
	for _, c := range []struct {
		body string // from line 6 on
		args []string
		want []string
	}{
		{body: "//pogo:ignore sleep a pause of the hardware\ntime.Sleep(1)"},
		{body: "time.Sleep(1) //pogo:ignore sleep a pause of the hardware"},
		{body: "//pogo:ignore sleep a pause\n// of the hardware\n\ntime.Sleep(1)"},
		{body: "//pogo:ignore ctxroot,sleep a pause\ntime.Sleep(time.Duration(len(context.Background().Err().Error())))"},
		{body: "//pogo:ignore sleep one\ntime.Sleep(1)\ntime.Sleep(2)", want: []string{"8:1: " + slept}},
		{body: "time.Sleep(1) //pogo:ignore sleep one\ntime.Sleep(2)", want: []string{"7:1: " + slept}},
		{body: "//pogo:ignore sleep\ntime.Sleep(1)", want: []string{"6:1: " + form, "7:1: " + slept}},
		{body: "//pogo:ignore", want: []string{"6:1: " + form}},
		{body: "//pogo:ignore nap a pause", want: []string{`6:1: no rule is called "nap" (ignore)`}},
		{body: "//pogo:ignore sleep a pause", want: []string{"6:1: " + left}},
		{body: "//pogo:ignore goctx another rule\ntime.Sleep(1)", want: []string{"6:1: goctx has nothing to warn of here (ignore)", "7:1: " + slept}},
		{body: "//pogo:ignore sleep it didn't run\ntime.Sleep(1)", args: []string{"--disable=sleep"}},
		{body: "//pogo:ignored is another word\ntime.Sleep(1)", want: []string{"7:1: " + slept}},
	} {
		for name, src := range map[string]string{
			"go.mod": "module demo\n\ngo 1.27\n",
			"nap.go": "package demo\n\nimport (\"context\"; \"time\")\nvar _, _ = context.Background, time.Sleep\nfunc nap(ctx context.Context) {\n" + c.body + "\n}\n",
		} {
			if err := os.WriteFile(name, []byte(src), 0o600); err != nil { //nolint:gosec // the test's own files
				t.Fatal(err)
			}
		}
		var out, errb strings.Builder
		code := run(t.Context(), append([]string{"lint"}, c.args...), &out, &errb)
		var got []string // each warning's first line
		for l := range strings.Lines(out.String()) {
			if at, msg, ok := strings.Cut(strings.TrimSpace(l), " warning: "); ok {
				got = append(got, strings.TrimPrefix(at, "nap.go:")+" "+msg)
			}
		}
		if !slices.Equal(got, c.want) || (code != 0) != (len(c.want) > 0) || errb.Len() > 0 {
			t.Errorf("%s\nexit %d\n%s%swant %q", c.body, code, out.String(), errb.String(), c.want)
		}
	}
}

// set is args with each key=value as a --set.
func set(args []string, kvs ...string) []string {
	for _, kv := range kvs {
		args = append(args, "--set", kv)
	}
	return args
}

// fastConfig is the verify tests' run config (absolute: tests change directory).
var fastConfig, _ = filepath.Abs("testdata/fast.yml")

// vset is verify's arguments under fastConfig, with each key=value of verify's settings as a --set.
func vset(kvs ...string) []string { return withVerify([]string{"verify", "--config", fastConfig}, kvs) }

// vfile is vset reading the .pogo.yml found, for a test that writes its own.
func vfile(kvs ...string) []string { return withVerify([]string{"verify"}, kvs) }

// withVerify is args with each key=value of verify's settings as a --set.
func withVerify(args, kvs []string) []string {
	for _, kv := range kvs {
		args = append(args, "--set", "verify."+kv)
	}
	return args
}

// TestDevLimits: --dev shortens the file's limits but not those --set gives.
func TestDevLimits(t *testing.T) {
	t.Chdir(t.TempDir())
	fs := flags("verify", os.Stderr)
	config.Flags(fs, true)
	if err := fs.Parse([]string{"--set", "verify.timeout=40s"}); err != nil {
		t.Fatal(err)
	}
	cfg, err := config.Load(".", fs)
	if err != nil {
		t.Fatal(err)
	}
	devLimits(cfg)
	if v := cfg.Verify; v.Timeout != 40*time.Second || v.Depth != 5 || v.Machines != 2 || v.ExploreTimeout != 20*time.Second {
		t.Errorf("verify %+v", v)
	}
}

// TestVerifyDeterministic: verify.deterministic proves the lock as the clock does, and its settings hash differs.
func TestVerifyDeterministic(t *testing.T) {
	lock := "../../testdata/pogo/verify/6_DistributedLock/PSrc"
	settings := map[string]string{}
	for _, det := range []string{"false", "true"} {
		var out, errb strings.Builder
		if code := run(t.Context(), append(vset("strategy=proof", "deterministic="+det), "-f", "json", lock), &out, &errb); code != 0 {
			t.Fatalf("deterministic=%s: exit %d: %s%s", det, code, out.String(), errb.String())
		}
		var res struct {
			Settings string `json:"settings"`
		}
		if err := json.Unmarshal([]byte(out.String()), &res); err != nil {
			t.Fatal(err)
		}
		settings[det] = res.Settings
	}
	if settings["false"] == settings["true"] {
		t.Errorf("one settings hash for both: %q", settings)
	}
}

// TestVerifyClosedEntry: an entry that reads nothing before writing it is proved by running it, every choose tried,
// at the default unroll; one choice breaking its assert fails it.
func TestVerifyClosedEntry(t *testing.T) {
	src := `machine Tester {
    start state Start {
        entry {
            var todo: set[int]; var seen: set[int]; var u: int;
            todo += (0);
            while (sizeof(todo) > 0) {
                u = choose(todo);
                todo -= (u);
                if (!(u in seen)) { seen += (u); if (u < 4) { todo += (u + 1); todo += (u + 2); } }
            }
            assert sizeof(seen) == 6;
            goto Done;
        }
    }
    state Done { }
}
Theorem T { invariant ran: forall (t: Tester) :: t is Start || t is Done; }
Proof P { prove T; }
`
	for _, c := range []struct {
		want, wrong string
		code        int
	}{{"== 6", "== 6", 0}, {"== 6", "== 5", 1}} {
		dir := t.TempDir()
		file := filepath.Join(dir, "closed.p")
		if err := os.WriteFile(file, []byte(strings.Replace(src, c.want, c.wrong, 1)), 0o600); err != nil {
			t.Fatal(err)
		}
		var out, errb strings.Builder
		if code := run(t.Context(), append(vset("strategy=proof", "timeout=2s"), file), &out, &errb); code != c.code {
			t.Errorf("assert %s: exit %d, want %d: %s%s", c.wrong, code, c.code, out.String(), errb.String())
		}
	}
}

// TestFlags: GNU style, so short forms bundle and a single-dash long name is an error with a hint; tuning is config,
// a tuning flag is an error naming its key; --set sets one for a run.
func TestFlags(t *testing.T) {
	var out, errb strings.Builder
	if code := run(t.Context(), []string{"check", "-lx", "../../testdata/pogo/check/retry-ok"}, &out, &errb); code != 0 {
		t.Fatalf("exit %d: %s", code, errb.String())
	}
	if code := run(t.Context(), []string{"check", "-exhaustive", "."}, &out, &errb); code != 2 || !strings.Contains(errb.String(), "two dashes: --exhaustive") {
		t.Fatalf("exit %d: %s", code, errb.String())
	}
	errb.Reset()
	if code := run(t.Context(), []string{"check", "--schedules", "5", "."}, &out, &errb); code != 2 ||
		!strings.Contains(errb.String(), "set check.schedules in .pogo.yml") {
		t.Fatalf("--schedules: exit %d: %s", code, errb.String())
	}
	errb.Reset()
	if code := run(t.Context(), []string{"verify", "--timeout", "5s"}, &out, &errb); code != 2 ||
		!strings.Contains(errb.String(), "set verify.timeout in .pogo.yml") {
		t.Fatalf("--timeout: exit %d: %s", code, errb.String())
	}
	if code := run(t.Context(), set([]string{"check", "-x", "../../testdata/pogo/check/starve"}, "check.pct=2"), &out, &errb); code != 2 || !strings.Contains(errb.String(), "choose one") {
		t.Fatalf("check.pct with -x: exit %d: %s", code, errb.String())
	}
	out.Reset()
	starve, err := filepath.Abs("../../testdata/pogo/check/starve")
	if err != nil {
		t.Fatal(err)
	}
	t.Chdir(t.TempDir()) // the bug's trace goes to ./pogo-out
	for _, kv := range []string{"check.pct=1", "check.fair-pct=1", "check.probabilistic=6"} {
		args := set([]string{"check", starve}, "check.workers=1", kv)
		if code := run(t.Context(), args, &out, &errb); code != 1 || !strings.Contains(out.String(), ", "+kv+" after") {
			t.Fatalf("%s: exit %d: %s", kv, code, out.String())
		}
		out.Reset()
	}
	ping := filepath.Join(t.TempDir(), "ping.p")
	if err := os.WriteFile(ping, []byte("event ping;\nmachine Main { start state S { entry { send this, ping; } on ping do { send this, ping; } } }\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	long := filepath.Join(t.TempDir(), "long.p") // each step is a new state, so -x goes on
	if err := os.WriteFile(long, []byte("event ping;\nmachine Main { var n: int; start state S { entry { send this, ping; } on ping do { assert n >= 0; n = n + 1; send this, ping; } } }\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if code := run(t.Context(), set([]string{"check", ping}, "check.fail-on-maxsteps=true", "check.max-steps=20"), &out, &errb); code != 1 || !strings.Contains(out.String(), "still running after 200 steps") {
		t.Fatalf("check.fail-on-maxsteps: exit %d: %s", code, out.String())
	}
	out.Reset()
	if code := run(t.Context(), set([]string{"check", "-x", long}, "check.fail-on-maxsteps=true", "check.max-steps=20"), &out, &errb); code != 1 || !strings.Contains(out.String(), "BUG ") || !strings.Contains(out.String(), "still running after") {
		t.Fatalf("check -x, check.fail-on-maxsteps: exit %d: %s", code, out.String())
	}
	out.Reset()
	if code := run(t.Context(), set([]string{"check", ping}, "check.timeout=1s", "check.schedules=1000000000", "check.max-steps=20"), &out, &errb); code != 0 || !strings.Contains(out.String(), "then the timeout") {
		t.Fatalf("check.timeout: exit %d: %s", code, out.String())
	}
	out.Reset()
	for _, args := range [][]string{{"check", ping, "--set", "check.schedules=1"}, {"check", "-x", long}} { // no schedule ends in time
		args = set(args, "check.timeout=100ms", "check.max-steps=1000000000")
		if code := run(t.Context(), args, &out, &errb); code != 1 || !strings.Contains(out.String(), "nothing was checked") {
			t.Fatalf("%v: exit %d: %s", args, code, out.String())
		}
		out.Reset()
	}
	wide := filepath.Join(t.TempDir(), "wide.p") // twice the states with each ping: past 1 MB when first looked at
	if err := os.WriteFile(wide, []byte("event ping;\nmachine Main { var n: int; start state S { entry { send this, ping; } on ping do { n = 2 * n + choose(2); send this, ping; } } }\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	limited := set([]string{"check", "-x", wide}, "check.search-memory=1", "check.max-steps=60")
	if code := run(t.Context(), limited, &out, &errb); code != 0 || !strings.Contains(out.String(), "memory limit (check.search-memory)") {
		t.Fatalf("check.search-memory: exit %d: %s", code, out.String())
	}
	out.Reset()
	grows := filepath.Join(t.TempDir(), "grows.p") // Many is in any of 300 situations, Few in one of 2, and Hub follows Many
	if err := os.WriteFile(grows, []byte(`event tick; event at: int;
machine Many { var n: int; var hub: machine; start state S { entry (h: machine) { hub = h; send this, tick; } on tick do { n = (n + choose(300)) % 300; send hub, at, n; send this, tick; } } }
machine Few { var b: bool; var hub: machine; start state S { entry (h: machine) { hub = h; send this, tick; } on tick do { b = $; send hub, at, 0; send this, tick; } } }
//pogo:mirrors Hub
machine Hub { var n: int; start state S { entry { new Many(this); new Few(this); } on at do (m: int) { n = m; } } }
test T [main = Hub]: { Hub, Many, Few };
`), 0o600); err != nil {
		t.Fatal(err)
	}
	if code := run(t.Context(), set([]string{"check", "-x", grows}, "check.schedules=110000"), &out, &errb); code != 0 || !strings.Contains(out.String(), "these machines are in: Many (") || strings.Contains(out.String(), "Hub (") {
		t.Fatalf("what grows: exit %d: %s%s", code, out.String(), errb.String())
	}
	out.Reset()
	if code := run(t.Context(), set([]string{"check", starve}, "check.pos=true", "check.probabilistic=2"), &out, &errb); code != 2 || !strings.Contains(errb.String(), "choose one") {
		t.Fatalf("check.pos with check.probabilistic: exit %d: %s", code, errb.String())
	}
	errb.Reset()
	if code := run(t.Context(), set([]string{"check", "--coverage", starve}, "check.schedules=5"), &out, &errb); code != 0 || !strings.Contains(out.String(), "states entered") || !strings.Contains(out.String(), "in 3 machine kinds") {
		t.Fatalf("--coverage: exit %d: %s", code, out.String())
	}
	missed := filepath.Join(t.TempDir(), "missed.p")
	if err := os.WriteFile(missed, []byte("machine Main { start state S { entry { if (1 > 2) { new Other(); } } } state T { } }\nmachine Other { start state U { } }\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	out.Reset()
	if code := run(t.Context(), []string{"check", "-x", missed}, &out, &errb); code != 0 || !strings.Contains(out.String(), "entered 1 of 3 states of the machines; no schedule enters Main.T, Other.U\n") {
		t.Fatalf("states never entered: exit %d: %s", code, out.String())
	}
	if code := run(t.Context(), []string{"check", "--help"}, &out, &errb); code != 0 {
		t.Fatalf("--help exit %d", code)
	}
}

// TestOutputPrintable: a hostile checkout can't put terminal escapes on the user's screen, nor end a comment in the
// model gen writes: paths, //line names and //pogo: comments, in errors, traces' paths, explain and gen.
func TestOutputPrintable(t *testing.T) {
	const esc = "\x1b]0;PWNED\a"
	dir := filepath.Join(t.TempDir(), "a"+esc)
	if err := os.Mkdir(dir, 0o750); err != nil {
		t.Skip(err) // Windows has no such names
	}
	t.Chdir(dir)
	for name, src := range map[string]string{
		"bug.p":  "machine Main { start state S { entry { assert false; } } }\n",
		"go.mod": "module demo\n\ngo 1.27\n",
		"main.go": "package main\n\nimport (\n\t\"net/http\"\n\t\"os\"\n\t\"os/signal\"\n)\n\n/*line x" + esc + "\nmachine Evil {}.go:1:1*/func main() {\n" +
			"\tsignal.Notify(make(chan os.Signal, 1))\n\t//pogo:guard " + esc + "\n\t_, _ = http.DefaultClient.Do(nil)\n" +
			"\t<-make(chan int) //" + esc + "\n}\n",
	} {
		if err := os.WriteFile(name, []byte(src), 0o600); err != nil { //nolint:gosec // the test's own files
			t.Fatal(err)
		}
	}
	for _, tc := range []struct {
		args []string
		code int
		says string // with the escapes replaced
	}{
		{[]string{"check", "./none" + esc}, 2, "none?]0;PWNED?"},
		{[]string{"check", "bug.p"}, 1, "trace: "},
		{[]string{"explain"}, 0, "guard  ?]0;PWNED?: "},
		{[]string{"gen"}, 1, "<-make(chan int) //?]0;PWNED?"},
	} {
		var out, errb strings.Builder
		code := run(t.Context(), tc.args, &out, &errb)
		if all := out.String() + errb.String(); code != tc.code || !strings.Contains(all, tc.says) || strings.ContainsAny(all, "\x1b\x07") {
			t.Errorf("%q: exit %d, want %d and %q: %q", tc.args, code, tc.code, tc.says, all)
		}
	}
	model, err := os.ReadFile(filepath.Join("p", "lifecycle.p"))
	if err != nil {
		t.Fatal(err)
	}
	if strings.ContainsAny(string(model), "\x1b\x07") || strings.Contains(string(model), "\nmachine Evil") {
		t.Errorf("a file name ends a comment in the model:\n%s", model)
	}
}

// TestVerifyCommand: pogo verify exits 0 on a proved model and 1 on one whose invariant fails, text and json. The
// proved one is the corrected 6_DistributedLock: upstream's can't show eGrant's target isn't null.
func TestVerifyCommand(t *testing.T) {
	var out, errb strings.Builder
	lock := "../../testdata/pogo/verify/6_DistributedLock/PSrc"
	if code := run(t.Context(), append(vset(), lock), &out, &errb); code != 0 || !strings.Contains(out.String(), "verified:") {
		t.Fatalf("exit %d: %s%s", code, out.String(), errb.String())
	}
	out.Reset()
	if code := run(t.Context(), append(vset(), "-f", "json", "../../testdata/pogo/tutorial/5_Consensus/PSrc"), &out, &errb); code != 1 {
		t.Fatalf("exit %d: %s%s", code, out.String(), errb.String())
	}
	var res struct {
		OK       bool     `json:"ok"`
		Unproven []string `json:"unproven_premises"`
	}
	if err := json.Unmarshal([]byte(out.String()), &res); err != nil || res.OK || len(res.Unproven) != 1 {
		t.Errorf("json %+v (%v): %s", res, err, out.String())
	}
}

// TestSearchReportUntraced: each invariant without a counterexample is named, and "found" hedges the claim when the
// solver gave up somewhere.
func TestSearchReportUntraced(t *testing.T) {
	r := &p.VerifyResult{Search: p.Search{Depth: 3, Machines: 1, Reached: []int{3}, Keys: 3,
		Untraced: []string{"invariant same"}}}
	var b strings.Builder
	searchReport(&b, r)
	if want := "no counterexample for invariant same: no trace"; !strings.Contains(b.String(), want) {
		t.Errorf("got %q, want %q", b.String(), want)
	}
	r.Search.Unknown = []string{"M, M, 2 steps"}
	b.Reset()
	searchReport(&b, r)
	for _, want := range []string{"no counterexample found for invariant same", "search incomplete: the solver gave up at M, M, 2 steps"} {
		if !strings.Contains(b.String(), want) {
			t.Errorf("got %q, want %q", b.String(), want)
		}
	}
}

// TestSearchReportNothing: a search no world gave an initial state fails, and claims nothing about counterexamples;
// with a state in some world, the empty ones are named beside it.
func TestSearchReportNothing(t *testing.T) {
	r := &p.VerifyResult{Search: p.Search{Depth: 3, Machines: 2, Reached: []int{3, 3}, Empty: []int{1, 2},
		Untraced: []string{"invariant same"}}}
	var b strings.Builder
	searchReport(&b, r)
	if got := b.String(); !strings.Contains(got, "FAIL search checked nothing: the init conditions leave no initial state in any world of 1 to 2 machines") ||
		strings.Contains(got, "no counterexample") {
		t.Errorf("got %q", got)
	}
	r.Search.Empty = []int{1}
	b.Reset()
	searchReport(&b, r)
	if got := b.String(); !strings.Contains(got, "no counterexample for invariant same") || !strings.Contains(got, "1 machine: no initial state, 2 machines: 3 steps") {
		t.Errorf("got %q", got)
	}
}

// TestVerifyAnnounceAfterSend: B may announce before A's later announce, so check finds the spec's assert broken and
// verify doesn't prove it; announcing before the send, both pass.
func TestVerifyAnnounceAfterSend(t *testing.T) {
	t.Chdir(t.TempDir())
	src := `event eGo; event eDone; event eSeen;
pure b(): B;
init-condition b() is B;
machine A {
    start state S { entry { send b(), eGo; announce eDone; goto Sent; } }
    state Sent {}
}
machine B { start state S { on eGo do { announce eSeen; } } }
spec Order observes eDone, eSeen {
    var done: bool;
    start state W {
        on eDone do { done = true; }
        on eSeen do { assert done, "eSeen before eDone"; }
    }
}
init-condition !Order.done;
Theorem T {
    invariant b_is_b: b() is B;
    invariant go_after_done: forall (e: eGo) :: sent e ==> Order.done;
}
Proof { prove T; }
machine Main { start state Init { entry { new B(); new A(); } } }
test tc [main=Main]: assert Order in { Main, A, B };
`
	fixed := strings.Replace(src, "send b(), eGo; announce eDone;", "announce eDone; send b(), eGo;", 1)
	for _, v := range []struct {
		src  string
		code int
	}{{src, 1}, {fixed, 0}} {
		if err := os.WriteFile("m.p", []byte(v.src), 0o600); err != nil {
			t.Fatal(err)
		}
		for _, tc := range []struct {
			args []string
			bug  string
		}{
			{[]string{"check", "--set", "check.schedules=1000", "m.p"}, "eSeen before eDone"},
			{append(vset(), "m.p"), "a spec observes eDone after a send to another machine"},
		} {
			var out, errb strings.Builder
			code := run(t.Context(), tc.args, &out, &errb)
			if code != v.code || strings.Contains(out.String(), tc.bug) != (v.code == 1) {
				t.Errorf("%v: exit %d, want %d: %s%s", tc.args, code, v.code, out.String(), errb.String())
			}
		}
	}
}

// TestVerifySpecHandles: a spec that sees an event its state has no handler for is no proof, as check finds the bug; one that ignores it,
// or can't see it there, is proved.
func TestVerifySpecHandles(t *testing.T) {
	const src = `event eSeen;
machine M { start state S { entry { send this, eSeen; send this, eSeen; } ignore eSeen; } }
spec Sees observes eSeen { start state Idle { on eSeen goto Done; } state Done { } }
pure m(): M;
axiom forall (x: M) :: x == m();
invariant fresh: !started m() ==> Sees is Idle;
Proof { prove fresh; prove default using fresh; }
test run [main=M]: assert Sees in { M };
`
	const fails = "Sees never receives eSeen in Done"
	const twice = "send this, eSeen; send this, eSeen;"
	proof, check := vset("strategy=proof"), set([]string{"check", "-x"})
	runVariants(t, src, []variant{
		{"fails", "", "", proof, 1, fails},
		{"traced", "", "", vset(), 1, "COUNTEREXAMPLE"},
		{"fails in check", "", "", check, 1, "spec Sees can't handle event eSeen in state Done"},
		{"ignored", "state Done { }", "state Done { ignore eSeen; }", proof, 0, "\nverified: "},
		{"ignored in check", "state Done { }", "state Done { ignore eSeen; }", check, 0, "proven"},
		{"once", twice, "send this, eSeen;", proof, 0, "\nverified: "},
		{"once in check", twice, "send this, eSeen;", check, 0, "proven"},
	})
}

// TestVerifyFormat: no trace refutes an assert on a text that format always gives, and one on another text is refuted.
func TestVerifyFormat(t *testing.T) {
	const src = `machine M { start state S { entry { var s: string; s = format("{0}-{1}", 1, "a"); assert s == "1-a"; } } }
test run [main=M]: { M };
Proof { prove default; }
`
	solver := vset("strategy=search", "explore=0")
	runVariants(t, src, []variant{
		{"holds in check", "", "", set([]string{"check", "-x"}), 0, "proven"},
		{"explicit search", "", "", vset("strategy=search"), 1, "not verified, but model-checked"},
		{"solver's search", "", "", solver, 1, `NOT REPLAYED, the trace may be wrong: format at `},
		{"another text", "==", "!=", solver, 1, "replayed: the interpreter runs these steps"},
	})
}

// TestVerifyStartArgument: a proof has a machine start with any argument, and the trace says which. Sent in an event, a rule can say what it is.
func TestVerifyStartArgument(t *testing.T) {
	const argument = `machine Client { start state S { entry (s: Server) { send s, eHello; } } }
machine Main { start state S { entry { new Client(new Server()); } } }
`
	const event = `machine Client { start state S { on eConfig do (c: (server: Server)) { send c.server, eHello; } } }
machine Main { start state S { entry { send new Client(), eConfig, (server = new Server(),); } } }
`
	const src = `event eHello; event eConfig: (server: Server);
machine Server { start state S { ignore eHello; } }
` + argument + `invariant hellos: forall (e: eHello) :: inflight e ==> exists (s: Server) :: e targets s;
invariant configs: forall (e: eConfig) :: inflight e ==> e.server != default(Server) && exists (c: Client) :: e targets c;
test run [main=Main]: { Main, Client, Server };
Proof { prove hellos, configs; prove default using hellos, configs; }
`
	runVariants(t, src, []variant{
		{"holds in check", "", "", set([]string{"check", "-x"}), 0, "proven"},
		{"argument", "", "", vset("strategy=search", "machines=1"), 1, "1. Client(1) enters S with null"},
		{"event", argument, event, vset("strategy=proof"), 0, "\nverified: "},
	})
}

// TestObservesTwice: a spec sees an event once, however often its observes names it.
func TestObservesTwice(t *testing.T) {
	const src = `event eSeen;
spec Once observes eSeen, eSeen { var n: int; start state S { on eSeen do { n = n + 1; assert n == 1; } } }
machine M { start state S { entry { announce eSeen; } } }
init-condition Once.n == 0;
test run [main=M]: assert Once in { M };
Proof { prove default; }
`
	check := set([]string{"check", "-x"})
	runVariants(t, src, []variant{
		{"once", "", "", check, 0, "proven"},
		{"once in verify's search", "", "", vset("strategy=search", "machines=1"), 1, "not verified, but model-checked"},
		{"announced twice", "announce eSeen;", "announce eSeen; announce eSeen;", check, 1, "assertion failed"},
	})
}

// TestVerifySizeofWorld: init conditions on sizeof that two nodes satisfy get no finite-world warning, though cvc5's
// finite model finding can't decide them.
func TestVerifySizeofWorld(t *testing.T) {
	t.Chdir(t.TempDir())
	src := `machine Node { start state S {} }
pure nodes(): set[machine];
pure K(): int;
init-condition forall (m: machine) :: m in nodes() == m is Node;
init-condition K() >= 1 && sizeof(nodes()) > K();
Lemma l { invariant k: K() >= 1; }
Proof P { prove l; }
`
	if err := os.WriteFile("m.p", []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	var out, errb strings.Builder
	if code := run(t.Context(), append(vset(), "m.p"), &out, &errb); code != 0 ||
		strings.Contains(out.String()+errb.String(), "no finite world") {
		t.Errorf("exit %d, want 0 and no finite-world warning: %s%s", code, out.String(), errb.String())
	}
}

// TestVerifyChooseMachine: a send to an element chosen from a set[Proc] without null goes to a Proc, as the element is
// a Proc or null itself; without the no-null lemma it doesn't.
func TestVerifyChooseMachine(t *testing.T) {
	t.Chdir(t.TempDir())
	src := `event eGo;
event eMsg: (p: Proc, q: Proc);
pure outs(p: Proc): set[Proc];
init-condition forall (p: Proc) :: !(default(Proc) in outs(p));
machine Proc {
    start state Start { entry { send this, eGo; goto Running; } }
    state Running {
        on eGo do {
            var q: Proc;
            if (sizeof(outs(this)) > 0) {
                q = choose(outs(this));
                send q, eMsg, (p = this, q = q);
            }
        }
        ignore eMsg;
    }
}
machine Other { start state S { } }
Lemma graph { invariant no_null: forall (p: Proc) :: !(default(Proc) in outs(p)); }
Theorem Routing { invariant msg_to: forall (e: eMsg, m: machine) :: sent e && e targets m ==> m is Proc; }
Proof { prove graph; prove Routing using graph; }
`
	for _, v := range []struct {
		src, want string
		code      int
	}{
		{src, "verified:", 0},
		{strings.Replace(src, "prove Routing using graph;", "prove Routing;", 1), "invariant Routing_msg_to", 1},
	} {
		if err := os.WriteFile("m.p", []byte(v.src), 0o600); err != nil {
			t.Fatal(err)
		}
		var out, errb strings.Builder
		args := append(vset("strategy=proof", "timeout=5s"), "m.p")
		if code := run(t.Context(), args, &out, &errb); code != v.code || !strings.Contains(out.String(), v.want) {
			t.Errorf("exit %d, want %d and %q: %s%s", code, v.code, v.want, out.String(), errb.String())
		}
	}
}

// TestVerifyForeachSend: a foreach without invariants over a set[Node] without null keeps the step's invariants, so
// its sends go to Nodes; a send to another kind in it is refuted.
func TestVerifyForeachSend(t *testing.T) {
	t.Chdir(t.TempDir())
	src := `event eMsg;
pure nbrs(i: Node): set[Node];
init-condition forall (i: Node) :: !(default(Node) in nbrs(i));
machine Node {
    start state Start {
        entry {
            var k: Node;
            var o: Other;
            o = new Other();
            foreach (k in nbrs(this)) { send k, eMsg; }
            goto Done;
        }
    }
    state Done { ignore eMsg; }
}
machine Other { start state S { ignore eMsg; } }
Lemma graph { invariant no_null: forall (i: Node) :: !(default(Node) in nbrs(i)); }
Lemma routing { invariant msg_to: forall (e: eMsg, m: machine) :: sent e && e targets m ==> m is Node; }
Proof { prove graph; prove routing using graph; }
`
	for _, v := range []struct {
		src, want string
		code      int
	}{
		{src, "verified:", 0},
		{strings.Replace(src, "send k, eMsg;", "send o, eMsg;", 1), "sends eMsg to Other", 1},
	} {
		if err := os.WriteFile("m.p", []byte(v.src), 0o600); err != nil {
			t.Fatal(err)
		}
		var out, errb strings.Builder
		args := append(vset("timeout=5s", "search-timeout=5s", "depth=3"), "m.p")
		if code := run(t.Context(), args, &out, &errb); code != v.code || !strings.Contains(out.String(), v.want) {
			t.Errorf("exit %d, want %d and %q: %s%s", code, v.code, v.want, out.String(), errb.String())
		}
	}
}

// TestVerifyHalt: what a machine sends in the step that halts it counts, and it takes nothing after.
func TestVerifyHalt(t *testing.T) {
	t.Chdir(t.TempDir())
	src := `event eGo; event eOut;
machine M {
    start state A {
        entry { send this, eGo; }
        on eGo do { send this, eOut; raise halt; }
        on eOut do { assert false, "halted"; }
    }
}
spec S observes eOut { var n: int; start state W { on eOut do { n = n + 1; } } }
init-condition S.n == 0;
invariant small: S.n < 1;
Proof { prove small; }
`
	if err := os.WriteFile("m.p", []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	var out, errb strings.Builder
	args := append(vset("strategy=search", "machines=1"), "m.p")
	code := run(t.Context(), args, &out, &errb)
	if code != 1 || !strings.Contains(out.String(), "invariant small breaks after 2 steps") || strings.Contains(out.String(), "assertion") {
		t.Errorf("exit %d, want 1 and small broken after 2 steps alone: %s%s", code, out.String(), errb.String())
	}
}

// TestVerifyStartEntryLoop: a Start entry broadcasting in a loop before its goto proves what holds once it leaves
// Start; without the goto, a trace breaks it.
func TestVerifyStartEntryLoop(t *testing.T) {
	t.Chdir(t.TempDir())
	src := `event eM: (from: Node);
pure root(): Node;
pure nbrs(n: Node): set[Node];
init-condition root() is Node && forall (n: Node) :: !(default(Node) in nbrs(n));
machine Node {
    var reached: bool;
    start state Start {
        entry {
            var k: Node;
            reached = this == root();
            if (this == root()) {
                foreach (k in nbrs(this)) { send k, eM, (from = this,); }
            }
            goto Running;
        }
        ignore eM;
    }
    state Running { on eM do { reached = true; } }
}
Lemma graph { invariant root_node: root() is Node && forall (n: Node) :: !(default(Node) in nbrs(n)); }
Lemma sending { invariant sent_reached: forall (e: eM) :: sent e ==> !(e.from is Start) && e.from.reached; }
Proof { prove graph, sending; }
`
	for _, v := range []struct {
		src, want string
		code      int
	}{
		{src, "verified:", 0},
		{strings.Replace(src, "goto Running;", "send this, eM, (from = this,);", 1),
			"invariant sending_sent_reached breaks", 1},
	} {
		if err := os.WriteFile("m.p", []byte(v.src), 0o600); err != nil {
			t.Fatal(err)
		}
		var out, errb strings.Builder
		args := append(vset("timeout=5s", "search-timeout=5s", "depth=3"), "m.p")
		if code := run(t.Context(), args, &out, &errb); code != v.code || !strings.Contains(out.String(), v.want) {
			t.Errorf("exit %d, want %d and %q: %s%s", code, v.code, v.want, out.String(), errb.String())
		}
	}
}

// TestVerifySpecHandlerFrame: a spec's handler with a goto, announced from a function looping on a local and from a
// handler whose payload m has another type than the spec's, gives the solver well-formed queries and verifies.
func TestVerifySpecHandlerFrame(t *testing.T) {
	t.Chdir(t.TempDir())
	src := `event eSize: (n: int);
event eSet: (n: int, c: int);
event eGo: (k: int);
fun Ring(n: int) {
    var i: int;
    announce eSize, (n = n,);
    while (i < n) { i = i + 1; }
}
spec S observes eSize, eSet {
    var size: int;
    start state Init { on eSize do (m: (n: int)) { size = m.n; goto Two; } ignore eSet; }
    state Two { on eSet do (m: (n: int, c: int)) { size = m.c; goto Two; } ignore eSize; }
}
machine M {
    var k: int;
    start state A {
        entry { Ring(2); send this, eGo, (k = 1,); }
        on eGo do (m: (k: int)) { announce eSet, (n = 0, c = 1); k = m.k; }
    }
}
init-condition forall (x: M) :: x.k == 0;
Theorem T { invariant k: forall (x: M) :: x.k >= 0; invariant go: forall (e: eGo) :: sent e ==> e.k >= 0; }
Proof { prove T; }
`
	if err := os.WriteFile("m.p", []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	var out, errb strings.Builder
	if code := run(t.Context(), append(vset("strategy=proof"), "m.p"), &out, &errb); code != 0 ||
		!strings.Contains(out.String(), "verified:") {
		t.Errorf("exit %d, want 0 and verified: %s%s", code, out.String(), errb.String())
	}
}

// TestVerifyEndlessChoices: the explicit search of a loop that only $ ends, endlessly many runs of one step, stops once the proof is
// done, and at verify.explore-timeout.
func TestVerifyEndlessChoices(t *testing.T) {
	runVariants(t, "machine M { start state S { entry { while ($) { } } } }\nProof { prove default; }\n", []variant{
		{"proved", "", "", vset("explore-timeout=0"), 0, "\nverified: "},
		{"searched", "", "", vset("strategy=search", "machines=1", "explore-timeout=300ms"), 1, "more than 300ms exploring (verify.explore-timeout)"},
	})
}

// TestVerifySeveralFail: the trace to a step's second failing assertion is one that passes the first.
func TestVerifySeveralFail(t *testing.T) {
	runVariants(t, "machine M { var n: int; start state S { entry { assert n > 0; assert n > 1; } } }\nProof { prove default; }\n", []variant{
		{"solved", "", "", vset("strategy=search", "machines=1", "explore=0"), 1, "n = 1\n     1. M(1) enters S\nnot verified"},
	})
}

// TestVerifyBeforeEndlessLoop: an assert that fails before an endless loop has a trace, which the interpreter confirms; one past a
// loop of any size, whose invariants don't say that i is even, may not be reachable.
func TestVerifyBeforeEndlessLoop(t *testing.T) {
	flags := vset("strategy=search", "machines=1", "explore=0")
	runVariants(t, "machine M { var n: int; start state S { entry { var i: int; assert n > 0; while (true) { } } } }\nProof { prove default; }\n", []variant{
		{"endless", "", "", flags, 1, "replayed: the interpreter runs these steps to the same states, and the last one fails"},
		{"past any size", "assert n > 0; while (true) { }", "while (i < n) { i = i + 2; } assert i != 101;", flags, 1,
			"a step ran a loop as its invariants say: the trace may not be reachable"},
	})
	runVariants(t, "event e: int;\nspec A observes e { start state S { on e do (n: int) { var i: int; while (i < n) { i = i + 2; } assert i != 101; } } }\n"+
		"machine M { var n: int; start state S { entry { send this, e, n; } ignore e; } }\nProof { prove default; }\n", []variant{
		{"in a spec", "", "", flags, 1, "a step ran a loop as its invariants say: the trace may not be reachable"},
	})
}

// TestVerifyAbstractNull: a trace shows null of an abstract type as null, and the interpreter confirms it.
func TestVerifyAbstractNull(t *testing.T) {
	runVariants(t, "type T;\nmachine M { var a: T; start state S { entry { assert a != null; } } }\nProof { prove default; }\n", []variant{
		{"null", "", "", vset("strategy=search", "machines=1", "explore=0"), 1,
			"the last one fails\n     initial\n          M(1) S, a = null\n"},
	})
}

// TestVerifyAbstractExplored: the explicit search has all states of a program with an abstract type.
func TestVerifyAbstractExplored(t *testing.T) {
	runVariants(t, "type T;\nmachine M { var a: T; var b: T; start state S { entry { assert a == a; } } }\nProof { prove default; }\n", []variant{
		{"holds", "", "", vset("strategy=search", "machines=1"), 1, "\nnot verified, but model-checked: "},
		{"fails", "a == a", "a == b", vset("strategy=search", "machines=1"), 1, "explored: the interpreter takes these steps, and the last one fails"},
	})
}

// TestVerifyEventNull: a trace shows null of type event as null.
func TestVerifyEventNull(t *testing.T) {
	runVariants(t, "machine M { var e: event; start state S { entry { assert e != null; } } }\nProof { prove default; }\n", []variant{
		{"null", "", "", vset("strategy=search", "machines=1", "explore=0"), 1,
			"the last one fails\n     initial\n          M(1) S, e = null\n"},
	})
}

// TestVerifyNoResult: a function without a result gives null.
func TestVerifyNoResult(t *testing.T) {
	runVariants(t, "machine M { start state S { entry { assert f() == null; } } fun f() { } }\nProof { prove default; }\n", []variant{
		{"null", "", "", vset("machines=1"), 0, "verified: "},
		{"not null", "== null", "!= null", vset("machines=1"), 1, "the last one fails"},
	})
}

// TestVerifyInvariantPastAssert: the trace to a broken invariant is one that passes the asserts of its last step.
func TestVerifyInvariantPastAssert(t *testing.T) {
	runVariants(t, "machine M { var n: int; var i: int; start state S { entry { assert n > 0; i = 1; } } }\n"+
		"init-condition forall (m: M) :: m.i == 0;\ninvariant kept: forall (m: M) :: m.i == 0;\nProof { prove kept; }\n", []variant{
		{"solved", "", "", vset("strategy=search", "machines=1", "explore=0"), 1,
			"invariant kept breaks after 1 step (1 machine)\n     where m = M(1)\n     replayed: the interpreter runs these steps to the same states, and the invariant fails"},
	})
}

// TestVerifyOneTrace: two invariants that one step breaks share its trace.
func TestVerifyOneTrace(t *testing.T) {
	runVariants(t, "machine M { var i: int; start state S { entry { i = 1; } } }\ninit-condition forall (m: M) :: m.i == 0;\n"+
		"invariant zero: forall (m: M) :: m.i == 0;\ninvariant even: forall (m: M) :: m.i != 1;\nProof { prove zero, even; }\n", []variant{
		{"solved", "", "", vset("strategy=search", "machines=1", "explore=0"), 1, "the same steps as for "},
	})
}

// TestVerifyExploreTimeout: a queue growing without end stops the explicit search at verify.explore-timeout, which
// --set overrides, and the report says so.
func TestVerifyExploreTimeout(t *testing.T) {
	t.Chdir(t.TempDir())
	src := `event e;
machine M {
    var x: int;
    start state A {
        entry { send this, e; }
        on e do { x = x + 1; send this, e; send this, e; }
    }
}
init-condition forall (m: M) :: m.x == 0;
Theorem T { invariant i: forall (m: M) :: m.x >= 0; }
Proof { prove T; }
`
	if err := os.WriteFile("m.p", []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(".pogo.yml", []byte("version: \"1\"\nverify: {explore-timeout: 300ms}\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	base := append(vfile("strategy=search", "machines=1", "depth=0"), "m.p")
	for kv, limit := range map[string]string{"": "300ms", "verify.explore-timeout=200ms": "200ms"} {
		args := base
		if kv != "" {
			args = set(slices.Clone(base), kv)
		}
		var out, errb strings.Builder
		began := time.Now()
		code := run(t.Context(), args, &out, &errb)
		want := "more than " + limit + " exploring (verify.explore-timeout)"
		if code != 1 || !strings.Contains(out.String(), want) || time.Since(began) > 30*time.Second {
			t.Errorf("%v: exit %d in %s, want 1 and %q: %s%s", args, code, time.Since(began), want, out.String(), errb.String())
		}
	}
}

// TestVerifyStrategy: verify.strategy picks the strategy, --set overrides it, and a search-only run reports proofs as
// not checked but still model-checks.
func TestVerifyStrategy(t *testing.T) {
	t.Chdir(t.TempDir())
	src := `machine M {
    var first: int;
    var x: int;
    start state A { entry { x = x + 1; } }
}
init-condition forall (m: M) :: 0 <= m.first && m.first < 3 && m.x == m.first;
Theorem T { invariant x_first: forall (m: M) :: m.x == m.first || m.x == m.first + 1; }
Proof { prove T; }
`
	if err := os.WriteFile("m.p", []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(".pogo.yml", []byte("version: \"1\"\nverify: {strategy: search}\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		args       []string
		want, nope string
	}{
		{vfile("machines=1"), "--   Proof 1: prove T_x_first (", "FAIL"},
		{vfile("machines=1", "strategy=proof"), "FAIL Proof 1", "model-checked"},
	} {
		var out, errb strings.Builder
		if code := run(t.Context(), tc.args, &out, &errb); code != 1 || !strings.Contains(out.String(), tc.want) ||
			strings.Contains(out.String(), tc.nope) {
			t.Errorf("%v: exit %d, want %q without %q: %s%s", tc.args, code, tc.want, tc.nope, out.String(), errb.String())
		}
	}
	var out, errb strings.Builder
	if code := run(t.Context(), vset("strategy=guess"), &out, &errb); code != 2 {
		t.Errorf("verify.strategy=guess: exit %d: %s", code, errb.String())
	}
}

// TestVerifyNullHints: a comparison with null under a machine quantifier warns on stderr with its hint, and json
// carries it as lint[].hint; the counterexample to induction it causes carries the invariant to add as Hint. The
// program is TestVerifySearchNullHint's.
func TestVerifyNullHints(t *testing.T) {
	src := filepath.Join(t.TempDir(), "null.p")
	if err := os.WriteFile(src, []byte(`
event eBoarded: (c: Car);
event eStep: Person;
machine Person { start state S { ignore eBoarded; } }
machine Car {
    var load: set[Person];
    start state Open { on eStep do (q: Person) { if (q in load) { send q, eBoarded, (c = this,); } } }
}
init-condition forall (c: Car) :: sizeof(c.load) == 0;
Lemma cars {
    invariant boarded_to: forall (e: eBoarded, m: machine) :: sent e && e targets m ==> m is Person;
    invariant loading: forall (c: Car, q: Person) :: q in c.load ==> q != default(Person);
}
Proof P { prove cars; }
`), 0o600); err != nil {
		t.Fatal(err)
	}
	const lintHint = "write !(default(Person) in c.load)"
	const ctiHint = "add invariant forall (c: Car) :: !(default(Person) in c.load);"
	args := append(vset("workers=2", "machines=1", "depth=2", "timeout=1s"), src)
	var out, errb strings.Builder
	if code := run(t.Context(), args, &out, &errb); code != 1 ||
		!strings.Contains(errb.String(), "null.p:12:72: warning: always true: quantifiers skip null; "+lintHint) ||
		!strings.Contains(out.String(), "     hint: Car(1).load holds null; if it never does, "+ctiHint) {
		t.Fatalf("exit %d: %s%s", code, out.String(), errb.String())
	}
	out.Reset()
	errb.Reset()
	if code := run(t.Context(), append([]string{args[0], "-f", "json"}, args[1:]...), &out, &errb); code != 1 {
		t.Fatalf("exit %d: %s", code, out.String())
	}
	type cex struct{ Induction, Hint string }
	var res struct {
		Lint    []struct{ At, Warning, Hint string } `json:"lint"`
		Counter []cex                                `json:"counterexamples"`
	}
	// eStep is never sent, so lint also warns of its handler
	if err := json.Unmarshal([]byte(out.String()), &res); err != nil || !slices.ContainsFunc(res.Lint, func(l struct{ At, Warning, Hint string }) bool {
		return l.Hint == lintHint && strings.HasSuffix(l.At, "null.p:12:72")
	}) || !slices.ContainsFunc(res.Counter, func(c cex) bool {
		return c.Induction != "" && strings.HasSuffix(c.Hint, ctiHint)
	}) {
		t.Errorf("json %+v (%v): %s", res, err, out.String())
	}
}

// TestErrorShowsCode: under a syntax error, a type error and a warning is the line of code,
// with a mark at the column.
func TestErrorShowsCode(t *testing.T) {
	src := filepath.Join(t.TempDir(), "a.p")
	for _, c := range []struct{ name, cmd, src, want string }{
		{"syntax", "check", "event eGo;\nmachine M {\n  start state S {\n    entry { send this eGo; }\n  }\n}\n",
			":4:23: expected \",\", found \"eGo\"\n    4 |     entry { send this eGo; }\n      |                       ^\n"},
		{"tabs", "check", "machine M {\n\tstart state S {\n\t\tentry { x = 1; }\n\t}\n}\n", "\n    3 | \t\tentry { x = 1; }\n      | \t\t        ^\n"},
		{"letters of two bytes", "check", "machine M { var s: string; start state S { entry { s = \"éé\" + 1; } } }",
			"\n    1 | machine M { var s: string; start state S { entry { s = \"éé\" + 1; } } }\n      |                                                             ^\n"},
		{"CRLF", "check", "machine M {\r\n  var x int;\r\n}\r\n", "\n    2 |   var x int;\n      |         ^\n"},
		{"end of the file", "check", "machine M {", "found end of file\n    1 | machine M {\n      |            ^\n"},
		{"end on an empty line", "check", "machine M {\n", "found end of file\n"},
		{"what verify can't handle", "verify", "event eA;\nspec W observes eA { var x: int; start state S { ignore eA; } }\ninvariant ok: forall (w: W) :: w.x == 0;\n",
			"\n    3 | invariant ok: forall (w: W) :: w.x == 0;\n      |                                 ^\n"},
		{"warning", "lint", "event eGo;\nmachine M { start state S { on eGo do { } } }\n",
			"or remove the handler\n    2 | machine M { start state S { on eGo do { } } }\n      |                             ^\n"},
	} {
		write(t, src, c.src)
		var out, errb strings.Builder
		if code := run(t.Context(), []string{c.cmd, src}, &out, &errb); code == 0 || !strings.HasSuffix(errb.String(), c.want) {
			t.Errorf("%s: exit %d, got\n%swant it to end\n%s", c.name, code, errb.String(), c.want)
		}
	}
}

// TestKeywordClashesAtOnce: one run lists every keyword used as a name, across files and past the syntax errors a
// misread keyword causes, each with a rename.
func TestKeywordClashesAtOnce(t *testing.T) {
	dir := t.TempDir()
	for f, src := range map[string]string{
		"a.p": "type tReq = (data: int, to: machine);\nmachine Server { var keys: set[int]; start state Init { entry { keys += (1); } } }\n",
		"b.p": "machine Client { var sent: int; start state Init { } }\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, f), []byte(src), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	var out, errb strings.Builder
	if code := run(t.Context(), []string{"check", dir}, &out, &errb); code != exitProgram {
		t.Errorf("exit %d, want %d", code, exitProgram)
	}
	for _, want := range []string{"a.p:1:14: data is a P keyword, so it can't be a name; rename it, e.g. to payload",
		"a.p:1:25: to is a P keyword", "a.p:2:22: keys is a P keyword, so it can't be a name; rename it, e.g. to owned",
		"b.p:1:22: sent is a P keyword, so it can't be a name; rename it, e.g. to outbox"} {
		if !strings.Contains(errb.String(), want) {
			t.Errorf("want %q in:\n%s", want, errb.String())
		}
	}
	if strings.Count(errb.String(), "can't be a name") != 4 || strings.Count(errb.String(), "\n") != 3*4 { // each with its code and a mark
		t.Errorf("want only the 4 clashes:\n%s", errb.String())
	}
}

// TestCheckPureTablesWording: a disjunctive init condition's tables are reported as all run.
func TestCheckPureTablesWording(t *testing.T) {
	src := filepath.Join(t.TempDir(), "pw.p")
	if err := os.WriteFile(src, []byte(`pure x(): int;
init-condition x() == 1 || x() == 3;
event eGo;
machine W { start state S { on eGo do { assert x() == 1 || x() == 3; } } }
machine Main { start state S { entry { send new W(), eGo; } } }
`), 0o600); err != nil {
		t.Fatal(err)
	}
	var out, errb strings.Builder
	if code := run(t.Context(), set([]string{"check", src}, "check.schedules=50", "check.pure-ints=0..3"), &out, &errb); code != 0 ||
		!strings.Contains(out.String(), "all 2 tables of their values the init conditions allow, over 1 set of machines main created") {
		t.Errorf("exit %d: %s%s", code, out.String(), errb.String())
	}
}

// TestCheckPureSetCapped: a set-valued pure whose condition leaves null free stops at the default check.worlds, naming the
// setting and the init condition keeping null out, instead of listing 2^16 tables (testdata/pogo/repros/check-pure-set-hang.p).
func TestCheckPureSetCapped(t *testing.T) {
	var out, errb strings.Builder
	run(t.Context(), set([]string{"check", "../../testdata/pogo/repros/check-pure-set-hang.p"}, "check.schedules=10"), &out, &errb)
	if !strings.Contains(out.String(), "100 tables of their values (check.worlds cut some sets' listing short, 0 lists all; tables differ in null: if a set never holds it, add init-condition forall (a: set[Node], b: set[Node]) :: !(default(Node) in cup(a, b)))") {
		t.Errorf("%s%s", out.String(), errb.String())
	}
}

// TestCheckPureTablesLeftOut: check -x doesn't call a test proven when check.worlds left out some of the tables.
func TestCheckPureTablesLeftOut(t *testing.T) {
	src := filepath.Join(t.TempDir(), "tables.p")
	write(t, src, `event go; pure a(): int;
machine Main { start state S { entry { send this, go; } on go do { assert a() != 10; } } }
`)
	for worlds, want := range map[string]string{
		"9":  "tested, not proven: check.worlds left out some values of the pure functions without a body",
		"10": "proven: every schedule explored to its end",
	} {
		if out := pogo(t, 0, set([]string{"check", "-x", src}, "check.pure-ints=0..9", "check.worlds="+worlds)...); !strings.Contains(out, "; "+want) {
			t.Errorf("check.worlds=%s: %s", worlds, out)
		}
	}
}

// TestCheckPureTablesToldApart: check -x tries a function that gives the other of two machines where main remembers one.
func TestCheckPureTablesToldApart(t *testing.T) {
	src := filepath.Join(t.TempDir(), "apart.p")
	write(t, src, `event eGo; pure one(): W; init-condition one() is W;
machine W { start state S { } }
machine Main { var last: machine;
  start state S { entry { var a: W; a = new W(); new W(); if ($) { last = a; } send this, eGo; }
    on eGo do { assert last == null || one() == last, "the other one"; } } }
`)
	if out := pogo(t, 1, "check", "-x", src); !strings.Contains(out, "assertion failed: the other one") {
		t.Error(out)
	}
}

// TestCheckDeadVariables: a count no code reads doesn't keep check -x from ending, and one that is read still does.
func TestCheckDeadVariables(t *testing.T) {
	for reads, want := range map[string]string{"": "proven: every schedule", "assert n < 5;": "assertion failed"} {
		src := filepath.Join(t.TempDir(), "count.p")
		write(t, src, `event eTick;
machine Main { var n: int; start state S { entry { send this, eTick; } on eTick do { `+reads+` n = n + 1; send this, eTick; } } }
`)
		code := 0
		if reads != "" {
			code = 1
		}
		if out := pogo(t, code, "check", "-x", src); !strings.Contains(out, want) {
			t.Errorf("%q: %s", reads, out)
		}
	}
}

// TestCheckHaltInExit: a machine that takes halt in its exit's receive just ends.
func TestCheckHaltInExit(t *testing.T) {
	src := filepath.Join(t.TempDir(), "halts.p")
	write(t, src, `event eIn; event eGo;
machine Main { start state S { entry { var k: machine; k = new Kid(); send k, eGo; send k, halt; } } }
machine Kid { start state S { on eGo goto T; exit { receive { case eIn: { } } } } state T { } }
`)
	for _, args := range [][]string{{"check", src}, {"check", "-x", src}} {
		if out := pogo(t, 0, args...); !strings.Contains(out, "no bug") {
			t.Errorf("%v: %s", args[:len(args)-1], out)
		}
	}
}

// TestVerifyReboundTests: verify warns of each test where new makes another machine than it names, also through a module.
func TestVerifyReboundTests(t *testing.T) {
	src := filepath.Join(t.TempDir(), "rebound.p")
	write(t, src, `interface IServer();
machine Server { start state S { } }
machine Broken { start state S { } }
machine Client { start state S { entry { var s: Server; s = new Server(); assert s is Server; } } }
Proof { prove default; }
module Bad = { Broken -> Server };
test tcPlain [main=Client]: { Client, Server };
test tcSame [main=Client]: { Client, Server -> Server };
test tcIface [main=Client]: { Client, Server, Broken -> IServer };
test tcBroken [main=Client]: { Client, Broken -> Server };
test tcModule [main=Client]: (union { Client }, Bad);
`)
	out := pogo(t, 0, append(vset("strategy=proof"), src)...)
	for _, test := range []string{"tcBroken", "tcModule"} {
		if want := "this says nothing of test " + test + ", where Broken -> Server: there new Server() makes a Broken, here a Server"; !strings.Contains(out, want) {
			t.Errorf("no %q in: %s", want, out)
		}
	}
	if n := strings.Count(out, "this says nothing of test "); n != 2 {
		t.Errorf("%d warnings: %s", n, out)
	}
	pogo(t, 0, "check", "-x", "-t", "tcPlain|tcSame|tcIface", src)
	pogo(t, 1, "check", "-x", "-t", "tcBroken", src)
}

// TestVerifyForeignHandler: a foreign function may be a handler, whose contract holds there.
func TestVerifyForeignHandler(t *testing.T) {
	src := filepath.Join(t.TempDir(), "foreign.p")
	for requires, code := range map[string]int{"g.n > 0": 0, "g.n > 1": 1} {
		write(t, src, `event eGo: (n: int);
machine M { var k: int; fun Log(g: (n: int)) requires `+requires+`;
  start state S { entry { send this, eGo, (n = 1,); } on eGo do Log; } }
init-condition forall (m: M) :: m.k == 0;
invariant kept: forall (m: M) :: m.k == 0;
invariant one: forall (e: eGo) :: inflight e ==> e.n == 1;
Proof { prove kept; prove one; }
`)
		pogo(t, code, append(vset("workers=2", "strategy=proof", "timeout=8s"), src)...)
	}
}

// TestVerifyLocalQuantifier: a trace may run a quantifier over the elements of a local.
func TestVerifyLocalQuantifier(t *testing.T) {
	src := filepath.Join(t.TempDir(), "local.p")
	write(t, src, `event e: int;
machine M { var n: int; start state S { entry { send this, e, 1; }
  on e do (x: int) { var ls: set[int]; ls += (x); assume forall (y: int) :: y in ls ==> y < 3; n = x; } } }
init-condition forall (m: M) :: m.n == 0;
invariant none: forall (m: M) :: m.n == 0;
Proof { prove none; }
`)
	if out := pogo(t, 1, append(vset("workers=2", "timeout=8s"), src)...); !strings.Contains(out, ") in S takes e 1") { // either machine
		t.Errorf("no trace: %s", out)
	}
}

// TestVerifyGotoOnItsWay: a rule about every event that a goto on its way breaks isn't model-checked, and its trace names the goto.
func TestVerifyGotoOnItsWay(t *testing.T) {
	src := filepath.Join(t.TempDir(), "goto.p")
	write(t, src, `event eA;
machine M { start state S { entry { send this, eA; } on eA do {} } }
invariant only: forall (e: event) :: inflight e ==> e is eA;
Proof { prove only; }
`)
	out := pogo(t, 1, append(vset("workers=2", "timeout=8s"), src)...)
	if !strings.Contains(out, "where e = goto S to M(1)") || !strings.Contains(out, "and the invariant fails in the last") ||
		strings.Contains(out, "model-checked") {
		t.Errorf("not the goto's trace: %s", out)
	}
}

// TestVerifySpecRaisesOwnEvent: a spec may raise the event it handles.
func TestVerifySpecRaisesOwnEvent(t *testing.T) {
	src := filepath.Join(t.TempDir(), "raises.p")
	write(t, src, `event eM: int;
spec Down observes eM { var c: int; start state S { on eM do (x: int) { if (x > 0) { raise eM, x - 1; } } } }
machine M { var b: bool; start state S { entry { announce eM, 1; } } }
init-condition forall (m: M) :: !m.b;
invariant kept: forall (m: M) :: !m.b;
Proof { prove kept; }
`)
	pogo(t, 0, append(vset("workers=2", "strategy=proof", "timeout=8s"), src)...)
}

// TestVerifySearchParams: the search of the reachable states takes every value a param may have.
func TestVerifySearchParams(t *testing.T) {
	src := filepath.Join(t.TempDir(), "param.p")
	for bad, may := range map[string]bool{"n == 0": true, "n == 4": true, "n == 5": false} {
		write(t, src, `param n: int; event e;
machine M { var v: int; start state S { entry { send this, e; } on e do { if (`+bad+`) { v = 100; } } } }
init-condition 0 <= n && n < 5;
init-condition forall (m: M) :: m.v == 0;
invariant small: forall (m: M) :: m.v < 100;
Proof { prove small; }
`)
		out := pogo(t, 1, append(vset("workers=2", "strategy=search", "machines=2"), src)...)
		if found := strings.Contains(out, "COUNTEREXAMPLE"); found != may {
			t.Errorf("%s: trace found %v\n%s", bad, found, out)
		}
	}
}

// TestReceiveCaseScope: check and verify keep a receive case's variable apart from one of the same name around it.
func TestReceiveCaseScope(t *testing.T) {
	const program = `event eA: (v: int);
invariant ok: forall (m: M) :: m.got == 0 || m.got == 7;
init-condition forall (m: M) :: m.got == 0;
invariant seven: forall (e: eA) :: inflight e ==> e.v == 7;
machine M { var got: int;
  start state S { entry { var x: int; send this, eA, (v = 7,); receive { case eA: (n: (v: int)) { CASE } } got = x; assert x == 7; } } }
Proof { prove ok; prove seven; }
test t [main=M]: { M };
`
	for body, code := range map[string]int{"x = n.v;": 0, "var x: int; x = n.v;": 1} {
		src := filepath.Join(t.TempDir(), "scope.p")
		write(t, src, strings.Replace(program, "CASE", body, 1))
		for _, args := range [][]string{{"check"}, {"check", "-x"}, vset("workers=2", "strategy=proof", "timeout=8s")} {
			if out := pogo(t, code, append(args, src)...); code == 1 && strings.Contains(out, "proven") {
				t.Errorf("%s: %v: %s", body, args, out)
			}
		}
	}
}

// TestVerifyWaitingArgument: a call without a result may wait, and so may its argument.
func TestVerifyWaitingArgument(t *testing.T) {
	src := filepath.Join(t.TempDir(), "wait.p")
	write(t, src, `event eX;
machine M { start state S { entry { v(w(1)); } ignore eX; }
  fun w(d: int): int { send this, eX; receive { case eX: { } } return d; }
  fun v(d: int) { send this, eX; receive { case eX: { } } } }
Proof { prove default; }
`)
	if out := pogo(t, 0, append(vset("strategy=proof"), src)...); !strings.Contains(out, "\nverified: ") {
		t.Error(out)
	}
}

// TestVerifyReceiveTrace: verify runs a trace that goes on from a receive, and says so.
func TestVerifyReceiveTrace(t *testing.T) {
	src := filepath.Join(t.TempDir(), "wait.p")
	write(t, src, `event eGo;
machine M { var n: int;
  start state S { entry { var k: int; k = 3; send this, eGo; receive { case eGo: { n = k; } } } } }
init-condition forall (m: M) :: m.n == 0;
invariant small: forall (m: M) :: m.n < 3;
Proof { prove small; }
`)
	for by, says := range map[string][]string{
		"explore=1000": {"M(1) in S receives eGo", "explored: the interpreter takes these steps, and the invariant fails"},
		"explore=0":    {"M(1) in S receives eGo", "replayed: the interpreter runs these steps to the same states, and the invariant fails"},
	} {
		out := pogo(t, 1, append(vset("strategy=search", "machines=1", by), src)...)
		for _, s := range append(says, "invariant small breaks after 2 steps") {
			if !strings.Contains(out, s) {
				t.Errorf("%s: no %q in %s", by, s, out)
			}
		}
	}
}

// TestCheckPureGivesArgument: what a pure function gives back is a copy, so check -x proves nothing by a change to it.
func TestCheckPureGivesArgument(t *testing.T) {
	for n, want := range map[string]string{"1": "proven: every schedule", "2": "assertion failed"} {
		src := filepath.Join(t.TempDir(), "same.p")
		write(t, src, `pure same(s: set[int]): set[int] = s;
machine Main { start state S { entry { var s: set[int]; var t: set[int]; s += (1); t = same(s); t += (2); assert sizeof(s) == `+n+`; } } }
`)
		code := 0
		if n == "2" {
			code = 1
		}
		if out := pogo(t, code, "check", "-x", src); !strings.Contains(out, want) {
			t.Errorf("sizeof(s) == %s: %s", n, out)
		}
	}
}

// TestCheckMainHaltsInStart: when main halts in its start entry, the machines it created still run, with a pure function
// without a body too.
func TestCheckSkipsInvariants(t *testing.T) {
	src := filepath.Join(t.TempDir(), "rule.p")
	const program = `machine Main { var n: int; start state S { entry { n = 2; } } }
`
	write(t, src, program+"invariant never: forall (m: Main) :: m.n != 2;\n")
	const note, field = "note: the program's invariants aren't checked here", `"skippedInvariants":1`
	for _, args := range [][]string{{"check", src}, {"check", "-x", src}} {
		if out := pogo(t, 0, args...); !strings.Contains(out, note) {
			t.Errorf("%v: %s", args[:len(args)-1], out)
		}
	}
	if out := pogo(t, 0, "check", "-f", "json", src); strings.Contains(out, note) || !strings.Contains(out, field) {
		t.Errorf("json: %s", out)
	}
	write(t, src, program)
	if out := pogo(t, 0, "check", src); strings.Contains(out, note) {
		t.Errorf("without an invariant: %s", out)
	}
}

func TestCheckMainHaltsInStart(t *testing.T) {
	src := filepath.Join(t.TempDir(), "halts.p")
	write(t, src, `pure lead(m: machine): bool;
machine A { start state S { entry { assert lead(this); } } }
machine Main { start state S { entry { new A(); raise halt; } } }
`)
	for _, args := range [][]string{{"check", src}, {"check", "-x", src}} {
		if out := pogo(t, 1, args...); !strings.Contains(out, "assertion failed") {
			t.Errorf("%v: %s", args[:len(args)-1], out)
		}
	}
}

// TestVerifyCallsOnce: a call in what a statement changes runs once, and before the collection is read, as check runs it.
func TestVerifyCallsOnce(t *testing.T) {
	const program = `event eGo;
invariant ok: forall (m: Main) :: true;
machine Main { var q: seq[int]; var m: map[int, int]; var mm: map[int, map[int, int]]; var n: int;
  fun inc(): int { n = n + 1; return n; }
  fun reset(): int { q = default(seq[int]); m = default(map[int, int]); return 7; }
  start state S { on eGo do { n = 0; q = default(seq[int]); m = default(map[int, int]); mm = default(map[int, map[int, int]]);
    CODE } } }
Proof { prove ok; }
machine Env { start state S { entry { send new Main(), eGo; } } }
test t [main=Env]: { Main, Env };
`
	for code, holds := range map[string]bool{
		`mm[1] = m; mm[inc()][7] = 3; assert n == 1; assert mm[1][7] == 3;`: true,
		`mm[1] = m; mm[2] = m; mm[inc()][7] = 3; assert n == 2;`:            false,
		`mm[1] = m; mm[inc()] += (8, 4); assert n == 1 && mm[1][8] == 4;`:   true,
		`m[7] = 1; m[5] = 5; m[reset()] = 2; assert !(5 in m);`:             true,
		`q += (0, 1); q += (0, reset()); assert sizeof(q) == 1;`:            true,
		`m[1] = 1; m += (1, reset()); assert m[1] == 7;`:                    true,
	} {
		src := filepath.Join(t.TempDir(), "once.p")
		write(t, src, strings.Replace(program, "CODE", code, 1))
		var out, errb strings.Builder
		run(t.Context(), append(vset("workers=2", "strategy=proof", "timeout=20s"), src), &out, &errb)
		if got := !strings.Contains(out.String(), ": assertion"); got != holds || errb.Len() > 0 && !strings.Contains(errb.String(), "warning") {
			t.Errorf("%s: proved %t: %s%s", code, got, out.String(), errb.String())
		}
		pogo(t, map[bool]int{true: 0, false: 1}[holds], "check", src)
	}
}

// TestCheckNamesInTexts: machines named in an assert's text or a print still count once when they change places, and those
// whose names code compares don't.
func TestCheckNamesInTexts(t *testing.T) {
	states := func(code string) (n int) {
		src := filepath.Join(t.TempDir(), "names.p")
		write(t, src, `event eGo; event eAt: machine;
machine W { var boss: machine; start state S { entry (b: machine) { boss = b; send this, eGo; } on eGo do { send boss, eAt, this; } } }
machine Main { var at: set[machine]; start state S { entry { new W(this); new W(this); new W(this); }
  on eAt do (w: machine) { `+code+` at += (w); } } }
`)
		var out struct {
			States int  `json:"states"`
			Proven bool `json:"proven"`
		}
		for line := range strings.Lines(pogo(t, 0, "check", "-x", "-f", "json", src)) {
			if err := json.Unmarshal([]byte(line), &out); err != nil {
				t.Fatal(err)
			}
			n = max(n, out.States)
		}
		if n == 0 || !out.Proven {
			t.Fatalf("%s: %+v", code, out)
		}
		return n
	}
	plain := states("")
	if n := states(`print format("{0}", w); assert !(w in at), format("{0} again", w);`); n != plain {
		t.Errorf("%d states with the names in texts, %d without", n, plain)
	}
	if n := states(`assert format("{0}", w) != "";`); n <= plain {
		t.Errorf("%d states with the names compared, %d without", n, plain)
	}
}

// TestVerifyProbeHints: --probe prints the missing fact under the failure and in json's hint; --dev sets a short
// timeout where no flag gives one.
func TestVerifyProbeHints(t *testing.T) {
	src := filepath.Join(t.TempDir(), "probe.p")
	if err := os.WriteFile(src, []byte(`
event eInc;
event eGo;
machine Job { start state Start { on eGo goto Done; ignore eInc; } state Done { ignore eGo, eInc; } }
machine Boss { var j: Job; start state S { on eGo do { send j, eInc; } } }
Lemma l { invariant to_done: forall (e: eInc, m: Job) :: sent e && e targets m ==> m is Done; }
Proof P { prove l; }
`), 0o600); err != nil {
		t.Fatal(err)
	}
	const fact = "proved when assuming invariant forall (j: Job) :: !(j is Start);"
	args := append(vset("strategy=proof", "timeout=2s"), "--probe", src)
	var out, errb strings.Builder
	if code := run(t.Context(), args, &out, &errb); code != 1 || !strings.Contains(out.String(), "          hint: "+fact) {
		t.Fatalf("exit %d: %s%s", code, out.String(), errb.String())
	}
	out.Reset()
	if code := run(t.Context(), append([]string{"verify", "-f", "json"}, args[1:]...), &out, &errb); code != 1 {
		t.Fatalf("exit %d: %s", code, out.String())
	}
	var res struct {
		Proofs []struct {
			Failures []struct{ Step, Hint string } `json:"failures"`
		} `json:"proofs"`
	}
	if err := json.Unmarshal([]byte(out.String()), &res); err != nil || len(res.Proofs) != 1 ||
		!slices.ContainsFunc(res.Proofs[0].Failures, func(f struct{ Step, Hint string }) bool { return strings.HasPrefix(f.Hint, fact) }) {
		t.Errorf("json (%v): %s", err, out.String())
	}
	out.Reset()
	start := time.Now()
	if code := run(t.Context(), append(vset("strategy=proof"), "--dev", src), &out, &errb); code != 1 ||
		!strings.Contains(out.String(), "--probe names one") || time.Since(start) > 4*devTimeout {
		t.Errorf("--dev: exit %d after %s: %s", code, time.Since(start), out.String())
	}
}

// TestVerifyFailFast: --fail-fast, or its setting, ends verify at the first counterexample, though a step takes the solver all its time.
// It says that it stopped and how much wasn't checked; a proof and its exit code stay as they are.
func TestVerifyFailFast(t *testing.T) {
	const src = `event eCube: (a: int, b: int, c: int); event eOne; event eTwo;
machine A { start state S { on eCube do (p: (a: int, b: int, c: int)) {
  assert p.a <= 0 || p.b <= 0 || p.c <= 0 || p.a * p.a * p.a + p.b * p.b * p.b != p.c * p.c * p.c; } } }
machine B { var one: bool; start state S { entry { send this, eOne; send this, eTwo; } on eOne do { one = true; } on eTwo do { assert !one; } } }
init-condition forall (x: B) :: !x.one;
invariant toA: forall (e: event, m: machine) :: inflight e && e targets m && e is eCube ==> m is A;
invariant toB: forall (e: event, m: machine) :: inflight e && e targets m && (e is eOne || e is eTwo) ==> m is B;
`
	const stopped = "stopped at the first counterexample (--fail-fast)"
	f, right := filepath.Join(t.TempDir(), "cube.p"), filepath.Join(t.TempDir(), "right.p")
	write(t, f, src)
	write(t, right, "event eOne; machine A { start state S { entry { send this, eOne; } on eOne do { } } }\n"+
		"invariant toA: forall (e: event, m: machine) :: inflight e && e targets m && e is eOne ==> m is A;\n")
	slow := vset("timeout=5m")
	start := time.Now()
	for _, args := range [][]string{append(slow, "--fail-fast", f), append(slow, "--set", "verify.fail-fast=true", f)} {
		out := pogo(t, 1, args...)
		for _, want := range []string{"COUNTEREXAMPLE", "assertion breaks after 3 steps", " not checked)", stopped, "not verified"} {
			if !strings.Contains(out, want) {
				t.Errorf("no %q: %s", want, out)
			}
		}
		if strings.Contains(out, "A.S on eCube") {
			t.Errorf("a verdict on what wasn't checked: %s", out)
		}
	}
	if out := pogo(t, 1, append(slow, "--fail-fast", "-f", "json", f)...); !strings.Contains(out, `"stopped":true`) || !strings.Contains(out, `"verdict":"stopped"`) {
		t.Errorf("json: %s", out)
	}
	if took := time.Since(start); took > 3*time.Minute {
		t.Errorf("it took %v", took)
	}
	if out := pogo(t, 0, append(slow, "--fail-fast", right)...); strings.Contains(out, "stopped") {
		t.Errorf("a proof stopped: %s", out)
	}
}

// TestVerifySpecStarts: P runs each spec's start entry before any machine, so verify checks it, and the invariants after it, and
// goes on from there, in the proof and in both searches.
func TestVerifySpecStarts(t *testing.T) {
	const entry, inv = "v = 5;", "invariant z: P.v == 5"
	proof, all := vset("strategy=proof", "timeout=5s"), []string{"check", "-x"}
	small := []string{"strategy=search", "machines=1", "depth=2"}
	solver, explicit := vset(append(small, "explore=0")...), vset(small...)
	// wrong is refused where says tells, with a trace by each search that breaks what.
	wrong := func(name, old, with, says, what string) []variant {
		return []variant{{name, old, with, proof, 1, says},
			{name + ", the solver's trace", old, with, solver, 1, what},
			{name + ", explored", old, with, explicit, 1, "explored: the interpreter takes these steps"}}
	}
	fails := func(name, old, with, what string) []variant {
		return append(wrong(name, old, with, "initial states: "+what, "replayed: the interpreter runs these steps to the same states, and the last one fails"),
			variant{name + ", run", old, with, all, 1, "BUG"})
	}
	right := func(name, old, with string) []variant {
		return []variant{{name, old, with, proof, 0, "\nverified: "}, {name + ", run", old, with, all, 0, "proven"}}
	}
	runVariants(t, `
event eX;
event eY: int;
spec P observes eX {
  var v: int; var q: seq[int];
  start state O { entry { v = 5; } on eX do { assert v == 5; } on eY do (n: int) { v = n; } }
  state R { entry (n: int) { v = n; } on eX do { assert v == 5; } }
  fun up(n: int) { if (n > 0) { v = v + 1; up(n - 1); } }
}
spec Q observes eX { var w: int; start state O { on eX do { assert w == 0; } exit { w = 1; } } }
machine M { start state S { entry { announce eX; } ignore eX, eY; } }
init-condition P.v == 0 && P.q == default(seq[int]) && Q.w == 0;
invariant z: P.v == 5 && Q.w == 0;
Proof { prove z; prove default using z; }
test tc [main=M]: assert P, Q in { M };
`, slices.Concat(
		right("sets", entry, entry),
		right("goes on", entry, "goto R, 5;"),
		right("raises", entry, "raise eY, 5;"),
		right("loops", entry, "while (v < 5) { v = v + 1; }"),
		right("calls itself", entry, "up(5);"),
		right("asserts", entry, "assert v == 0; v = 5; assert v == 5;"),
		right("starts as it says", entry, "assert sizeof(q) == 0; q += (0, 5); v = q[0];"),
		fails("asserts wrongly", entry, "v = 5; assert v == 0;", "assertion"),
		fails("asserts wrongly further on", entry, "goto R, 5; } exit { assert false;", "assertion"),
		fails("fails", entry, "v = q[0];", "the index is in range"),
		fails("divides by zero", entry, "v = 5 / v;", "the divisor isn't zero"),
		wrong("goes round", entry, "v = v + 1; if (v < 4) { goto O; }", "initial states: invariant z", "invariant z breaks after 0 steps"),
		wrong("breaks an invariant", inv, "invariant z: P.v == 0", "initial states: invariant z",
			"replayed: the interpreter runs these steps to the same states, and the invariant fails in the last"),
		wrong("breaks an invariant further on", entry, "goto R, 6;", "initial states: invariant z",
			"replayed: the interpreter runs these steps to the same states, and the invariant fails in the last"),
		wrong("loops on", entry, "while (v < 60) { v = v + 1; }", "initial states: invariant z", "invariant z breaks after 0 steps"),
	))
	runVariants(t, `
event eX;
spec P observes eX { var v: int; start state O { entry { v = 5; } on eX do { assert v == 0; } } }
machine M { start state S { entry { announce eX; } ignore eX; } }
init-condition P.v == 0;
Proof { prove default; }
test tc [main=M]: assert P in { M };
`, []variant{
		{"a later step fails", "", "", proof, 1, "M.S entry: assertion"},
		{"a later step fails, the solver's trace", "", "", solver, 1, "replayed: the interpreter runs these steps to the same states, and the last one fails"},
		{"a later step fails, explored", "", "", explicit, 1, "explored: the interpreter takes these steps, and the last one fails"},
		{"a later step fails, run", "", "", all, 1, "assertion failed"},
	})
}

// TestVerifyPrintFails: a print whose value can't be computed fails the run, so it fails the proof.
func TestVerifyPrintFails(t *testing.T) {
	proof, all := vset("strategy=proof", "timeout=1s"), []string{"check", "-x"}
	runVariants(t, `
machine M { var n: int; var s: seq[int]; var a: any; start state S { entry { if (n > 0) { print format("{0}", 7 / n); } } } }
Proof { prove default; }
test tc [main=M]: { M };
`, []variant{
		{"guarded", "n > 0", "n > 0", proof, 0, "verified"},
		{"by zero", "n > 0", "n < 1", proof, 1, "not verified"},
		{"by zero, run", "n > 0", "n < 1", all, 1, "division by zero"},
		{"index", "n > 0) { print format(\"{0}\", 7 / n)", "n < 1) { print format(\"{0}\", s[n])", proof, 1, "not verified"},
		{"index, run", "n > 0) { print format(\"{0}\", 7 / n)", "n < 1) { print format(\"{0}\", s[n])", all, 1, "out of range"},
		{"cast", "7 / n", "a as int", proof, 1, "not verified"},
	})
}

// TestVerifyRuleInHandler: a rule in the middle of a handler is about what the handler did so far.
func TestVerifyRuleInHandler(t *testing.T) {
	proof, search := vset("strategy=proof", "timeout=1s"), vset("strategy=search", "machines=1")
	runVariants(t, `
machine M { var x: int; start state S { entry { x = 1; assert forall (m: M) :: m == this ==> m.x == 1; x = 0; } } }
init-condition forall (m: M) :: m.x == 0;
invariant zero: forall (m: M) :: m.x == 0;
`, []variant{
		{"right", "m.x == 1", "m.x == 1", proof, 0, "verified"},
		{"wrong", "m.x == 1", "m.x == 0", proof, 1, "not verified"},
		{"wrong, run", "m.x == 1", "m.x == 0", search, 1, "COUNTEREXAMPLE"},
	})
}

// TestVerifyLoopKeepsKind: a Car-typed local a loop sets is still a Car after it, so the repro's eGo, sent to it,
// goes to a Car with no `best is Car` loop invariant.
func TestVerifyLoopKeepsKind(t *testing.T) {
	var out, errb strings.Builder
	if code := run(t.Context(), append(vset("workers=2", "strategy=proof", "timeout=20s"), "../../testdata/pogo/repros/non-null-is-type.p"), &out, &errb); code != 0 ||
		!strings.Contains(out.String(), "ok   P: prove l_go_to, l_known, l_real") {
		t.Errorf("exit %d: %s%s", code, out.String(), errb.String())
	}
}

// TestVerifyMachineKinds: P lets a K variable hold another kind of machine in many ways, and verify, whose proofs take it to
// hold a K, proves no program that does.
func TestVerifyMachineKinds(t *testing.T) {
	const set, handler = "k = new K();", "on eN do (x: N) { assert nn == x || nn != x; }"
	proof, all := vset("strategy=proof", "timeout=50ms"), []string{"check", "-x"}
	wrong := func(name, old, with string) []variant {
		return []variant{{name, old, with, proof, 1, "(P doesn't check it)"}, {name + ", run", old, with, all, 1, "assertion failed"}}
	}
	wrongly := func(name, old, with string) []variant {
		return []variant{{name, old, with, vset("strategy=proof", "timeout=1s"), 1, "M.S entry: assertion (unknown"}, {name + ", run", old, with, all, 1, "assertion failed"}}
	}
	right := func(name, old, with string) []variant {
		return []variant{{name, old, with, vset("strategy=proof", "timeout=5s"), 0, "\nverified: "}, {name + ", run", old, with, all, 0, "proven"}}
	}
	runVariants(t, `
event eGo;
event eN: N;
event eK: K;
event eAny: any;
event eBoth: (k: K, n: N);
pure first(t: any): (a: K, b: int) = t as (a: K, b: int);
pure held(t: any): machine = first(t).a;
interface IL((k: N, n: N));
machine N { start state S { ignore eGo, eN, eK, eAny, eBoth; } }
machine K { start state S { ignore eGo, eN, eK, eAny, eBoth; } }
machine L { start state S { entry (p: (k: K, n: N)) { assert p.k == default(K) || p.k != p.n; } ignore eGo, eN, eK, eAny, eBoth; } }
machine M {
  var nn: N; var kept: K;
  start state S {
    entry {
      var n: N; var k: K; var kk: K; var o: machine; var e: event; var a: any; var at: seq[(a: K, b: int)];
      var ks: seq[K]; var ns: seq[N]; var sk: set[K]; var sn: set[N];
      var mk: map[K, int]; var mn: map[N, int]; var dk: map[int, (int, set[K])]; var dn: map[int, (int, set[N])];
      n = new N(); nn = n; o = n;
      k = new K();
      assert k == default(K) || k != n;
      assert plain(n) == default(K) || plain(n) != n;
      send this, eN, n;
    }
    on eN do (x: N) { assert nn == x || nn != x; }
    on eK do (x: K) { assert x == default(K) || x != nn; }
    ignore eGo, eAny, eBoth;
  }
  state T { entry (x: K) { assert x == default(K) || x != nn; } ignore eGo, eN, eK, eAny, eBoth; }
  fun plain(x: N): K { return default(K); }
  fun same(x: K): K { return x; }
  fun took(x: K) { assert x == default(K) || x != nn; }
  fun keep(x: N) { kept = x; }
}
spec Told observes eBoth { start state S { on eBoth do (p: (k: K, n: N)) { assert p.k == default(K) || p.k != p.n; } } }
fun asK(x: N): K { return x; }
pure wrapped(x: N): K = asK(x);
pure wrapped2(x: N): K = wrapped(x);
Proof { prove default; }
module sys = { M, N, K, L -> IL };
test tc [main=M]: assert Told in sys;
`, slices.Concat(
		right("a K", set, set),
		right("a K cast back", set, "k = new K(); o = k; k = o as K; a = k; k = a as K; k = o to K;"),
		right("Ks cast back", set, "k = new K(); ks += (0, k); a = ks; ks = a as seq[K]; mk[k] = 1; a = mk; mk = a as map[K, int]; k = ks[0];"),
		right("a K passed on", set, "k = new K(); k = same(k); a = (a = k, b = 1); k = first(a).a; new L((k = k, n = n)); send this, eK, k;"),
		right("a tuple as a pure function's any", set, "k = new K(); k = first((a = k, b = 1)).a;"),
		right("kinds compared", set, "k = new K(); if (k == n || n == k || n in sk || k in ns) { k = default(K); }"),
		right("a cast that isn't run", set, "a = (a = n, b = 1); if (false) { k = (a as (a: K, b: int)).a; }"),
		wrong("assigned", set, "k = n;"),
		wrong("cast", set, "k = o as K;"),
		wrong("converted", set, "k = o to K;"),
		wrong("cast from any", set, "a = n; k = a as K;"),
		wrong("in a tuple", set, "a = (a = n, b = 1); k = (a as (a: K, b: int)).a;"),
		wrong("in a seq", set, "ns += (0, n); ks = ns; k = ks[0];"),
		wrong("in a seq in any", set, "ns += (0, n); a = ns; ks = a as seq[K]; k = ks[0];"),
		wrong("added to a seq", set, "ks += (0, n); k = ks[0];"),
		wrong("added to a set", set, "sk += (n); k = choose(sk);"),
		wrong("a map's key", set, "mk[n] = 1; k = keys(mk)[0];"),
		wrong("a map's keys", set, "mn[n] = 1; a = mn; mk = a as map[K, int]; k = keys(mk)[0];"),
		wrong("deep in a map", set, "sn += (n); dn[1] = (2, sn); a = dn; dk = a as map[int, (int, set[K])]; k = choose(dk[1].1);"),
		wrong("a loop's element", set, "sn += (n); foreach (kk in sn) { k = kk; }"),
		wrong("an argument", set, "k = same(n);"),
		wrong("a result", "return default(K);", "return x;"),
		wrong("a pure function's", set, "a = (a = n, b = 1); k = first(a).a;"),
		wrong("a pure function's, inside", set, "a = (a = n, b = 1); k = held(a) as K;"),
		wrong("a goto's argument", set, "goto T, n;"),
		wrong("a payload", set, "send this, eK, n;"),
		wrong("an event's payload", set, "e = eK; send this, e, n;"),
		wrong("a raised payload", set, "raise eK, o as K;"),
		wrong("a raised payload's handler", "send this, eN, n;\n    }\n    "+handler, "raise eN, n; } on eN do took;"),
		wrong("a handler's parameter", handler, "on eN do (x: K) { assert x == default(K) || x != nn; }"),
		wrong("a named handler's parameter", handler, "on eN do took;"),
		wrong("a transition's parameter", handler, "on eN goto T with (x: K) { assert x == default(K) || x != nn; }"),
		wrong("a transition's payload", handler, "on eN goto T;"),
		wrong("a receive's parameter", "send this, eN, n;", "send this, eN, n; receive { case eN: (x: K) { assert x == default(K) || x != nn; } }"),
		wrong("a received payload", "send this, eN, n;", "send this, eK, n; receive { case eK: (x: K) { assert x == default(K) || x != nn; } }"),
		right("a K announced", set, "k = new K(); announce eBoth, (k = k, n = n);"),
		wrong("an announced payload", set, "announce eBoth, (k = n, n = n);"),
		wrong("a tuple's field", set, "at += (0, (a = k, b = 1)); at[0].a = n; k = at[0].a;"),
		wrong("a function's variable", set, "keep(n); assert kept == default(K) || kept != nn;"),
		wrong("a loop over a map's keys", set, "mn[n] = 1; foreach (kk in keys(mn)) { k = kk; }"),
		[]variant{ // check doesn't run a pure function that calls a fun
			{"a fun's, in a pure function", set, "k = wrapped(n);", proof, 1, "(P doesn't check it)"},
			{"a fun's, in a pure function inside", set, "k = wrapped2(n);", proof, 1, "(P doesn't check it)"},
		},
		wrong("a new machine's argument", set, "new L((k = n, n = n));"),
		wrong("through an interface", set, "new IL((k = n, n = n));"),
	))
	runVariants(t, `
machine N { start state S { } }
machine K { start state S { } }
machine M { start state S { entry { var a: any; var k: K; a = (a = new N(), b = 1); if (a == 1) { k = (a as (a: K, b: int)).a; } assert false; } } }
Proof { prove default; }
test tc [main=M]: { M, N, K };
`, []variant{
		{"a cast that isn't run proves nothing", "", "", proof, 1, "assertion (unknown"},
		{"a cast that isn't run proves nothing, run", "", "", all, 1, "assertion failed"},
	})
	runVariants(t, `
event eX: (a: K, b: int);
pure only(): M;
machine N { start state S { } }
machine K { start state S { } }
machine M { var t: (a: K, b: int); var n: int; start state S { entry { var a: any; var i: int; a = (a = new N(), b = 1);
  if (a == 1) { t = a as (a: K, b: int); while (i < n) { i = i + 1; } }
  assert false; } ignore eX; } }
spec P observes eX { var t: (a: K, b: int); start state S { on eX do (p: (a: K, b: int)) { t = p; } } }
init-condition forall (m: M) :: m == only();
invariant one: forall (m: M) :: m == only();
invariant kind: only().t.a == default(K) || only().t.a is K;
invariant told: P.t.a == default(K) || P.t.a is K;
Proof { prove one, kind, told; prove default using one, kind, told; }
test tc [main=M]: assert P in { M, N, K };
`, slices.Concat(
		wrongly("a rule read in a loop that isn't run proves nothing", "t = a as", "t = a as"),
		wrongly("a rule read in a loop after an announce that isn't run proves nothing", "t = a as (a: K, b: int);", "announce eX, a as (a: K, b: int);"),
	))
}

// TestVerifyDeepRecursionMemory: functions that call themselves and the next one are each checked once past verify.unroll, not
// once for each way there.
func TestVerifyDeepRecursionMemory(t *testing.T) {
	const layers = 12
	var funs strings.Builder
	for i := range layers {
		fmt.Fprintf(&funs, "  fun f%d(d: int) { if (d > 0) { f%[1]d(d - 1); f%d(d - 1); k = k + 1; } }\n", i, min(i+1, layers-1))
	}
	src := filepath.Join(t.TempDir(), "layers.p")
	write(t, src, "machine M { var k: int; start state S { entry { f0(2); } }\n"+funs.String()+"}\nProof { prove default; }\n")
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	pogo(t, 0, append(vset("workers=1", "strategy=proof"), src)...)
	runtime.ReadMemStats(&after)
	mb := (after.TotalAlloc - before.TotalAlloc) >> 20
	t.Logf("%d MB allocated", mb)
	if mb > 300 {
		t.Error("too much")
	}
}

// notProved are variants of a program that fails: verify, run as proof, says says of it, and check -x msg.
func notProved(name, old, with string, proof []string, says, msg string) []variant {
	return []variant{{name, old, with, proof, 1, says}, {name + ", run", old, with, []string{"check", "-x"}, 1, msg}}
}

// TestVerifyLoopChanges: verify counts what a loop or a recursive function changes by a call in a while's condition, a send's
// target or an assume, and by declaring a variable again.
func TestVerifyLoopChanges(t *testing.T) {
	const loop, claim = "while (more()) { }", "assert false"
	proof := vset("strategy=proof", "timeout=1s", "unroll=2")
	changed := func(name, by, wrong string) []variant {
		return notProved(name, loop+" "+claim, by+" "+wrong, proof, "not verified", "assertion failed")
	}
	runVariants(t, `
event eX;
machine M {
  var n: int;
  start state S { entry { var i: int; n = 0; while (more()) { } assert false; } ignore eX; }
  fun more(): bool { n = n + 1; return n < 9; }
  fun self(): machine { n = n + 1; return this; }
  fun up(): bool { n = n + 1; return true; }
  fun again(k: int) { if (k > 0) { assume up(); again(k - 1); if (k < 0) { print "no"; } } }
}
Proof { prove default; }
test tc [main=M]: { M };
`, slices.Concat(
		changed("condition", loop, claim),
		changed("target", "while (i < 9) { send self(), eX; i = i + 1; }", "assert n < 5"),
		changed("assume", "while (i < 9) { assume up(); i = i + 1; }", "assert n < 5"),
		changed("declared again", "i = 7; while (more()) { var i: int; }", "assert i == 7"),
		changed("recursion", "again(9);", "assert n < 5"),
	))
}

// TestVerifyDeepRecursion: what fails deeper in a recursion than verify.unroll isn't proved, in functions, in a spec's entries and
// in what a raised event runs, and a failure's hint says what to do.
func TestVerifyDeepRecursion(t *testing.T) {
	const body, hint = "BODY", "where f calls itself more than verify.unroll deep"
	fails := func(name, with, says, msg string) []variant {
		return notProved(name, body, with, vset("strategy=proof", "timeout=1s"), says, msg)
	}
	runVariants(t, `
machine M {
  var k: int;
  start state S { entry { f(20); BODY
}
Proof { prove default; }
test tc [main=M]: { M };
`, slices.Concat(
		fails("assert", "} } fun f(a: int) { if (a > 0) { f(a - 1); } assert a != 1; }", hint, "assertion failed"),
		fails("division", "} } fun f(a: int) { if (a > 0) { f(a - 1); } k = 7 / (a - 1); }", hint, "division by zero"),
		fails("then nothing", "assume false; } } fun f(a: int) { assert a > 0; f(a - 1); print \"f\"; }", hint, "assertion failed"),
		fails("through another", "} } fun f(a: int) { if (a > 0) { g(a - 1); k = 1; } } fun g(a: int) { assert a != 1; f(a); }", hint, "assertion failed"),
	))
	runVariants(t, `
event eX: int; event eR;
spec P observes eX { var c: int; BODY }
machine M { start state S { entry { announce eX, 20; } ignore eX, eR; } }
Proof { prove default; }
test tc [main=M]: assert P in { M };
`, slices.Concat(
		fails("spec function", "start state S { on eX do (n: int) { f(n); } } fun f(n: int) { assert n != 1; if (n > 0) { f(n - 1); c = 1; } }", hint, "assertion failed"),
		fails("spec entries", "start state S { on eX goto A; } state A { entry (n: int) { assert n != 1; if (n > 0) { goto A, n - 1; } } }",
			"P's gotos lead to A again", "assertion failed"),
		fails("spec function at the start", "start state S { entry { f(20); } on eX do { } } fun f(n: int) { assert n != 1; if (n > 0) { f(n - 1); c = 1; } }",
			hint, "assertion failed"),
		fails("spec entries at the start", "start state S { entry { assert c < 15; c = c + 1; goto A; } on eX do { } } state A { entry { goto S; } }",
			"P's gotos lead to ", "assertion failed"),
		fails("spec entries going round at the start", `start state S { entry { c = c + 1; if (c < 30) { goto A; } } on eX do { } }
  state A { entry { c = c + 1; if (c < 31) { goto B; } } } state B { entry { c = c + 1; assert c < 20; if (c < 32) { goto S; } } }`,
			"P's gotos lead to ", "assertion failed"),
		fails("raised again", `start state S { on eX do (n: int) { f(n); } on eR do { assert c != 3; c = c + 1; f(20); } }
  fun f(n: int) { if (n > 0) { f(n - 1); } else { raise eR; } c = 0; }`, "recursion leads here again", "assertion failed"),
	))
	runVariants(t, `
event eR;
machine M {
  var k: int;
  start state S { entry { f(12); } on eR do { assert k < 3; k = k + 1; f(12); } }
  fun f(n: int) { if (n > 0) { f(n - 1); } else { raise eR; } print "f"; }
}
invariant none: forall (e: event) :: inflight e ==> !(e is eR);
Proof { prove default using none; }
test tc [main=M]: { M };
`, fails("raised by a machine", body, "FAIL Proof 1: prove default using none", "assertion failed"))
	// each of P's states is reached deep from several places in M's entry, where M.x is another
	reads := func(name, with string, verdict int) variant {
		return variant{"reads the machine, " + name, "RULE", with, vset("strategy=proof", "timeout=1s"), verdict, "verified: "}
	}
	runVariants(t, `
event eX; event eY;
spec P observes eX, eY { var c: int; var y: bool;
  start state S { on eX do { c = 0; y = false; goto A; } on eY do { c = 0; y = true; goto D; } }
  state A { entry { c = c + 1; if (c < 30) { goto B; } goto S; } ignore eX, eY; }
  state B { entry { c = c + 1; if (c < 30) { goto C; } goto S; } ignore eX, eY; }
  state C { entry { c = c + 1; assert c < 20 || (forall (m: M) :: RULE); if (c < 30 && y) { goto D; } if (c < 30) { goto A; } goto S; } ignore eX, eY; }
  state D { entry { c = c + 1; if (c < 30) { goto E; } goto S; } ignore eX, eY; }
  state E { entry { c = c + 1; if (c < 30) { goto C; } goto S; } ignore eX, eY; }
}
machine M {
  var x: int;
  start state S { entry { x = 1; announce eX; x = 2; announce eX; x = 3; announce eY; x = 0; } ignore eX, eY; }
}
init-condition forall (m: M) :: m.x == 0;
invariant zero: forall (m: M) :: m.x == 0;
Proof { prove zero; prove default using zero; }
`, []variant{
		reads("holds", "m.x == m.x", 0),
		reads("first place", "m.x != 1", 1),
		reads("second place", "m.x != 2", 1),
		reads("another way round", "m.x != 3", 1),
	})
}

// TestVerifyQuorumMonotone: a set holding a quorum is a quorum. As an init condition it holds only at the start, as P
// has it, so Blocked's step is unknown and its hint names the condition; as an axiom it holds in every step.
func TestVerifyQuorumMonotone(t *testing.T) {
	b, err := os.ReadFile("../../testdata/pogo/repros/quorum-monotone.p")
	if err != nil {
		t.Fatal(err)
	}
	t.Chdir(t.TempDir())
	repro, cond := string(b), "init-condition forall (q: set[machine], s: set[machine])"
	for _, v := range []struct {
		src, want string
		code      int
	}{
		{repro, "quorum-monotone.p:8:16 read no state, so stated as axioms", 1},
		{strings.Replace(repro, cond, "axiom forall (q: set[machine], s: set[machine])", 1), "verified:", 0},
	} {
		if err := os.WriteFile("quorum-monotone.p", []byte(v.src), 0o600); err != nil {
			t.Fatal(err)
		}
		var out, errb strings.Builder
		args := append(vset("workers=2", "strategy=proof", "timeout=5s"), "quorum-monotone.p")
		if code := run(t.Context(), args, &out, &errb); code != v.code || !strings.Contains(out.String(), v.want) {
			t.Errorf("exit %d, want %d and %q: %s%s", code, v.code, v.want, out.String(), errb.String())
		}
	}
}

// TestVerifyRejectedQuery: the repro's assert whose query cvc5 rejects is reported unknown with the solver's error
// instead of ending the run.
func TestVerifyRejectedQuery(t *testing.T) {
	var out, errb strings.Builder
	code := run(t.Context(), append(vset("workers=2", "strategy=proof", "unroll=1", "timeout=2s"),
		"../../testdata/pogo/repros/solver-rejects-query.p"), &out, &errb)
	if code != 1 || strings.Count(out.String(), "(unknown: the solver rejected the query: Array theory solver") != 1 ||
		!strings.Contains(out.String(), "not verified: 9 obligations") {
		t.Errorf("exit %d: %s%s", code, out.String(), errb.String())
	}
}

// TestVerifyCrashedSolver: the solver's crash on one query doesn't end the run.
func TestVerifyCrashedSolver(t *testing.T) {
	var out, errb strings.Builder
	code := run(t.Context(), append(vset("workers=2", "strategy=proof", "timeout=1s"),
		"../../testdata/pogo/repros/solver-crashes-on-query.p"), &out, &errb)
	if code != 1 || !strings.Contains(out.String(), "not verified: 6 obligations") || strings.Contains(errb.String(), "exited") {
		t.Errorf("exit %d: %s%s", code, out.String(), errb.String())
	}
}

// TestVerifyNestedLoopsMemory: loops three deep through inlined calls, unrolled 8 times, encode in tens of MB: their
// obligations share the script before them instead of each holding a copy (some 480 MB).
func TestVerifyNestedLoopsMemory(t *testing.T) {
	var out, errb strings.Builder
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	run(t.Context(), append(vset("workers=1", "strategy=search", "machines=1", "unroll=8"),
		"../../testdata/pogo/repros/nested-loops.p"), &out, &errb)
	runtime.ReadMemStats(&after)
	if mb := (after.TotalAlloc - before.TotalAlloc) >> 20; mb > 150 || !strings.Contains(out.String(), "not checked: verify.strategy=search") {
		t.Errorf("%d MB allocated: %s%s", mb, out.String(), errb.String())
	}
}

// TestVerifyUnrollBudget: a step past verify.unroll-budget unrolls its loops fewer times, with a warning naming it.
func TestVerifyUnrollBudget(t *testing.T) {
	var out, errb strings.Builder
	run(t.Context(), append(vset("strategy=proof", "timeout=1s", "unroll-budget=1"),
		"../../testdata/pogo/repros/nested-loops.p"), &out, &errb)
	if !strings.Contains(out.String(), "warning: Tester.Start on eGo: loops unrolled 1 time, not 8: at 8 its 110 MB of queries pass verify.unroll-budget 1 (MB)") {
		t.Errorf("%s%s", out.String(), errb.String())
	}
}

// TestVerifyNestedUnroll: loops nested two deep run exactly at the default verify.unroll, under the nesting budget, so a
// count over them verifies.
func TestVerifyNestedUnroll(t *testing.T) {
	f := filepath.Join(t.TempDir(), "area.p")
	src := `fun Area(n: int): int {
    var i: int; var j: int; var t: int;
    while (i < n) { j = 0; while (j < n) { t = t + 1; j = j + 1; } i = i + 1; }
    return t;
}
machine M { start state S { entry { assert Area(3) == 9, "area"; } } }
Theorem T { invariant started: forall (m: M) :: m is S; }
Proof P { prove T; }
`
	if err := os.WriteFile(f, []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	var out, errb strings.Builder
	if code := run(t.Context(), append(vset("workers=2", "strategy=proof"), f), &out, &errb); code != 0 ||
		!strings.Contains(out.String(), "verified:") {
		t.Errorf("exit %d: %s%s", code, out.String(), errb.String())
	}
}

// TestVerifyKeepPerInvariant: a loop that breaks B keeps A all the same, and B's failure names the loop and
// verify.keep-timeout.
func TestVerifyKeepPerInvariant(t *testing.T) {
	f := filepath.Join(t.TempDir(), "keep.p")
	src := `event e;
machine M {
    var a: int; var b: int; var n: int;
    start state S {
        entry { send this, e; }
        on e do { var i: int; while (i < n) { a = a + 1; b = b - 1; i = i + 1; } send this, e; }
    }
}
init-condition forall (m: M) :: m.a == 0 && m.b == 0;
Theorem T { invariant A: forall (m: M) :: m.a >= 0; invariant B: forall (m: M) :: m.b >= 0; }
Proof P { prove T; }
`
	if err := os.WriteFile(f, []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	var out, errb strings.Builder
	code := run(t.Context(), append(vset("workers=2", "strategy=proof", "unroll=1"), f), &out, &errb)
	got := out.String()
	if code != 1 || strings.Contains(got, "invariant T_A") || !strings.Contains(got, "invariant T_B") ||
		!strings.Contains(got, "after: the loop at "+f+":6:31") || !strings.Contains(got, "within verify.keep-timeout 2s to keep T_B") {
		t.Errorf("exit %d: %s%s", code, got, errb.String())
	}
}

// TestVerifyForeachVisitedOld: FiniteMonotonic's wake loop (visited, no told set) and CRDT merge (old(counter), no
// before copy) prove through the CLI.
func TestVerifyForeachVisitedOld(t *testing.T) {
	for _, f := range []string{"ReplicatedLog.p", "CRDT.p"} {
		var out, errb strings.Builder
		src := filepath.Join("../../testdata/pogo/tla", f)
		if code := run(t.Context(), append(vset("strategy=proof", "timeout=30s"), src), &out, &errb); code != 0 ||
			!strings.Contains(out.String(), "verified:") {
			t.Errorf("%s: exit %d: %s%s", f, code, out.String(), errb.String())
		}
	}
}

// TestVerifyChooseBoundHint: an unproved choose(n) names the bound it needs, as an init condition for a constant,
// without --probe.
func TestVerifyChooseBoundHint(t *testing.T) {
	src := filepath.Join(t.TempDir(), "choose.p")
	if err := os.WriteFile(src, []byte(`
event eGo;
pure hashes(): int;
machine M { var got: int; start state S { on eGo do { got = choose(hashes()); } } }
init-condition 0 <= hashes();
Lemma l { invariant t: true; }
Proof P { prove l; }
`), 0o600); err != nil {
		t.Fatal(err)
	}
	const fact = "hint: needs 0 <= hashes() <= 10000: add `init-condition 0 <= hashes() && hashes() <= 10000;`"
	var out, errb strings.Builder
	if code := run(t.Context(), append(vset("strategy=proof", "timeout=2s"), src), &out, &errb); code != 1 ||
		!strings.Contains(out.String(), fact) {
		t.Fatalf("exit %d: %s%s", code, out.String(), errb.String())
	}
}

// TestVerifyWaiting: an answer that only a receive takes is proved to come only then by the invariant that the hint names, with
// `waiting`; a second answer isn't.
func TestVerifyWaiting(t *testing.T) {
	const src = `event eAsk: (c: C); event eYes;
pure server(): S;
axiom server() != default(S);
machine S { start state U { on eAsk do (r: (c: C)) { send r.c, eYes; } } }
machine C { start state A { entry { send server(), eAsk, (c = this,); receive { case eYes: { } } } } }
invariant asks: forall (e: eAsk) :: inflight e ==> waiting e.c for eYes && e targets server();
invariant oneAsk: forall (e: eAsk, f: eAsk) :: inflight e && inflight f && e.c == f.c ==> e == f;
invariant oneYes: forall (e: eYes, f: eYes, m: C) :: inflight e && inflight f && e targets m && f targets m ==> e == f;
invariant either: forall (e: eAsk, f: eYes) :: inflight e && inflight f ==> !(f targets e.c);
invariant toC: forall (e: event, m: machine) :: inflight e && e targets m ==> e is eAsk && m is S || e is eYes && m is C || !(e is eAsk || e is eYes);
`
	const yes = "forall (e: eYes, m: C) :: inflight e && e targets m && m is A ==> waiting m for eYes"
	proof, search := vset("strategy=proof", "timeout=1s"), vset("strategy=search", "machines=2")
	runVariants(t, src+"invariant yes: "+yes+";\n", []variant{
		{"right", "event eYes;", "event eYes;", proof, 0, "verified"},
		{"right, run", "event eYes;", "event eYes;", search, 1, "no counterexample for"},
		{"without it", "invariant yes: " + yes + ";", "", proof, 1, "hint: a receive there takes eYes: add an invariant that it comes only then, " + yes},
		{"two answers", "send r.c, eYes;", "send r.c, eYes; send r.c, eYes;", search, 1, "COUNTEREXAMPLE"},
	})
}

// TestVerifyWaitingEnds: a machine that takes halt in a receive waits no more; a program that never sends halt needs no rule for it.
func TestVerifyWaitingEnds(t *testing.T) {
	const src = `event eGo;
machine M { start state S { entry { send this, halt; receive { case eGo: { } } } } }
invariant waits: forall (m: M) :: started m ==> waiting m;
invariant noGo: forall (e: event) :: inflight e ==> !(e is eGo);
`
	const halts = "send this, halt; "
	proof := vset("strategy=proof", "timeout=1s")
	runVariants(t, src, []variant{
		{"halt", halts, halts, proof, 1, "M taking a message without a handler: invariant waits"},
		{"halt, run", halts, halts, vset("strategy=search", "machines=1"), 1, "COUNTEREXAMPLE"},
		{"no halt", halts, "", proof, 0, "\nverified: "},
	})
}

// TestVerifyWaitingCast: of a cast machine too, only one of the kind that the cast names waits, in a proof and in a run.
func TestVerifyWaitingCast(t *testing.T) {
	const src = `event eA;
pure asK(m: machine): K = m as K;
machine M { start state S { defer eA; entry { send this, eA; receive { case eA: { } } } } }
machine K { start state S { defer eA; entry { send this, eA; receive { case eA: { } } } } }
invariant kind: forall (m: machine) :: waiting asK(m) ==> m is K;
`
	search := vset("strategy=search", "machines=2")
	runVariants(t, src, []variant{
		{"right", "m is K", "m is K", vset("strategy=proof"), 0, "\nverified: "},
		{"right, run", "m is K", "m is K", search, 1, "model-checked"},
		{"wrong", "m is K", "m is M", search, 1, "COUNTEREXAMPLE"},
	})
}

// TestVerifyWaitingHints: a trace that starts with a machine in a receive says so and is replayed; the hint of a receive's event goes
// once a run breaks the obligation; a probe knows the program's receives.
func TestVerifyWaitingHints(t *testing.T) {
	const starts = `event eAsk; event eAnswer;
machine Server { var n: int; start state Up { ignore eAnswer; entry { send this, eAsk; } on eAsk do { if (n == 4) { n = 5; } } } }
machine Client { start state Asking { defer eAnswer; ignore eAsk; entry { receive { case eAnswer: { } } } } }
init-condition forall (s: Server) :: s.n == 0;
invariant low: forall (s: Server, c: Client) :: waiting c ==> s.n != 5;
`
	const twice = `event eYes;
machine C { start state A { entry { send this, eYes; send this, eYes; receive { case eYes: { } } } } }
invariant yes: true;
`
	const probed = `event eAsk: (client: Client); event eAnswer;
machine Server { var n: int; start state Up { defer eAnswer; on eAsk do { n = n + 1; } } }
machine Client { var s: Server; start state Asking { defer eAsk; entry { send s, eAsk, (client = this,); receive { case eAnswer: { } } } } }
invariant asked: forall (e: eAsk) :: inflight e ==> waiting e.client for eAnswer;
invariant low: forall (s: Server) :: s.n < 5;
`
	for _, tc := range []struct {
		name, src   string
		args        []string
		want, never string
	}{
		{"starts", starts, vset("timeout=1s", "machines=2"), "Client(1) Asking, waiting", "its encoding may be wrong"},
		{"twice", twice, vset("machines=1"), "C never receives eYes in A breaks after", "hint: a receive there takes eYes"},
		{"probed", probed, append(vset("strategy=proof", "timeout=1s"), "--probe"), "no probed fact proves it", "proved when assuming invariant forall (s: Server)"},
	} {
		f := filepath.Join(t.TempDir(), tc.name+".p")
		write(t, f, tc.src)
		if out := pogo(t, 1, append(slices.Clone(tc.args), f)...); !strings.Contains(out, tc.want) || strings.Contains(out, tc.never) {
			t.Errorf("%s: want %q, never %q: %s", tc.name, tc.want, tc.never, out)
		}
	}
}

// TestVerifyOrder: neither search has a trace that takes a message before one that P gives the machine first, but each has one where the
// earlier one may be passed over, or may come later: deferred, ignored, not of the receive, or sent for no reason before it. The same where
// a rule uses before, as the search then starts from what that says.
func TestVerifyOrder(t *testing.T) {
	const src = `event eOne; event eTwo; event eGo; event eAsk;
pure b(): B;
pure c(): C;
axiom b() != default(B) && c() != default(C);
machine A { var done: bool; start state S { entry { %s done = true; } } }
machine C { start state S { entry { %s } on eAsk do { send b(), eTwo; } } }
machine B { var one: bool; start state S { %s ignore eAsk; } }
init-condition forall (x: B) :: x == b() && !x.one;
invariant toB: forall (e: event, m: machine) :: inflight e && e targets m && (e is eOne || e is eTwo || e is eGo) ==> m is B;
invariant toC: forall (e: event, m: machine) :: inflight e && e targets m && e is eAsk ==> m is C;
`
	const one, two, goes, ask = "send b(), eOne;", "send b(), eTwo;", "send b(), eGo;", "send c(), eAsk;"
	const takes = "on eOne do { one = true; } on eTwo do { assert one; } ignore eGo;"
	const waits = "defer eOne, eTwo, halt; on eGo do { receive { case eTwo: { assert one; } %s } }"
	const nulls = "%s on null do { assume exists (a: A) :: a.done; goto T; } ignore eGo; } state T { " + takes
	const before = "before"
	for by, args := range map[string][]string{"explored": {"depth=1"}, "solved": {"depth=6", "explore=0"}, before: {"depth=6", "explore=0"}} {
		src := src
		if by == before {
			src += "invariant other: forall (e: event) :: !(e before e);\n"
		}
		for _, c := range []struct {
			name, a, c, b string
			fails         bool
		}{
			{"same sender", one + two, "", takes, false},
			{"by way of another", one + ask, "", takes, false},
			{"by way of another, sent after", ask + one, "", takes, true},
			{"deferred", one + two, "", "defer eOne; on eTwo do { assert one; } ignore eGo;", true},
			{"dropped", one + goes + two, "", "ignore eOne, eTwo; on eGo goto T; } state T { ignore eGo, eOne; on eTwo do { assert one; }", true},
			{"dropped, not handled later", one + goes + two, "",
				"ignore eOne, eTwo; on eGo goto T; } state T { ignore eGo, eTwo; on eOne do { assert false; }", false},
			{"ignored behind the one taken", goes + one + two, "",
				"ignore eOne, eTwo; on eGo goto T; } state T { ignore eGo; on eOne do { one = true; } on eTwo do { assert one; }", false},
			{"the second of equal ones", one + one + two, "", "on eOne do { one = !one; } on eTwo do { assert !one; } ignore eGo;", false},
			{"by name in the other order", two + one, "", "on eTwo do { one = true; } on eOne do { assert one; } ignore eGo;", false},
			{"another sender", "", two, takes, true},
			{"in a receive", goes + one + two, "", fmt.Sprintf(waits, "case eOne: { }"), false},
			{"not of the receive", goes + one + two, "", fmt.Sprintf(waits, ""), true},
			{"halt in a receive", goes + "send b(), halt;" + two, "", fmt.Sprintf(waits, ""), false},
			{"dropped before the null event", one + two, "", fmt.Sprintf(nulls, "ignore eOne; defer eTwo;"), true},
			{"deferred at the null event", one + two, "", fmt.Sprintf(nulls, "defer eOne, eTwo;"), false},
		} {
			t.Run(by+", "+c.name, func(t *testing.T) {
				t.Parallel()
				f := filepath.Join(t.TempDir(), "order.p")
				text, machines := fmt.Sprintf(src, c.a, c.c, c.b), "machines=3"
				if by == before && c.c == "" && !strings.Contains(c.a, ask) { // a world with an idle C takes the solver a minute
					text, machines = strings.Replace(text, " && c() != default(C)", "", 1), "machines=2"
				}
				write(t, f, text)
				out := pogo(t, 1, append(vset(append([]string{"strategy=search", machines, "search-timeout=1m"}, args...)...), f)...)
				if strings.Contains(out, "assertion breaks") != c.fails || strings.Contains(out, "gave up") {
					t.Errorf("fails, want %v: %s", c.fails, out)
				}
			})
		}
	}
}

// TestVerifyBefore: a rule with before has a proof of what rests on the order of messages. Sent the other way round there is a trace, and
// without the link by way of C a step that prints the order it starts from. A deferred message holds back none that came after it.
func TestVerifyBefore(t *testing.T) {
	const src = `event eOne; event eTwo; event eAsk;
pure b(): B;
pure c(): C;
axiom b() != default(B) && c() != default(C);
machine A { start state S { entry { send b(), eOne; send c(), eAsk; } } }
machine C { start state S { on eAsk do { send b(), eTwo; } } }
machine B { var one: bool; start state S { on eOne do { one = true; } on eTwo do { assert one; } } }
init-condition forall (x: B) :: !x.one;
invariant toB: forall (e: event, m: machine) :: inflight e && e targets m && (e is eOne || e is eTwo) ==> m == b();
invariant toC: forall (e: event, m: machine) :: inflight e && e targets m && e is eAsk ==> m == c();
invariant asks: forall (y: eAsk) :: inflight y && !b().one ==> exists (x: eOne) :: x targets b() && x before y;
invariant first: forall (y: eTwo) :: inflight y && !b().one ==> exists (x: eOne) :: x targets b() && x before y;
`
	const sends, swapped = "send b(), eOne; send c(), eAsk;", "send c(), eAsk; send b(), eOne;"
	const first = "exists (x: eOne) :: x targets b() && x before y;"
	for _, c := range []struct {
		name  string
		edits []string // old, new, ...
		code  int
		want  []string
	}{
		{"proved", nil, 0, []string{"verified"}},
		{"over a deferred one", []string{"on eOne do { one = true; }", "defer eOne;"}, 1, []string{"FAIL default", "B.S on eTwo: assertion"}},
		{"sent the other way round", []string{sends, swapped}, 1,
			[]string{"assertion breaks after 5 steps", "invariant first breaks after 3 steps", "replayed: the interpreter runs these steps"}},
		{"a link missing", []string{sends, swapped, "invariant asks: forall (y: eAsk) :: inflight y && !b().one ==> " + first + "\n", "",
			"inflight y && !b().one ==> " + first, "!(exists (x: eOne) :: x before y);"}, 1,
			[]string{"NOT INDUCTIVE", "invariant first breaks in C.S on eAsk", "(before eAsk to C(", "replayed: the interpreter runs these steps"}},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			f := filepath.Join(t.TempDir(), "before.p")
			write(t, f, strings.NewReplacer(c.edits...).Replace(src))
			out := pogo(t, c.code, append(vset("timeout=5s", "machines=3", "messages=2", "depth=5"), f)...)
			for _, want := range c.want {
				if !strings.Contains(out, want) {
					t.Errorf("no %q: %s", want, out)
				}
			}
		})
	}
}

// TestVerifyHotState: a run that ends in a spec's hot state fails verify, though all is proved. Without one, or without a search, verify
// says what it doesn't know.
func TestVerifyHotState(t *testing.T) {
	const src = `event eStart; event eDone;
machine M { start state S { entry { announce eStart; } ignore eStart, eDone; } }
spec Ends observes eStart, eDone {
  start state Idle { on eStart goto Waiting; ignore eDone; }
  hot state Waiting { on eDone goto Idle; ignore eStart; }
}
invariant trivial: forall (m: M) :: m is S;
`
	const warning = "no measure proves that spec Ends leaves its hot states: "
	for _, c := range []struct {
		old, with, strategy string
		code                int
		want                string // "": no warning
	}{
		{"hot state", "hot state", "proof", 0, warning + "pogo check looks at that"},
		{"hot state", "state", "proof", 0, ""},
		{"spec Ends", "scenario Ends", "proof", 0, ""},
		{"hot state", "hot state", "race", 1, "hot.p:3:6: spec Ends ends in hot state Waiting after 1 step: nothing is left to do (1 machine)\n" +
			"     explored: the interpreter takes these steps, and no machine has another to take\n"},
		{"announce eStart;", "announce eStart; announce eDone;", "race", 0, warning + "no run ends in one in the "},
		{"hot state", "state", "race", 0, ""},
		{"spec Ends", "scenario Ends", "race", 0, ""},
	} {
		f := filepath.Join(t.TempDir(), "hot.p")
		write(t, f, strings.Replace(src, c.old, c.with, 1))
		out := pogo(t, c.code, append(vset("strategy="+c.strategy), f)...)
		if c.want == "" && strings.Contains(out, warning) || !strings.Contains(out, c.want) || strings.Contains(out, "\nverified: ") == (c.code == 1) {
			t.Errorf("%s, %s: %s", c.with, c.strategy, out)
		}
	}
	f := filepath.Join(t.TempDir(), "hot.p")
	write(t, f, src)
	if out := pogo(t, 1, append(vset(), "-f", "json", f)...); !strings.Contains(out, `"ok":false`) || !strings.Contains(out, `"Hot":"Waiting"`) {
		t.Errorf("json: %s", out)
	}
}

// TestVerifyMeasure: verify proves that the worker of docs/differences/verify-measure.md finishes, with nothing left to warn of, and says
// what is missing where it may not. check leaves the measure alone.
func TestVerifyMeasure(t *testing.T) {
	text, err := os.ReadFile("../../testdata/pogo/differences/measure.p")
	if err != nil {
		t.Fatal(err)
	}
	const open = "no measure proves that spec Finishes leaves its hot states"
	for _, c := range []struct {
		old, with string
		bug       string // what check says
		code      int
		want      []string
	}{
		{"", "", "", 0, []string{"ok   measure finishes (", "\nverified: "}},
		{"left = 3;", "left = 1000000;", "", 0, []string{"ok   measure finishes (", "\nverified: "}},
		{"left = left - 1;", "left = left - 1; measure = left;", "", 0, []string{"\nverified: "}},
		{"left = left - 1;", "if ($) { left = left - 1; }", "Finishes can loop forever through hot states", 1, []string{
			"ok   all invariants (", "Worker.On on eStep: measure finishes: taking a message that fits lowers a number (unknown: ", open}},
		{"{ send this, eStep; }\n", "if (left > 1) { send this, eStep; }\n", "ended in hot state Waiting", 1, []string{
			"     measure finishes (refuted: a trace below breaks it, so its proof stopped)\nCOUNTEREXAMPLE ",
			": measure finishes breaks after 3 steps (1 machine)\n     hint: Finishes is hot and no message that fits can be taken, or a number is below 0\n" +
				"     explored: the interpreter takes these steps, and the measure fails in the last state\n",
			": spec Finishes ends in hot state Waiting after 3 steps"}},
		{"(worker().left)", "(0)", "", 1, []string{"Worker.On on eStep: measure finishes: taking a message that fits lowers a number (unknown: ",
			"          hint: add a number that goes down there, such as whether one is on its way: exists (e: eStep) :: inflight e\n", open}},
		{"start cold state", "start state", "", 1, []string{": measure finishes breaks after 0 steps (1 machine)\n     hint: Finishes is hot and no message that fits can be taken, " +
			"or a number is below 0; Finishes counts as hot in Idle too, until it is in a cold state: declare cold where nothing is owed\n", open}},
	} {
		f := filepath.Join(t.TempDir(), "measure.p")
		src := strings.Replace(string(text), c.old, c.with, 1)
		if strings.Contains(c.with, "measure =") { // a name like any other
			src = strings.Replace(src, "  var left: int;", "  var left: int; var measure: int;", 1)
		}
		write(t, f, src+"test done [main=Worker]: assert Finishes in { Worker };\n")
		out := pogo(t, c.code, append(vset("timeout=3s", "machines=1"), f)...)
		for _, w := range c.want {
			if !strings.Contains(out, w) {
				t.Errorf("%s: no %q in %s", c.with, w, out)
			}
		}
		if c.code == 0 && strings.Contains(out, "warning") {
			t.Errorf("%s: %s", c.with, out)
		}
		if c.bug == "" {
			pogo(t, 0, "check", "-x", f)
		} else if out := pogo(t, 1, "check", "-x", f); !strings.Contains(out, c.bug) {
			t.Errorf("%s: check: %s", c.with, out)
		}
	}
}

// TestCheckPureIntSet: a body-less pure giving a set[int] runs in check, as each subset of the check.pure-ints the init
// conditions allow.
func TestCheckPureIntSet(t *testing.T) {
	src := filepath.Join(t.TempDir(), "ids.p")
	if err := os.WriteFile(src, []byte(`
event eRun;
pure ids(): set[int];
init-condition forall (i: int) :: i in ids() == (0 <= i && i < 2);
machine Node { start state S { } }
machine Main {
    start state Run {
        entry { new Node(); send this, eRun; }
        on eRun do { assert 0 in ids() && 1 in ids() && !(2 in ids()) && !(3 in ids()); }
    }
}
test t [main=Main]: { Main, Node };
`), 0o600); err != nil {
		t.Fatal(err)
	}
	var out, errb strings.Builder
	if code := run(t.Context(), set([]string{"check", src}, "check.pure-ints=0..3", "check.schedules=20"), &out, &errb); code != 0 ||
		!strings.Contains(out.String(), "all 1 table of their values") {
		t.Fatalf("exit %d: %s%s", code, out.String(), errb.String())
	}
}

// TestCheckWideInts: check.pure-ints may be wide where nothing lists the ints, and says what does where something does.
func TestCheckWideInts(t *testing.T) {
	src := filepath.Join(t.TempDir(), "ports.p")
	const program = `event go; pure port(): int; init-condition port() == 8000;
machine Main { start state S { entry { send this, go; } on go do { assert port() == 8000; } } }
`
	for _, c := range []struct {
		more string
		code int
		want string
	}{
		{"", 0, "proven: every schedule explored to its end"},
		{"pure open(n: int): bool;\n", 1, "pure open takes an int, so check.pure-ints can have at most 64 ints, not 0..65535"},
	} {
		write(t, src, program+c.more)
		if out := pogo(t, c.code, set([]string{"check", "-x", src}, "check.pure-ints=0..65535")...); !strings.Contains(out, c.want) {
			t.Errorf("want %q: %s", c.want, out)
		}
	}
}

// TestCheckHeatInStep: a spec that cools in the middle of each step isn't hot for good, though each step ends hot; one
// that only turns warm is.
func TestCheckHeatInStep(t *testing.T) {
	for state, want := range map[string]int{"cold": 0, "": 1} {
		src := filepath.Join(t.TempDir(), "heat.p")
		if err := os.WriteFile(src, []byte(`event eHeat; event eCool; event eTick;
spec Live observes eHeat, eCool { start `+state+` state C { on eHeat goto H; ignore eCool; } hot state H { on eCool goto C; ignore eHeat; } }
machine Main { start state S { entry { announce eHeat; send this, eTick; } on eTick do { announce eCool; announce eHeat; send this, eTick; } } }
test t [main=Main]: assert Live in { Main };
`), 0o600); err != nil {
			t.Fatal(err)
		}
		for _, args := range [][]string{{"check", src}, {"check", "-x", src}} {
			var out, errb strings.Builder
			if code := run(t.Context(), set(args, "check.schedules=3", "check.max-steps=200"), &out, &errb); code != want ||
				want == 1 && !strings.Contains(out.String(), "liveness: Live ") {
				t.Errorf("%q, %v: exit %d: %s%s", state, args, code, out.String(), errb.String())
			}
		}
	}
}

// TestCheckPureInSpecEntry: a spec's start entry reading a body-less pure says why it can't and what to do instead.
func TestCheckPureInSpecEntry(t *testing.T) {
	src := filepath.Join(t.TempDir(), "spec.p")
	if err := os.WriteFile(src, []byte(`
event eGo;
pure limit(): int;
init-condition limit() == 0;
spec S observes eGo { var cap: int; start state Init { entry { cap = limit(); } ignore eGo; } }
machine Main { start state Run { } }
test t [main=Main]: assert S in { Main };
`), 0o600); err != nil {
		t.Fatal(err)
	}
	var out, errb strings.Builder
	if code := run(t.Context(), set([]string{"check", src}, "check.schedules=1"), &out, &errb); code != 1 ||
		!strings.Contains(out.String(), "a spec's start entry runs before main's: read it in a handler") {
		t.Fatalf("exit %d: %s%s", code, out.String(), errb.String())
	}
}

// TestVerifyMachineInKindSet: a proof states "every member of a set[Car] is a Car" with m: machine.
func TestVerifyMachineInKindSet(t *testing.T) {
	src := filepath.Join(t.TempDir(), "cars.p")
	if err := os.WriteFile(src, []byte(`
event eGo;
machine Car { start state S { ignore eGo; } }
machine Hall { var cars: set[Car]; start state S { on eGo do { var c: Car; foreach (c in cars) { send c, eGo; } } } }
init-condition forall (h: Hall) :: h.cars == default(set[Car]);
Lemma l { invariant cars_are_cars: forall (h: Hall, m: machine) :: m in h.cars ==> m is Car; }
Proof P { prove l; }
`), 0o600); err != nil {
		t.Fatal(err)
	}
	var out, errb strings.Builder
	if code := run(t.Context(), append(vset("strategy=proof"), src), &out, &errb); code != 0 ||
		!strings.Contains(out.String(), "ok   P: prove l_cars_are_cars") {
		t.Fatalf("exit %d: %s%s", code, out.String(), errb.String())
	}
}

// TestCheckPuresNoMachines: a test whose main creates no machines still lists its body-less pures' tables.
func TestCheckPuresNoMachines(t *testing.T) {
	src := filepath.Join(t.TempDir(), "none.p")
	if err := os.WriteFile(src, []byte(`
event eRun;
pure limit(): int;
init-condition limit() == 0;
machine Main { start state Run { entry { send this, eRun; } on eRun do { assert limit() == 0; } } }
test t [main=Main]: { Main };
`), 0o600); err != nil {
		t.Fatal(err)
	}
	var out, errb strings.Builder
	if code := run(t.Context(), set([]string{"check", src}, "check.schedules=5"), &out, &errb); code != 0 || !strings.Contains(out.String(), "all 1 table") {
		t.Fatalf("exit %d: %s%s", code, out.String(), errb.String())
	}
}

// variant is prog with old replaced by new, run with args then its path: the exit code and output it wants.
type variant struct {
	name, old, new string
	args           []string
	code           int
	want           string
}

// runVariants runs each variant of prog, a few at a time, in a temporary directory, where a bug's trace goes.
func runVariants(t *testing.T, prog string, vs []variant) {
	t.Helper()
	dir := t.TempDir()
	t.Chdir(dir)
	var g errgroup.Group
	g.SetLimit(4)
	for i, v := range vs {
		g.Go(func() error {
			src := filepath.Join(dir, strings.ReplaceAll(v.name, " ", "_")+".p")
			if err := os.WriteFile(src, []byte(strings.Replace(prog, v.old, v.new, 1)), 0o600); err != nil {
				return err
			}
			var out, errb strings.Builder
			args := slices.Concat(v.args, []string{"--set", fmt.Sprintf("output.dir=pogo-out/%d", i), src})
			if code := run(t.Context(), args, &out, &errb); code != v.code || !strings.Contains(out.String()+errb.String(), v.want) {
				t.Errorf("%s: exit %d: %s%s", v.name, code, out.String(), errb.String())
			}
			return nil
		})
	}
	if err := g.Wait(); err != nil {
		t.Fatal(err)
	}
}

// TestCheckPureWithBody: check evaluates a pure function with a body that code calls, as verify expands it, and
// fails when its value breaks an assertion; a body that quantifies stays verify-only.
func TestCheckPureWithBody(t *testing.T) {
	check, verify := []string{"check", "--set", "check.schedules=5"}, vset("strategy=proof")
	runVariants(t, `
type tSpa = (port: int, open: bool);
pure userSpa(): tSpa = (port = 22, open = false);
pure opens(s: tSpa, p: int): bool = s.open && s.port == p;
pure small(n: int): bool = forall (i: int) :: i < n ==> i < 10;
event eKnock: int;
machine Main {
    var spa: tSpa;
    start state Run {
        entry { spa = userSpa(); send this, eKnock, 22; }
        on eKnock do (p: int) { assert !opens(spa, p), "knocking opened the port"; }
    }
}
init-condition forall (m: Main) :: m.spa == userSpa();
Theorem T { invariant same: forall (m: Main) :: m.spa == userSpa(); }
Proof P { prove T; }
test t [main=Main]: { Main };
`, []variant{
		{"check", "", "", check, 0, "no bug"},
		{"verify", "", "", verify, 0, "ok   P: prove T_same"},
		{"opened", "open = false", "open = true", check, 1, "knocking opened the port"},
		{"quantified", "!opens(spa, p)", "small(p)", check, 1, "pure function small only runs in pogo verify: its body has a proof expression"},
	})
}

// TestCheckIsMachineKind: a spec tells two machine kinds' events apart with is; a state test stays proof-only.
func TestCheckIsMachineKind(t *testing.T) {
	check := []string{"check", "--set", "check.schedules=50"}
	runVariants(t, `
event eTick: (from: machine);
spec Watch observes eTick {
    var clocks: int;
    start state W {
        on eTick do (p: (from: machine)) {
            if (p.from is Clock) { clocks = clocks + 1; }
            assert clocks <= 1, "two clock ticks";
        }
    }
}
machine Clock { start state S { entry { send this, eTick, (from = this,); } ignore eTick; } }
machine Node { start state S { entry { send this, eTick, (from = this,); } ignore eTick; } }
machine Main { start state S { entry { new Clock(); new Node(); new Node(); } } }
test t [main=Main]: assert Watch in { Main, Clock, Node };
`, []variant{
		{"kind", "", "", check, 0, "no bug"},
		{"other kind", "p.from is Clock", "p.from is Node", check, 1, "two clock ticks"},
		{"state", "p.from is Clock", "p.from is S", check, exitProgram, "is on a state only goes in"},
	})
}

// TestVerifyPureModelValues: verify reports no explored trace of choose or foreach failing on a model's value of a
// body-less pure set, which the init conditions say is not empty.
func TestVerifyPureModelValues(t *testing.T) {
	dir, err := filepath.Abs(filepath.Join("..", "..", "testdata", "pogo", "repros"))
	if err != nil {
		t.Fatal(err)
	}
	t.Chdir(t.TempDir()) // a trace goes to ./pogo-out
	for _, name := range []string{"choose-pure-set.p", "foreach-pure-set.p"} {
		var out, errb strings.Builder
		run(t.Context(), append(vset("workers=2", "strategy=search", "machines=1", "depth=3", "initial=50", "search-timeout=5s"),
			filepath.Join(dir, name)), &out, &errb)
		if s := out.String(); strings.Contains(s, "explored: the interpreter takes these steps") ||
			!strings.Contains(s, "pure functions without a body") {
			t.Errorf("%s: %s%s", name, s, errb.String())
		}
	}
}

// TestDifferences: the examples of docs/differences work, as its pages say.
func TestDifferences(t *testing.T) {
	files, err := filepath.Glob("../../testdata/pogo/differences/*.p")
	if err != nil || len(files) == 0 {
		t.Fatal("no examples", err)
	}
	for _, f := range files {
		args := append(vset(), f)
		if filepath.Base(f) == "operand-order.p" { // an assert, no proof
			args = append(set([]string{"check"}, "check.schedules=10"), f)
		}
		var out, errb strings.Builder
		if code := run(t.Context(), args, &out, &errb); code != 0 {
			t.Errorf("%s: exit %d: %s%s", f, code, out.String(), errb.String())
		}
	}
}

// TestLintP: pogo lint on .p files prints P's warnings with the fix and exits 1; a clean program exits 0.
func TestLintP(t *testing.T) {
	dir := t.TempDir()
	bad, good := filepath.Join(dir, "bad.p"), filepath.Join(dir, "good.p")
	for f, src := range map[string]string{bad: "event eGo;\nmachine M { start state S { on eGo do { } } }\n", good: "machine M { start state S { } }\n"} {
		if err := os.WriteFile(f, []byte(src), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	var out, errb strings.Builder
	if code := run(t.Context(), []string{"lint", bad}, &out, &errb); code != 1 ||
		!strings.Contains(errb.String(), "nothing sends or raises eGo, so this handler never runs; send or raise eGo") {
		t.Errorf("bad: exit %d: %s%s", code, out.String(), errb.String())
	}
	errb.Reset()
	if code := run(t.Context(), []string{"lint", good}, &out, &errb); code != 0 {
		t.Errorf("good: exit %d: %s", code, errb.String())
	}
}

// TestExplainJSON: pogo explain --format json on the relay example decodes, with relay's two ways to its POST.
func TestExplainJSON(t *testing.T) {
	if testing.Short() {
		t.Skip("builds the example's dependencies")
	}
	t.Chdir("../../examples/relay")
	var out, errb strings.Builder
	if code := run(t.Context(), []string{"explain", "--format", "json"}, &out, &errb); code != 0 {
		t.Fatalf("exit %d: %s", code, errb.String())
	}
	var got struct{ Components []xComponent }
	if err := json.Unmarshal([]byte(out.String()), &got); err != nil {
		t.Fatal(err)
	}
	for _, c := range got.Components {
		for _, s := range c.Sites {
			if s.Call == "(*http.Client).Do POST" && len(s.Via) == 2 && s.Via[1].Guard != nil {
				return
			}
		}
	}
	t.Fatalf("relay's POST with two paths not found:\n%s", out.String())
}

// TestVerifyShiftElsewhere: a branch never taken that removes from a seq doesn't keep the rest of the step from a proof.
func TestVerifyShiftElsewhere(t *testing.T) {
	runVariants(t, `event e;
machine M {
    var n: int; var x: int; var o: int; var m: map[int, int]; var q: seq[int];
    start state S {
        entry { send this, e; }
        on e do {
            var k: int; var u: int;
            if (n == 0) {
                n = 1;
                m[x - 2] = -5; m[0] = 0;
                foreach (k in keys(m)) { u = u + k; }
                if (sizeof(q) > 1) { q -= (0); }
                if (u in m) { o = m[u]; }
                if (sizeof(q) > 0) { o = q[0]; }
            }
        }
    }
}
init-condition forall (a: M) :: a.n == 0 && 0 <= a.x && a.x <= 1 && a.o == 0 && a.m == default(map[int, int]) && a.q == default(seq[int]);
Theorem T {
    invariant first: forall (a: M) :: a.n == 0 ==> 0 <= a.x && a.x <= 1 && a.o == 0 && a.m == default(map[int, int]) && a.q == default(seq[int]);
    invariant sum: forall (a: M) :: a.n == 0 || a.n == 1 && a.o == SUM;
}
Proof P { prove T; }
`, []variant{
		{"true", "SUM", "-5", vset("workers=2", "strategy=proof", "timeout=5s"), 0, "\nverified:"},
		{"false", "SUM", "0", vset("workers=2", "strategy=proof", "timeout=2s"), 1, "T_sum"},
	})
}

// TestVerifyShortLoop: loops nested over an empty set verify at the default verify.unroll.
func TestVerifyShortLoop(t *testing.T) {
	runVariants(t, `event e;
machine M {
    var o: int; var s: set[int]; var m: map[int, int]; var q: seq[int];
    start state S {
        entry { send this, e; }
        on e do {
            var x: int; var y: int; var u: int;
            foreach (x in q) {
                foreach (y in s) { u = u + y; m[sizeof(m)] = u; }
                q += (0, 0);
            }
            if (u in m) { o = m[u]; }
            m = default(map[int, int]); q = default(seq[int]); q += (0, 0);
        }
    }
}
init-condition forall (a: M) :: a.o == 0 && a.s == default(set[int]) && a.m == default(map[int, int]) && a.q == default(seq[int]);
Theorem T {
    invariant none: forall (a: M) :: a.s == default(set[int]) && a.m == default(map[int, int]) && sizeof(a.q) <= 1;
    invariant zero: forall (a: M) :: a.o == 0;
}
Proof P { prove T; }
`, []variant{{"short", "", "", vset("workers=2", "strategy=proof", "timeout=5s"), 0, "\nverified:"}})
}
