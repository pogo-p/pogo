// Command pogo checks P programs: every test (or the default Main test) over many random schedules, and proves
// their invariants with an SMT solver.
package main

import (
	"context"
	_ "embed"
	"encoding/json"
	"errors"
	"fmt"
	"hash/crc32"
	"io"
	"io/fs"
	"math"
	"os"
	"os/signal"
	"path/filepath"
	"regexp"
	"runtime/debug"
	"slices"
	"strings"
	"time"

	"github.com/spf13/pflag"

	"github.com/pogo-p/pogo/internal/config"
	"github.com/pogo-p/pogo/internal/lifecycle/gen"
	"github.com/pogo-p/pogo/internal/memory"
	"github.com/pogo-p/pogo/internal/model"
	"github.com/pogo-p/pogo/internal/p"
	"github.com/pogo-p/pogo/internal/pload"
	"github.com/pogo-p/pogo/internal/smt"
	"github.com/pogo-p/pogo/internal/term"
)

const usage = `usage: pogo <command> [flags] [args]

commands:
  check   run every selected test over random schedules; exit 1 on a bug
  verify  (experimental) prove the invariants for every reachable state with the SMT solver; exit 1 if one isn't proved
  lint    find mistakes in P files, or in Go packages (experimental; default ./...); exit 1 on a finding
  explain (experimental) what the Go code alone says: components, calls leaving the process, their ctx, failures
  gen     (experimental) check that each func main's process stops, and write the P model of it to p/; exit 1 on a bug
  skill   print instructions that teach an AI assistant to use pogo: modeling, check, verify, lint, gen
  lsp     the language server, which an editor starts: errors while you type, definitions, completion
  version print pogo's version and the cvc5 it runs (bundled, else on PATH); --licenses prints third-party licences
`

var version = "dev"

// licences is the licence texts of the Go modules in the binary; `mise run dev-licenses` writes them.
//
//go:embed licenses.txt
var licences string

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	context.AfterFunc(ctx, stop) // after the first Ctrl-C, a second one kills the process
	endProfile := profile(os.Stderr)
	code := run(ctx, os.Args[1:], os.Stdout, os.Stderr)
	endProfile()
	stop()
	os.Exit(code)
}

// The exit codes, as docs/config.md lists them.
const (
	exitFound       = 1 // a bug, a rule that isn't proved, a warning of lint's
	exitUsage       = 2 // wrong flags or settings, or files that can't be read
	exitProgram     = 3 // the P program has an error, or uses what the command doesn't support
	exitInternal    = 4 // pogo's own mistake
	exitInterrupted = 130
)

// exitOf is the exit code for an error that ends the command.
func exitOf(err error) int {
	at, ok := errors.AsType[*p.Error](err)
	switch {
	case !ok:
		return exitUsage
	case at.Internal:
		return exitInternal
	}
	return exitProgram
}

func run(ctx context.Context, args []string, stdout, stderr io.Writer) (code int) {
	raw := stdout // for lsp, whose reader is an editor
	// paths, names and messages may come from a hostile checkout: no output reaches the terminal raw
	stdout, stderr = term.Writer(stdout), term.Writer(stderr)
	defer func() {
		if rec := recover(); rec != nil {
			fmt.Fprintf(stderr, "pogo: internal error, please report it: %v\n%s", rec, debug.Stack())
			code = exitInternal
		}
	}()
	if len(args) == 0 {
		fmt.Fprint(stderr, usage)
		return exitUsage
	}
	switch args[0] {
	case "check":
		return check(ctx, args[1:], stdout, stderr)
	case "verify":
		return verify(ctx, args[1:], stdout, stderr)
	case "lint":
		return lintCmd(ctx, args[1:], stdout, stderr)
	case "explain":
		return explainCmd(args[1:], stdout, stderr)
	case "gen":
		return genCmd(ctx, args[1:], stdout, stderr)
	case "skill":
		return skillCmd(args[1:], stdout, stderr)
	case "lsp":
		return lspCmd(ctx, args[1:], os.Stdin, raw, stderr)
	case "version", "--version":
		return versionCmd(ctx, args[1:], stdout, stderr)
	case "help", "-h", "--help":
		if len(args) > 1 && args[1] != "help" && !strings.HasPrefix(args[1], "-") {
			return run(ctx, []string{args[1], "--help"}, raw, stderr)
		}
		fmt.Fprint(stdout, usage)
		return 0
	}
	fmt.Fprintf(stderr, "pogo: unknown command %q\n%s", args[0], usage)
	return exitUsage
}

// fail prints err as pogo's error line, with the lines of P code it is about.
func fail(w io.Writer, err error) { fmt.Fprintln(w, "pogo:", p.Shown(err)) }

// parseExit reports a flag error and returns the exit code: 0 for --help.
func parseExit(fs *pflag.FlagSet, err error, args []string, stderr io.Writer) int {
	if errors.Is(err, pflag.ErrHelp) {
		return 0
	}
	fail(stderr, err)
	for _, a := range args {
		if !strings.HasPrefix(a, "-") {
			continue
		}
		name, _, _ := strings.Cut(strings.TrimLeft(a, "-"), "=")
		if key := fs.Name() + "." + name; fs.Lookup(name) == nil && config.IsKey(key) {
			fmt.Fprintf(stderr, "pogo: %s is a setting, not a flag: set %s in .pogo.yml (docs/config.md), or as a last resort --set %s=...\n", a, key, key)
			break
		}
		if !strings.HasPrefix(a, "--") && len(name) > 1 && fs.Lookup(name) != nil {
			fmt.Fprintf(stderr, "pogo: long flags take two dashes: --%s\n", name)
			break
		}
	}
	return exitUsage
}

const checkUsage = `usage: pogo check [flags] [.p files or directories]

Runs each test of a P program, and looks for an order of events that breaks it. Without files it takes those of .pogo.yml, else those in the
working directory and below.

  pogo check model       1,000 random orders of each test, which can miss a bug
  pogo check -x model    every order: finds the bug, or proves that there is none

One machine more can take a search from a second to hours. To give up on a test after a while: -x --set check.timeout=30s.

Exits 0 without a bug, 1 with one: it prints the steps to the first, and writes those of each to pogo-out/. 2 or 3: it couldn't run.
From a bug to its fix: pogo skill check.
`

// flags is a command's flag set: GNU style, --name and its -x short form.
func flags(cmd string, stderr io.Writer) *pflag.FlagSet {
	fs := pflag.NewFlagSet(cmd, pflag.ContinueOnError)
	fs.SetOutput(stderr)
	fs.Usage = func() {
		fmt.Fprintf(stderr, "usage: pogo %s [flags] [args]\n\nflags:\n%s", cmd, fs.FlagUsages())
	}
	return fs
}

// versionCmd prints pogo's version and the cvc5 it runs, or with --licenses the licences of all it contains.
func versionCmd(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	fs := flags("version", stderr)
	showLicences := fs.Bool("licenses", false, "print the licences of the Go modules in pogo and of the bundled cvc5")
	if err := fs.Parse(args); err != nil {
		return parseExit(fs, err, args, stderr)
	}
	if *showLicences {
		fmt.Fprint(stdout, licences, smt.Licenses())
		return 0
	}
	fmt.Fprintln(stdout, "pogo", version)
	bin, from, err := smt.Find()
	if err != nil {
		fail(stderr, err)
		return 1
	}
	s, err := smt.Start(ctx, bin)
	if err != nil {
		fail(stderr, err)
		return 1
	}
	fmt.Fprintf(stdout, "%s %s (%s: %s)\n", s.Name, s.Version, from, bin)
	_ = s.Close()
	return 0
}

func check(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	if os.Getenv("GOGC") == "" { // a small live heap churned fast: 400 cuts Raft's CPU time ~28% vs 100
		debug.SetGCPercent(400)
	}
	fs := flags("check", stderr)
	fs.Usage = func() { fmt.Fprintf(stderr, "%s\nflags:\n%s", checkUsage, fs.FlagUsages()) }
	config.Flags(fs, true)
	tests := fs.StringP("tests", "t", "", "regexp: run only tests whose name matches")
	list := fs.BoolP("list", "l", false, "list the tests and exit")
	// Tuning (schedules, max-steps, workers, schedulers, bounds) is config only: docs/config.md.
	fs.Uint64("seed", 0, "first schedule's seed: a bug's seed replays it")
	fs.BoolP("exhaustive", "x", false, "try every order of events instead of random ones, up to check.max-steps")
	fs.Bool("coverage", false, "report the states each machine entered and the handlers it ran")
	fs.String("expect-bug", "", "regexp: these tests must find a bug, such as those of the code before its fix; one that finds none fails")
	config.Bind(fs, "check.", "seed", "exhaustive", "coverage", "expect-bug")
	if err := fs.Parse(args); err != nil {
		return parseExit(fs, err, args, stderr)
	}

	cfg, parts, err := loadParts(fs, stderr)
	if err != nil {
		fail(stderr, err)
		return exitOf(err)
	}
	var match *regexp.Regexp
	if *tests != "" {
		if match, err = regexp.Compile(*tests); err != nil {
			fail(stderr, fmt.Errorf("--tests: %w", err))
			return exitUsage
		}
	}
	expect := regexp.MustCompile(cfg.Check.ExpectBug) // validated on load
	for _, pt := range parts {
		if missing := pt.Prog.Unimplemented(); len(missing) > 0 && !*list {
			fmt.Fprintf(stderr, "pogo: check can't run foreign functions, give them a body in P: %s\n", strings.Join(missing, ", "))
			return exitProgram
		}
	}
	code := 0
	ran, all := 0, 0
	var most uint64 // an exhaustive search's memory; 0: any
	if cfg.Check.Exhaustive {
		most = memory.Budget(cfg.Check.SearchMemory, memory.Available, 2)
		memory.Limit(most)
		if os.Getenv("GOGC") == "" { // its live heap grows with the states: 400 takes 1.5 times 200's memory to save 5% time
			debug.SetGCPercent(200)
		}
	}
	settings := cfg.CheckHash(most)
	traces := map[string]bool{} // trace names written, lower case
	found := model.NewOutcome(cfg.Check.Exhaustive)
	shown := false   // whether a bug's steps are
	matched := false // whether a test is one of check.expect-bug
	for pt, err := range model.Checks(parts) {
		if err != nil { // a test's assume
			fail(stderr, err)
			return exitProgram
		}
		t, name, short := pt.Test, pt.TestName(), pt.ShortName()
		if *list {
			fmt.Fprintln(stdout, name)
			continue
		}
		all++
		names := []string{t.Name, name, short}
		expected := cfg.Check.ExpectBug != "" && slices.ContainsFunc(names, expect.MatchString)
		matched = matched || expected
		if !cfg.Selected(names...) || match != nil && !slices.ContainsFunc(names, match.MatchString) {
			found.All = false
			continue
		}
		ran++
		o := cfg.Options(names...)
		o.SearchMemory = most / 3 * 2 // of live heap: the rest is room for the GC, else it runs all the time
		o.Activity = true
		start := time.Now()
		r := pt.Prog.Check(ctx, t, o)
		if r.Test = short; cfg.Output.Format == formatJSON {
			r.Test = name
		}
		met := expected && broken(r.Bug)
		if !met {
			found.Add(pt, r)
		}
		trace, story := "", gen.Story{}
		switch {
		case met:
		case r.Bug != nil:
			code = max(code, exitFound)
			if r.Bug.Internal {
				code = exitInternal
			}
			story = pt.Story(r.Bug)
			if trace, err = writeTrace(cfg, r, story.TraceHead(), traces); err != nil {
				fail(stderr, fmt.Errorf("writing trace: %w", err))
			}
		case expected || r.Unchecked():
			code = max(code, exitFound)
		}
		report(stdout, cfg, settings, r, time.Since(start), trace, pt.Prog, expected)
		if cfg.Output.Format != formatJSON {
			story.WriteEnd(stdout)
			if r.Bug != nil && !met && story.What == "" && !shown { // the next ones are often the same bug
				shown = true
				writeSteps(stdout, r.Bug)
			}
		}
		if ctx.Err() != nil {
			fmt.Fprintln(stderr, "pogo: interrupted")
			return exitInterrupted
		}
	}
	if *list {
		return 0
	}
	switch {
	case all == 0:
		fmt.Fprintln(stderr, "pogo: nothing to check: the program has no test declaration and no machine Main")
		return exitUsage
	case ran == 0:
		fmt.Fprintf(stderr, "pogo: none of the program's tests is selected (%d); --list names them\n", all)
		return exitUsage
	}
	if cfg.Check.ExpectBug != "" && !matched {
		fmt.Fprintf(stderr, "pogo: no test has a name that matches check.expect-bug, %s; --list names them\n", cfg.Check.ExpectBug)
	}
	if cfg.Output.Format == formatJSON { // each test's line has it all
		return code
	}
	if parts[0].Name != "" {
		fmt.Fprintf(stdout, "the whole process: %s\n", found.Verdict(parts))
	}
	if slices.ContainsFunc(parts, func(pt model.Part) bool { return len(pt.Prog.Proofs.Invariants) > 0 }) {
		fmt.Fprintln(stdout, "note: the program's invariants aren't checked here: pogo verify proves them")
	}
	if code == 0 && !cfg.Check.Exhaustive {
		fmt.Fprintln(stdout, "note: random schedules can miss a bug: pogo check -x tries every one")
	}
	return code
}

// loadWarning is a load warning in --format json; hint is the edit that fixes it, when known, for a loop to apply.
type loadWarning struct {
	At      string `json:"at"`
	Warning string `json:"warning"`
	Hint    string `json:"hint,omitempty"`
}

func lints(ws []p.Warning) []loadWarning {
	var out []loadWarning
	for _, w := range ws {
		out = append(out, loadWarning{w.Pos.String(), w.Msg, w.Hint})
	}
	return out
}

// loadProgram builds the config, fs's flags over it, and loads the .p files named by the arguments or the config.
func loadProgram(fs *pflag.FlagSet, stderr io.Writer) (*config.Config, *p.Program, error) {
	cfg, parts, err := loadParts(fs, stderr)
	switch {
	case err != nil:
		return cfg, nil, err
	case len(parts) > 1:
		return cfg, nil, errors.New("these files are parts of one model: name the directory of one")
	}
	return cfg, parts[0].Prog, nil
}

// loadParts is loadProgram for what may be a model in parts.
func loadParts(fs *pflag.FlagSet, stderr io.Writer) (*config.Config, []model.Part, error) {
	cfg, err := config.Load(".", fs)
	if err != nil {
		return nil, nil, err
	}
	paths := cfg.Paths()
	if fs.NArg() > 0 {
		paths = fs.Args()
	}
	files, err := pload.Files(paths, cfg.Exclude())
	if err != nil {
		return nil, nil, err
	}
	parts, err := model.Read(files, stderr)
	return cfg, parts, err
}

const formatJSON = "json" // of output.format

// broken reports whether b is the program's own bug, not a test that couldn't run.
func broken(b *p.Bug) bool { return b != nil && !b.Internal && !b.Unbegun }

func report(w io.Writer, cfg *config.Config, settings string, r p.Result, took time.Duration, trace string, prog *p.Program, expected bool) {
	full := cfg.Check.Coverage
	if cfg.Output.Format == formatJSON {
		if !full {
			r.Activity, r.Receives = nil, nil
		}
		type bug struct {
			Seed *uint64 `json:"seed,omitempty"` // random search only
			Msg  string  `json:"msg"`
		}
		var b, own *bug
		if r.Bug != nil {
			b = &bug{Msg: r.Bug.Msg}
			if !r.Exhaustive {
				b.Seed = &r.Bug.Seed
			}
			if r.Bug.Internal {
				b, own = nil, b
			}
		}
		_ = json.NewEncoder(w).Encode(struct {
			Test       string              `json:"test"`
			Schedules  int                 `json:"schedules"`
			Bug        *bug                `json:"bug,omitempty"`
			Expected   bool                `json:"bugExpected,omitempty"`   // check.expect-bug
			Internal   *bug                `json:"internalError,omitempty"` // pogo failed, not the program
			Coverage   []p.Coverage        `json:"coverage,omitempty"`
			Exhaustive bool                `json:"exhaustive,omitempty"`
			Scheduler  string              `json:"scheduler,omitempty"`
			TimedOut   bool                `json:"timedOut,omitempty"`
			Unchecked  bool                `json:"unchecked,omitempty"`
			Activity   []p.Activity        `json:"activity,omitempty"`
			Receives   []p.ReceiveActivity `json:"receives,omitempty"`
			States     int                 `json:"states,omitempty"`
			Cut        int                 `json:"cut,omitempty"`
			Complete   bool                `json:"complete,omitempty"`
			Proven     bool                `json:"proven,omitempty"`
			Skipped    int                 `json:"skippedInvariants,omitempty"`
			Reduced    bool                `json:"reduced,omitempty"`
			OutOfMem   bool                `json:"outOfMemory,omitempty"`
			Growth     []growth            `json:"growth,omitempty"`
			Pures      *p.PureWorlds       `json:"pures,omitempty"`
			Seconds    float64             `json:"seconds"`
			Trace      string              `json:"traceFile,omitempty"`
			Lint       []loadWarning       `json:"lint,omitempty"`
			Settings   string              `json:"settings"` // config.CheckHash: runs compare when it matches
		}{r.Test, r.Schedules, b, expected, own, r.Coverage, r.Exhaustive, r.Scheduler.String(), r.TimedOut, r.Unchecked(), r.Activity, r.Receives, r.States, r.Cut, r.Complete, r.Proven(), len(prog.Proofs.Invariants), r.Reduced, r.OutOfMemory, growths(r.Growth), r.Pures, took.Seconds(), trace, lints(prog.Warnings), settings})
		return
	}
	took = took.Round(time.Millisecond)
	switch {
	case r.Unchecked():
		fmt.Fprintf(w, "FAIL %s: stopped before one schedule ended, so nothing was checked (%s)\n", r.Test, took)
	case expected && r.Bug == nil:
		hint := "pogo check -x tries every order"
		if r.Exhaustive {
			hint = coverage(r)
		}
		fmt.Fprintf(w, "FAIL %s: expected a bug, but there is none in %d schedules (%s); %s\n", r.Test, r.Schedules, took, hint)
	case expected && broken(r.Bug):
		fmt.Fprintf(w, "ok   %s: finds a bug, as expected: %s (%s)\n", r.Test, r.Bug.Msg, took)
	case r.Bug != nil:
		mark, whose := "BUG ", ""
		if r.Bug.Internal {
			mark, whose = "FAIL", "pogo failed, not your program; please report it: "
		}
		fmt.Fprintf(w, "%s %s: %s%s\n     %s after %d schedules", mark, r.Test, whose, r.Bug.Msg, schedule(r), r.Schedules)
		if r.Exhaustive {
			fmt.Fprintf(w, ", %d states", r.States)
		}
		wd, _ := os.Getwd()
		fmt.Fprintf(w, " (%s); trace: %s\n", took, relTo(wd, trace))
	case r.Exhaustive:
		fmt.Fprintf(w, "ok   %s: no bug in %d states, %d schedules (%s); %s\n", r.Test, r.States, r.Schedules, took,
			coverage(r))
	case r.TimedOut:
		fmt.Fprintf(w, "ok   %s: %d schedules, no bug, then the timeout (%s)\n", r.Test, r.Schedules, took)
	default:
		fmt.Fprintf(w, "ok   %s: %d schedules, no bug (%s)\n", r.Test, r.Schedules, took)
	}
	if r.Bug == nil && len(r.Growth) > 0 {
		grows(w, r.Growth)
	}
	if r.Pures != nil {
		fmt.Fprintf(w, "     %s\n", r.Pures)
	}
	for _, c := range r.Coverage {
		fmt.Fprintf(w, "     scenario %s: satisfied in %d of %d schedules\n", c.Scenario, c.Satisfied, r.Schedules)
	}
	if full {
		activity(w, r.Activity, r.Receives)
	} else if r.Bug == nil {
		entered(w, r)
	}
}

// maxMissed is how many states no schedule entered a check names without --coverage.
const maxMissed = 5

// entered says how much of the machines' code a check without a bug ran, when that isn't all of it.
func entered(w io.Writer, r p.Result) {
	total := 0
	var missed []string
	for _, a := range r.Activity {
		if a.Spec {
			continue
		}
		for _, s := range a.States {
			if total++; s.Entered == 0 {
				missed = append(missed, a.Machine+"."+s.State)
			}
		}
	}
	if len(missed) == 0 {
		return
	}
	fmt.Fprintf(w, "     entered %d of %d states of the machines", total-len(missed), total)
	switch {
	case !r.Complete:
		fmt.Fprintln(w, " (--coverage lists the others)")
	case len(missed) > maxMissed:
		fmt.Fprintf(w, "; no schedule enters %s and %d more (--coverage lists them)\n", strings.Join(missed[:maxMissed], ", "), len(missed)-maxMissed)
	default:
		fmt.Fprintf(w, "; no schedule enters %s\n", strings.Join(missed, ", "))
	}
}

// activity summarises activity coverage and lists what no schedule reached; global are global functions' receive
// cases.
func activity(w io.Writer, as []p.Activity, global []p.ReceiveActivity) {
	if as == nil {
		return
	}
	var states, entered, handlers, ran, cases, taken int
	var never []string
	recvs := func(rs []p.ReceiveActivity) {
		for _, r := range rs {
			cases++
			if r.Ran > 0 {
				taken++
			}
		}
	}
	recvs(global)
	for _, r := range global {
		if r.Ran == 0 {
			never = append(never, r.String())
		}
	}
	for _, a := range as {
		recvs(a.Receives)
		for _, s := range a.States {
			states, handlers = states+1, handlers+len(s.Handlers)
			if s.Entered > 0 {
				entered++
			}
			for _, h := range s.Handlers {
				if h.Ran > 0 {
					ran++
				}
			}
		}
		never = append(never, a.Unreached()...)
	}
	recv := ""
	if cases > 0 {
		recv = fmt.Sprintf(", %d of %d receive cases taken", taken, cases)
	}
	fmt.Fprintf(w, "     coverage: %d of %d states entered, %d of %d handlers run%s, in %d machine kinds\n", entered, states,
		ran, handlers, recv, len(as))
	for _, n := range never {
		fmt.Fprintf(w, "     never reached %s\n", n)
	}
}

// schedule names the search that found r's bug: its seed and scheduler flag, or the exhaustive search.
func schedule(r p.Result) string {
	if r.Exhaustive {
		return "exhaustive search"
	}
	if f := r.Scheduler.String(); f != "" {
		return fmt.Sprintf("seed %d, %s", r.Bug.Seed, f)
	}
	return fmt.Sprintf("seed %d", r.Bug.Seed)
}

// growth is a p.Growth in JSON.
type growth struct {
	Machine    string  `json:"machine"`
	File       string  `json:"file"`
	Line       int     `json:"line"`
	Situations float64 `json:"situations"`
}

func growths(gs []p.Growth) []growth {
	var out []growth
	for _, g := range gs {
		out = append(out, growth{g.Machine, g.Pos.File, g.Pos.Line, math.Round(g.Situations*10) / 10})
	}
	return out
}

// maxGrowth is how many machine kinds a search that stopped early names.
const maxGrowth = 3

func grows(w io.Writer, gs []p.Growth) {
	var ls []string
	for _, g := range gs[:min(maxGrowth, len(gs))] {
		ls = append(ls, fmt.Sprintf("%s (%.0f, %s:%d)", g.Machine, g.Situations, filepath.Base(g.Pos.File), g.Pos.Line))
	}
	fmt.Fprintf(w, "     on random schedules the states differ most in the situations these machines are in: %s\n", strings.Join(ls, ", "))
}

// coverage says whether an exhaustive search that found no bug is a proof, and if not, what it left out.
func coverage(r p.Result) string {
	switch {
	case r.OutOfMemory:
		return "tested, not proven: stopped at the memory limit (check.search-memory) before the search finished"
	case !r.Complete:
		return "tested, not proven: stopped before the search finished"
	case r.Cut > 0:
		return fmt.Sprintf("tested, not proven: %d schedules cut at check.max-steps", r.Cut)
	case r.Pures != nil && r.Pures.Capped:
		return "tested, not proven: check.worlds left out some values of the pure functions without a body"
	case r.Reduced:
		return "tested, not proven: the model may leave out what breaks this rule"
	case r.Satisfied(p.PastLimits) > 0:
		return fmt.Sprintf("tested, not proven: %d schedules came to a limit of the model or something it can't tell (scenario %s)",
			r.Satisfied(p.PastLimits), p.PastLimits)
	}
	taking := ""
	if r.Satisfied(p.Assumed) > 0 {
		taking = ", if what the model's header lists comes to an end"
	}
	var but []string
	if r.Satisfied(p.SomeRounds) > 0 {
		but = append(but, "some loops go round only so many times or are taken to end, or a buffer holds less (the model's header lists them)")
	}
	if n := r.Satisfied(p.Guessed); n > 0 {
		but = append(but, fmt.Sprintf("%d of %d schedules rest on a guess (the test Possible is about those)", n, r.Schedules))
	}
	if but != nil {
		return "proven within limits: every schedule explored to its end, but " + strings.Join(but, ", and ") + taking
	}
	return "proven: every schedule explored to its end" + taking
}

// maxTold is how many of a bug's steps check prints.
const maxTold = 60

// writeSteps prints how b came about: its last steps and where they left the machines.
func writeSteps(w io.Writer, b *p.Bug) {
	steps := b.Trace[:max(0, len(b.Trace)-1)] // the last says the error again
	if cut := len(steps) - maxTold; cut > 0 {
		fmt.Fprintf(w, "       (%d steps before, see the trace)\n", cut)
		steps = steps[cut:]
	}
	for _, s := range steps {
		fmt.Fprintf(w, "       %s\n", term.Printable(s))
	}
	if len(b.State) > 0 {
		fmt.Fprintln(w, "     at the end:")
	}
	for _, s := range b.State {
		fmt.Fprintf(w, "       %s\n", term.Printable(s))
	}
}

// writeTrace saves the failing schedule's steps, after its story if there is one, under output.dir, in the config's directory.
func writeTrace(cfg *config.Config, r p.Result, story string, traces map[string]bool) (string, error) {
	body := fmt.Sprintf("test %s, %s\n%s\n\n%s%s\n", r.Test, schedule(r), r.Bug.Msg, story, strings.Join(r.Bug.Trace, "\n"))
	if len(r.Bug.State) > 0 {
		body += "\nat the end:\n" + strings.Join(r.Bug.State, "\n") + "\n"
	}
	return saveTrace(cfg, r.Test, body, traces)
}

// saveTrace writes the trace file of a test, and returns where.
func saveTrace(cfg *config.Config, test, body string, traces map[string]bool) (string, error) {
	name := filepath.Join(cfg.Output.Dir, traceFile(test, traces))
	_, err := os.Stat(filepath.Join(cfg.Dir, cfg.Output.Dir))
	if err := writeUnder(cfg.Dir, name, []byte(term.Printable(body)), 0o600); err != nil {
		return "", err
	}
	if errors.Is(err, fs.ErrNotExist) { // a folder of pogo's own: git leaves it out
		if err := writeUnder(cfg.Dir, filepath.Join(cfg.Output.Dir, ".gitignore"), []byte("*\n"), 0o600); err != nil {
			return "", err
		}
	}
	return filepath.Join(cfg.Dir, name), nil
}

// writeUnder writes body to dir/rel as a new file, so a symlink planted in a cloned repo can't redirect the write:
// through an os.Root (nothing outside dir), after removing whatever rel was (not another file inside it).
func writeUnder(dir, rel string, body []byte, perm fs.FileMode) error {
	root, err := os.OpenRoot(dir)
	if err != nil {
		return err
	}
	defer func() { _ = root.Close() }()
	if err := root.MkdirAll(filepath.Dir(rel), 0o750); err != nil {
		return err
	}
	if err := root.Remove(rel); err != nil && !errors.Is(err, fs.ErrNotExist) {
		return err
	}
	f, err := root.OpenFile(rel, os.O_WRONLY|os.O_CREATE|os.O_EXCL, perm)
	if err != nil {
		return err
	}
	if _, err := f.Write(body); err != nil {
		_ = f.Close()
		return err
	}
	return f.Close()
}

// traceFile names a test's trace: prefixed so it is never a Windows device name (CON, NUL), and suffixed with a hash
// when a trace already written this run differs only in case, which case-insensitive file systems would merge.
func traceFile(test string, traces map[string]bool) string {
	name, low := "trace-"+test, strings.ToLower(test)
	if traces[low] {
		name += fmt.Sprintf("-%08x", crc32.ChecksumIEEE([]byte(test)))
	}
	traces[low] = true
	return name + ".txt"
}
