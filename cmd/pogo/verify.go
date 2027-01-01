package main

import (
	"cmp"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"reflect"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/pogo-p/pogo/internal/config"
	"github.com/pogo-p/pogo/internal/memory"
	"github.com/pogo-p/pogo/internal/p"
)

func verify(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	fs := flags("verify", stderr)
	config.Flags(fs, true)
	fs.StringSliceP("proof", "p", nil, "check only these proof blocks (repeatable; verify.proofs)")
	// Tuning (timeouts, unrolling, workers, memory, the counterexample search) is config only: docs/config.md.
	dump := fs.String("dump", "", "write each query to this directory as an SMT-LIB script")
	fs.Bool("cores", false, "solve each proved obligation again for its unsat core: report premises a proof never used and steps that never run where the premises hold")
	fs.Bool("probe", false, "for each obligation left unproved, prove its step again with one candidate fact assumed at a time (a field non-null or of its kind, no null in a set, a state left, no keys but those an invariant names, an init condition) and name the ones that prove it")
	dev := fs.Bool("dev", false, "a development shortcut that finds what's missing fast: verify.timeout "+devTimeout.String()+
		" and a small counterexample search, over the config file but not --set. Not a final verdict: an obligation that is "+
		"true but slow shows as unknown, so run once without it when it's clean")
	fs.Bool("fail-fast", false, "stop at the first counterexample: what wasn't checked by then has no verdict, so run once without it at the end")
	config.Bind(fs, "verify.", "cores", "probe", "fail-fast")
	config.BindAs(fs, "verify.proofs", "proof") // --dump is a flag only (config.Verify)
	if err := fs.Parse(args); err != nil {
		return parseExit(fs, err, args, stderr)
	}
	cfg, prog, err := loadProgram(fs, stderr)
	if err != nil {
		fail(stderr, err)
		return exitOf(err)
	}
	if *dev {
		devLimits(cfg)
	}
	o := verifyOptions(cfg)
	o.Dump = *dump
	memory.Limit(o.SearchMemory)
	start := time.Now()
	res, err := prog.Verify(ctx, o)
	if ctx.Err() != nil {
		fmt.Fprintln(stderr, "pogo: interrupted")
		return exitInterrupted
	}
	if err != nil {
		fail(stderr, err)
		return exitOf(err)
	}
	verifyReport(stdout, cfg.Output.Format, cfg.VerifyHash(o.Workers, o.SearchMemory, o.SolverMemory), res, time.Since(start), prog.Warnings)
	if !res.OK() {
		return exitFound
	}
	return 0
}

const devTimeout = 5 * time.Second

// devLimits shortens --dev's limits where --set didn't give them: while facts are missing, an unknown lacks a fact far
// more often than time.
func devLimits(cfg *config.Config) {
	v, given := &cfg.Verify, cfg.Given
	if !given("verify.timeout") {
		v.Timeout = devTimeout
	}
	if !given("verify.search-timeout") {
		v.SearchTimeout = 3 * time.Second
	}
	if !given("verify.depth") {
		v.Depth = 5
	}
	if !given("verify.explore") {
		v.Explore = 50000
	}
	if !given("verify.explore-timeout") {
		v.ExploreTimeout = 20 * time.Second
	}
	if !given("verify.machines") {
		v.Machines = min(v.Machines, 2)
	}
}

// unkeptWords says what u cost an obligation, and what may win it back.
func unkeptWords(u p.Unkept) string {
	why, fix := "wasn't shown to keep", ""
	switch {
	case u.Capped > 0:
		why, fix = "wasn't shown within verify.keep-timeout "+u.Capped.String()+" to keep", "; a longer verify.keep-timeout may prove it"
	case u.Verdict == p.Failed:
		why, fix = "doesn't keep", "; give the loop invariants of its own"
	}
	return fmt.Sprintf("the loop at %s %s %s, so it was proved without it%s", u.Loop, why, u.Invariant, fix)
}

// verifyOptions is cfg's verify settings, with the memory bounds left unset taken from the memory available.
func verifyOptions(cfg *config.Config) p.VerifyOptions {
	v := cfg.Verify
	o := p.VerifyOptions{Strategy: v.Strategy, Workers: cmp.Or(v.Workers, cfg.Check.Workers), Timeout: v.Timeout,
		Deterministic: v.Deterministic, KeepTimeout: v.KeepTimeout, SplitCases: v.SplitCases, Proofs: v.Proofs, Depth: v.Depth, Machines: v.Machines, Messages: v.Messages, SearchTimeout: v.SearchTimeout,
		Explore: v.Explore, ExploreTimeout: v.ExploreTimeout, Initial: v.Initial, Unroll: v.Unroll, UnrollBudget: v.UnrollBudget,
		Cores: v.Cores, Probe: v.Probe, FailFast: v.FailFast}
	avail := sync.OnceValue(memory.Available)
	o.SolverMemory = memory.Budget(v.SolverMemory, avail, 2)
	if v.SearchMemory != nil || v.Explore > 0 && v.Machines > 0 && v.Strategy.Searches() {
		o.SearchMemory = memory.Budget(v.SearchMemory, avail, 4)
	}
	return o
}

func verifyReport(w io.Writer, format, settings string, r *p.VerifyResult, took time.Duration, ws []p.Warning) {
	if format == formatJSON {
		type unkept struct { // p.Unkept
			Loop      string  `json:"loop"`
			Invariant string  `json:"invariant"`
			Verdict   string  `json:"verdict"`
			Capped    float64 `json:"keep_timeout,omitempty"` // seconds: a longer verify.keep-timeout may prove it
		}
		type failure struct {
			Step    string `json:"step"`
			What    string `json:"what"`
			At      string `json:"at"`
			Verdict string `json:"verdict"`
			Hint    string `json:"hint,omitempty"` // --probe: the facts that prove it
			// unknown as the solver rejected the query: its error
			Rejected string   `json:"rejected,omitempty"`
			Unkept   []unkept `json:"unkept,omitempty"`
		}
		type proof struct {
			Name     string    `json:"name"`
			Proved   []string  `json:"proved"`
			Checked  int       `json:"obligations"`
			Failures []failure `json:"failures"`
		}
		out := struct {
			OK        bool               `json:"ok"`
			Exhausted bool               `json:"exhausted"`         // not proved, but checked in every reachable state searched
			Stopped   bool               `json:"stopped,omitempty"` // at the first counterexample: --fail-fast
			Solver    string             `json:"solver"`
			Proofs    []proof            `json:"proofs"`
			Unproven  []string           `json:"unproven_premises"`
			Counter   []p.Counterexample `json:"counterexamples"`
			Search    p.Search           `json:"search"`
			Held      string             `json:"held,omitempty"` // why solvers waited for verify.solver-memory
			Warnings  []string           `json:"warnings,omitempty"`
			Unused    []string           `json:"unused,omitempty"`
			Vacuous   []string           `json:"never_runs,omitempty"`
			Lint      []loadWarning      `json:"lint,omitempty"`
			Seconds   float64            `json:"seconds"`
			Settings  string             `json:"settings"` // config.VerifyHash: runs compare when it matches
		}{OK: r.OK(), Exhausted: r.Exhausted, Stopped: r.Stopped, Solver: r.Solver, Unproven: r.Unproven, Counter: r.Counterexamples, Search: r.Search, Held: r.Held, Warnings: r.Warnings, Unused: r.Unused, Vacuous: r.Vacuous, Lint: lints(ws), Seconds: took.Seconds(), Settings: settings}
		for _, pr := range r.Results {
			j := proof{Name: pr.Name, Proved: pr.Proved, Checked: len(pr.Obligations), Failures: []failure{}}
			for _, f := range pr.Failures() {
				var us []unkept
				for _, u := range f.Unkept {
					us = append(us, unkept{u.Loop.String(), u.Invariant, string(u.Verdict), u.Capped.Seconds()})
				}
				j.Failures = append(j.Failures, failure{f.Step, f.What, f.At.String(), string(f.Verdict), f.Hint, f.Rejected, us})
			}
			out.Proofs = append(out.Proofs, j)
		}
		_ = json.NewEncoder(w).Encode(out)
		return
	}
	for _, pr := range r.Results {
		fails := pr.Failures()
		if pr.Unchecked() {
			fmt.Fprintf(w, "--   %s (%d obligations, not checked: verify.strategy=search)\n", pr.Name, len(pr.Obligations))
			continue
		}
		mark, cut, left := "ok  ", "", len(fails)
		fails = slices.DeleteFunc(fails, func(o p.Obligation) bool { return o.Verdict == p.Stopped })
		if left -= len(fails); left > 0 {
			mark, cut = "--  ", fmt.Sprintf(", %d not checked", left)
		}
		if len(fails) > 0 {
			mark = "FAIL"
		}
		fmt.Fprintf(w, "%s %s (%d obligations%s)\n", mark, pr.Name, len(pr.Obligations), cut)
		broken := map[string]bool{}
		for _, f := range fails {
			if name, _, _ := strings.Cut(f.What, ": "); f.Verdict == p.Refuted && strings.HasPrefix(name, "measure ") { // once for all its parts
				if !broken[name] {
					broken[name] = true
					fmt.Fprintf(w, "     %s (%s)\n", name, verdictWord(f))
				}
				continue
			}
			fmt.Fprintf(w, "     %s: %s: %s (%s)\n", f.At.String(), f.Step, f.What, verdictWord(f))
			if f.Hint != "" {
				fmt.Fprintf(w, "          hint: %s\n", f.Hint)
			}
			for _, u := range f.Unkept {
				fmt.Fprintf(w, "          after: %s\n", unkeptWords(u))
			}
		}
	}
	for _, n := range r.Unproven {
		fmt.Fprintf(w, "FAIL premise %s is used but no proof proves it\n", n)
	}
	searchReport(w, r)
	if r.Stopped {
		fmt.Fprintln(w, "stopped at the first counterexample (--fail-fast): there may be others")
	}
	if r.Held != "" {
		fmt.Fprintf(w, "note: %s (verify.solver-memory)\n", r.Held)
	}
	for _, wn := range r.Warnings {
		fmt.Fprintf(w, "warning: %s\n", wn)
	}
	for _, u := range r.Unused {
		fmt.Fprintf(w, "unused: %s\n", u)
	}
	for _, s := range r.Vacuous {
		fmt.Fprintf(w, "never runs: %s\n", s)
	}
	status := "verified"
	switch {
	case r.OK():
	case r.Exhausted:
		status = "not verified, but model-checked"
		fmt.Fprintf(w, "model-checked: what wasn't proved holds in %s; that is not a proof: larger worlds and other "+
			"initial states are unchecked\n", r.Search.Covered())
	default:
		status = "not verified"
	}
	fmt.Fprintf(w, "%s: %d obligations in %s (%s)\n", status, r.Checked(), took.Round(time.Millisecond), r.Solver)
}

func verdictWord(o p.Obligation) string {
	switch o.Verdict {
	case p.Unknown:
		if o.Rejected != "" {
			return "unknown: the solver rejected the query: " + o.Rejected
		}
		return "unknown: the solver gave up or timed out, most often for a missing fact; --probe names one"
	case p.Contradictory:
		return "contradictory: everything proved under them holds vacuously"
	case p.Refuted:
		return "refuted: a trace below breaks it, so its proof stopped"
	default:
		return "counterexample exists"
	}
}

// searchReport prints each counterexample as a trace, or what the search covered without finding one. A trace that
// breaks several rules is printed once.
func searchReport(w io.Writer, r *p.VerifyResult) {
	if r.Search.Machines == 0 {
		return
	}
	for n, c := range r.Counterexamples {
		first := slices.IndexFunc(r.Counterexamples[:n], func(o p.Counterexample) bool {
			return o.Induction == c.Induction && reflect.DeepEqual(o.Steps, c.Steps)
		})
		printed := first >= 0
		switch {
		case c.Induction != "":
			fmt.Fprintf(w, "NOT INDUCTIVE %s: %s breaks in %s from a state where the proof's invariants hold (%s)\n",
				c.At.String(), c.What, c.Induction, c.World())
		case c.Hot != "":
			fmt.Fprintf(w, "COUNTEREXAMPLE %s: %s ends in hot state %s after %s: nothing is left to do (%s)\n", c.At.String(), c.What, c.Hot, c.After(), c.World())
		default:
			fmt.Fprintf(w, "COUNTEREXAMPLE %s: %s breaks after %s (%s)\n", c.At.String(), c.What, c.After(), c.World())
		}
		for _, wl := range c.Witness {
			fmt.Fprintf(w, "     where %s\n", wl)
		}
		if c.Induction != "" {
			fmt.Fprintf(w, "     the state before may be unreachable: no trace from the initial states breaks it (%s)\n", r.Search.Traces())
		}
		if c.Hint != "" {
			fmt.Fprintf(w, "     hint: %s\n", c.Hint)
		}
		rule, _, _ := strings.Cut(c.What, " ")
		if rule != "invariant" && rule != "measure" {
			rule = ""
		}
		switch {
		case c.Hot != "":
			fmt.Fprintln(w, "     explored: the interpreter takes these steps, and no machine has another to take")
		case c.Explicit && rule != "":
			fmt.Fprintf(w, "     explored: the interpreter takes these steps, and the %s fails in the last state\n", rule)
		case c.Explicit:
			fmt.Fprintln(w, "     explored: the interpreter takes these steps, and the last one fails")
		case c.Abstract:
			fmt.Fprintln(w, "     a step ran a loop as its invariants say: the trace may not be reachable")
		case c.Broken && rule != "":
			fmt.Fprintf(w, "     replayed: the interpreter runs these steps to the same states, and the %s fails in the last\n", rule)
		case c.Broken:
			fmt.Fprintln(w, "     replayed: the interpreter runs these steps to the same states, and the last one fails")
		case c.Replayed && c.Unbroken != "":
			fmt.Fprintf(w, "     replayed: the interpreter runs these steps to the same states; %s\n", c.Unbroken)
		case c.Replayed:
			fmt.Fprintln(w, "     replayed: the interpreter runs these steps to the same states")
		case printed && r.Counterexamples[first].Unplayed == c.Unplayed: // said above
		default:
			fmt.Fprintf(w, "     NOT REPLAYED, the trace may be wrong: %s\n", c.Unplayed)
		}
		if printed {
			fmt.Fprintf(w, "     the same steps as for %s above\n", r.Counterexamples[first].At.String())
			continue
		}
		for i, st := range c.Steps {
			head := "initial"
			if c.Induction != "" {
				head = "before"
			}
			if i > 0 {
				head = fmt.Sprintf("%d. %s", i, st.Action)
			}
			fmt.Fprintf(w, "     %s\n", head)
			for _, l := range st.State {
				fmt.Fprintf(w, "          %s\n", l)
			}
			for _, l := range st.Sends {
				fmt.Fprintf(w, "          sends %s\n", l)
			}
			for _, l := range st.InFlight {
				fmt.Fprintf(w, "          in flight: %s\n", l)
			}
		}
	}
	steps, from := r.Search.Inductive()
	if r.Search.Nothing() {
		fmt.Fprintf(w, "FAIL search checked nothing: %s\n", r.Search.Uninhabited())
	} else if len(r.Search.Untraced) > 0 {
		found := "" // with the solver giving up somewhere, there may be one it didn't find
		if len(r.Search.Unknown) > 0 {
			found = " found"
		}
		fmt.Fprintf(w, "no counterexample%s for %s: no trace from the initial states (%s)", found,
			strings.Join(r.Search.Untraced, ", "), r.Search.Traces())
		if r.Search.Induction > 0 {
			fmt.Fprintf(w, ", and none of %s breaks the induction from a state of %s", steps, from)
		}
		fmt.Fprintln(w)
	}
	if len(r.Search.Unstarted) > 0 {
		fmt.Fprintf(w, "induction not searched at %s: the invariants hold in no state of %s it runs from\n",
			strings.Join(r.Search.Unstarted, "; "), from)
	}
	if len(r.Search.Unknown) > 0 {
		fmt.Fprintf(w, "search incomplete: the solver gave up at %s\n", strings.Join(r.Search.Unknown, "; "))
	}
	if len(r.Search.Unexplored) > 0 {
		fmt.Fprintf(w, "explicit search stopped: %s\n", strings.Join(r.Search.Unexplored, "; "))
	}
	if len(r.Search.Reduced) > 0 {
		fmt.Fprintf(w, "symmetry: one state per renaming of machines of a kind in %s (states per state up to renaming, by a probe)\n",
			strings.Join(r.Search.Reduced, "; "))
	}
}
