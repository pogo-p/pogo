package p_test

import (
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// TestVerifyHotEnds: a run that ends with a spec in a hot state fails verify, whatever is proved. It ends where no machine has a step:
// one that waits, defers what it has or halted has none, one with a null event always does.
func TestVerifyHotEnds(t *testing.T) {
	const src = `event eAsk; event eDone; event eNever;
pure srv(): Server; axiom srv() != default(Server); axiom forall (s: Server) :: s == srv();
machine Client { start state S { entry { send srv(), eAsk; } ignore eAsk, eDone, eNever; } }
machine Server { start state S { SERVER ignore eDone, eNever; } state T { ignore eAsk, eDone, eNever; } }
KIND Served observes eAsk, eDone {
  start state Idle { on eAsk goto Waiting; ignore eDone; }
  hot state Waiting { on eDone goto Idle; ignore eAsk; }
}
invariant toServer: forall (e: event, m: machine) :: inflight e && e targets m && e is eAsk ==> m is Server;
`
	type set = func(*p.VerifyOptions)
	for _, c := range []struct {
		name, server, kind string
		hot                bool   // a trace ends in Waiting
		warns              string // else what is said of it
		set                set
	}{
		{"never answers", "on eAsk do { }", "spec", true, "", nil},
		{"answers", "on eAsk do { announce eDone; }", "spec", false, "no run ends in one in the ", nil},
		{"answers once", "on eAsk do { announce eDone; goto T; }", "spec", true, "", nil}, // with two clients
		{"defers", "defer eAsk;", "spec", true, "", nil},
		{"defers, and takes null events", "defer eAsk; on null do { }", "spec", false, "no run ends in one in the ", nil},
		{"waits", "on eAsk do { receive { case eNever: { } } }", "spec", true, "", nil},
		{"waits before", "entry { receive { case eNever: { } } } ignore eAsk;", "spec", true, "", nil},
		{"halts", "on eAsk do { raise halt; }", "spec", true, "", nil},
		{"a scenario", "on eAsk do { }", "scenario", false, "", nil},
		{"proof first", "on eAsk do { }", "spec", true, "", func(o *p.VerifyOptions) { o.Strategy = p.StrategyProofFirst }},
		{"search only", "on eAsk do { }", "spec", true, "", func(o *p.VerifyOptions) { o.Strategy = p.StrategySearch }},
		{"first counterexample", "on eAsk do { }", "spec", true, "", func(o *p.VerifyOptions) { o.FailFast = true }},
		{"up to renaming", "on eAsk do { announce eDone; goto T; }", "spec", true, "", func(o *p.VerifyOptions) { o.Symmetry = p.SymmetryOn }},
		{"no search", "on eAsk do { }", "spec", false, "pogo check looks at that", func(o *p.VerifyOptions) { o.Strategy, o.Machines = p.StrategyProof, 0 }},
		{"no explicit search", "on eAsk do { }", "spec", false, "pogo check looks at that", func(o *p.VerifyOptions) { o.Explore = 0 }},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			o := p.VerifyOptions{Workers: 4, Timeout: 20 * time.Second, Depth: 3, Machines: 3, Messages: 1, SearchTimeout: 20 * time.Second, Explore: 20000, Unroll: 2}
			if c.set != nil {
				c.set(&o)
			}
			res, err := program(t, strings.NewReplacer("SERVER", c.server, "KIND", c.kind).Replace(src)).Verify(t.Context(), o)
			if err != nil {
				t.Fatal(err)
			}
			if o.Strategy != p.StrategySearch && !o.FailFast && len(res.Failures())+len(res.Unproven) > 0 {
				t.Errorf("not proved: %+v", res.Failures())
			}
			if res.Exhausted || res.Stopped != o.FailFast {
				t.Errorf("model-checked %v, stopped %v", res.Exhausted, res.Stopped)
			}
			var ends []p.Counterexample
			for _, x := range res.Counterexamples {
				if x.Hot != "" {
					ends = append(ends, x)
				}
			}
			if (len(ends) == 1) != c.hot || len(ends) != len(res.Counterexamples) || res.OK() == c.hot {
				t.Errorf("verified %v, traces %+v", res.OK(), res.Counterexamples)
			}
			for _, x := range ends {
				if x.What != "spec Served" || x.Hot != "Waiting" || !x.Broken || !slices.Contains(lastState(x), "Served Waiting") {
					t.Errorf("trace %+v", x)
				}
			}
			warned := ""
			for _, w := range res.Warnings {
				if strings.Contains(w, "no measure proves that spec Served leaves its hot states") {
					warned = w
				}
			}
			if (warned != "") != (c.warns != "") || !strings.Contains(warned, c.warns) {
				t.Errorf("warnings %q, want %q", res.Warnings, c.warns)
			}
		})
	}
}

// lastState is what c's steps say last of each machine and spec.
func lastState(c p.Counterexample) []string {
	last := map[string]string{}
	for _, s := range c.Steps {
		for _, l := range s.State {
			who, _, _ := strings.Cut(l, " ")
			last[who] = l
		}
	}
	var out []string
	for _, l := range last {
		out = append(out, l)
	}
	return out
}

// TestVerifyHotEndHint: where a kind of machine is missing in the run, the hint says how to have one, and that is enough.
func TestVerifyHotEndHint(t *testing.T) {
	const src = `event eDone;
machine Server { start state S { entry { announce eDone; } ignore eDone; } }
machine Other { start state S { ignore eDone; } }
spec Served observes eDone { start hot state Waiting { on eDone goto Idle; } state Idle { ignore eDone; } }
invariant few: forall (m: Server) :: m is S;
`
	o := p.VerifyOptions{Workers: 4, Timeout: 20 * time.Second, Depth: 2, Machines: 2, Messages: 1, SearchTimeout: 20 * time.Second, Explore: 20000}
	res, err := program(t, src).Verify(t.Context(), o)
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Counterexamples) != 1 {
		t.Fatalf("traces %+v", res.Counterexamples)
	}
	const cond = "init-condition exists (m: Server) :: m is Server;"
	if h := res.Counterexamples[0].Hint; h != "this run has no Server; if there always is one, say "+cond {
		t.Errorf("hint %q", h)
	}
	if res, err = program(t, src+cond).Verify(t.Context(), o); err != nil || !res.OK() {
		t.Errorf("with a Server (%v): %+v %+v", err, res.Failures(), res.Counterexamples)
	}
}
