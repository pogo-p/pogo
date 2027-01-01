package p_test

import (
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// TestVerifyFailFast: a counterexample that a run confirms ends it all, found by either search, in the handlers, an invariant or a
// spec's start. Nothing else does: no state before a step that breaks an invariant, and no proof.
func TestVerifyFailFast(t *testing.T) {
	const cube = `event eCube: (a: int, b: int, c: int);
machine A { start state S { on eCube do (p: (a: int, b: int, c: int)) {
  assert p.a <= 0 || p.b <= 0 || p.c <= 0 || p.a * p.a * p.a + p.b * p.b * p.b != p.c * p.c * p.c; } } }
invariant toA: forall (e: event, m: machine) :: inflight e && e targets m && e is eCube ==> m is A;
` // its assert takes the solver all the time there is
	const sends = `event eOne; event eTwo;
machine B { var one: bool; var n: int; start state S { entry { send this, eOne; send this, eTwo; }
  on eOne do { one = true; n = n + 1; } on eTwo do { assert OK; } } }
init-condition forall (x: B) :: !x.one && x.n == 0;
invariant toB: forall (e: event, m: machine) :: inflight e && e targets m && (e is eOne || e is eTwo) ==> m is B;
`
	quick := func(*p.VerifyOptions) {}
	unrolled := func(o *p.VerifyOptions) { o.Explore, o.Timeout = 0, time.Second }
	for _, c := range []struct {
		name, src, ok string
		set           func(*p.VerifyOptions)
		breaks        string // what the one trace breaks; "": it doesn't stop
	}{
		{"a step", cube + sends, "!one", quick, "assertion"},
		{"an invariant", cube + sends + "invariant few: forall (x: B) :: x.n < 1;", "true", quick, "invariant few"},
		{"a spec's start", cube + sends + "spec T observes eOne { start state S { entry { assert false; } ignore eOne; } }", "true", quick, "assertion"},
		{"search only", cube + sends, "!one", func(o *p.VerifyOptions) { o.Strategy = p.StrategySearch }, "assertion"},
		{"the proof first", sends, "!one", func(o *p.VerifyOptions) { o.Strategy, o.Timeout = p.StrategyProofFirst, time.Second }, "assertion"},
		{"unrolled, a step", sends, "!one", unrolled, "assertion"},
		{"unrolled, an invariant", sends + "invariant few: forall (x: B) :: x.n < 1;", "true", unrolled, "invariant few"},
		{"not inductive", sends + "invariant few: forall (x: B) :: x.n < 2;", "true", func(o *p.VerifyOptions) { o.Timeout = time.Second }, ""},
		{"proved", sends, "true", quick, ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			o := p.VerifyOptions{Workers: 4, Timeout: 5 * time.Minute, Depth: 5, Machines: 2, Messages: 1, SearchTimeout: 20 * time.Second,
				Explore: 20000, Unroll: 2, FailFast: true}
			c.set(&o)
			began := time.Now()
			res, err := program(t, strings.Replace(c.src, "OK", c.ok, 1)).Verify(t.Context(), o)
			if err != nil {
				t.Fatal(err)
			}
			if took := time.Since(began); took > 2*time.Minute {
				t.Errorf("it took %v", took)
			}
			cut := slices.ContainsFunc(res.Failures(), func(o p.Obligation) bool { return o.Verdict == p.Stopped })
			if c.breaks == "" {
				if res.Stopped || cut {
					t.Errorf("stopped: %+v", res.Counterexamples)
				}
				return
			}
			if !res.Stopped || res.OK() || len(res.Counterexamples) != 1 || res.Counterexamples[0].What != c.breaks || !res.Counterexamples[0].Broken {
				t.Errorf("stopped %v with %+v", res.Stopped, res.Counterexamples)
			}
			if cut && len(res.Unproven) > 0 || len(res.Search.Untraced) > 0 || res.Exhausted {
				t.Errorf("it says something of what wasn't checked: %v, %+v", res.Unproven, res.Search)
			}
		})
	}
}
