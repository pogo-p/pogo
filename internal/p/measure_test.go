package p_test

import (
	"fmt"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// A worker with work left to do. MACHINE is the rest of its start state and its other states.
const worked = `event eBegin; event eStep; event eDone; event eTick;
pure worker(): Worker; axiom forall (w: Worker) :: w == worker();
machine Worker { var left: int; start state On { MACHINE }
  fun step() { left = left - 1; if (left == 0) announce eDone; else send this, eStep; }
}
spec Finishes observes eBegin, eDone {
  start COLDstate Idle { on eBegin goto Waiting; ignore eDone; }
  hot state Waiting { on eDone goto Idle; ignore eBegin; }
  hot state Late { on eDone goto Idle; ignore eBegin; } // a measure is about each hot state, not just one
}
invariant ran: !(Finishes is Late) && (Finishes is Waiting ==> started worker() && worker().left > 0);
invariant only: forall (e: event) :: inflight e ==> !(e is eBegin) && !(e is eDone);
measure finishes for Finishes: MEASURE;
test t [main=Worker]: assert Finishes in { Worker };
`

const (
	workedStart = "entry { left = 3; announce eBegin; send this, eStep; } "
	workedRight = workedStart + "on eStep do step; ignore eTick;"
	workedLeft  = "(worker().left) by (e: event) :: e is eStep"
)

// worker is the worker with cold "cold ", or "" where Idle is no cold state.
func worker(machine, measure, cold string) string {
	return strings.NewReplacer("MACHINE", machine, "MEASURE", measure, "COLD", cold).Replace(worked)
}

// unsettled says that res warns that nothing proves that spec Finishes cools.
func unsettled(res *p.VerifyResult) bool {
	return slices.ContainsFunc(res.Warnings, func(w string) bool {
		return strings.Contains(w, "no measure proves that spec Finishes leaves its hot states")
	})
}

// TestVerifyMeasure: a measure is proved of a worker that gets its work done, and not of one that may get stuck, whatever the way. None is
// proved where check finds a run that stays hot.
func TestVerifyMeasure(t *testing.T) {
	const left = workedLeft
	for _, c := range []struct {
		name, machine, measure string
		plain                  bool     // Idle is no cold state
		lacks                  []string // parts that aren't proved
		bug                    string   // what check says
	}{
		{"gets it done", workedRight, left, false, nil, ""},
		{"numbers of both types", workedRight,
			"(!started worker(), worker().left > 1, worker().left) by (e: event) :: !(e is eTick)", false, nil, ""},
		{"a later number goes up", workedRight, "(worker().left, worker().left == 1) by (e: event) :: e is eStep", false, nil, ""},
		{"the first goes up", workedRight, "(worker().left == 1, worker().left) by (e: event) :: e is eStep",
			false, []string{"the first number that changes goes down"}, ""},
		{"the second goes up as the first stays", workedRight, "(started worker(), worker().left == 1, worker().left) by (e: event) :: e is eStep",
			false, []string{"the first number that changes goes down"}, ""},
		{"begins again once done", workedStart + "on eStep do { left = left - 1; if (left == 0) { announce eDone; left = 3; announce eBegin; } send this, eStep; } ignore eTick;",
			left, false, nil, ""},
		{"by way of other states", "entry { left = 3; announce eBegin; send this, eStep; goto A; } on eStep do step; ignore eTick; } state A { entry { goto B; } on eStep do step; ignore eTick; } state B { on eStep do step; ignore eTick;",
			left, false, nil, ""},
		{"a loop that ends", "entry { var i: int; while (i < 2) { i = i + 1; } left = 3; announce eBegin; send this, eStep; } on eStep do step; ignore eTick;",
			left, false, nil, ""},
		{"stops sending", workedStart + "on eStep do { left = left - 1; if (left == 0) announce eDone; else if (left != 2) send this, eStep; } ignore eTick;",
			left, false, []string{"while Finishes is hot, a message that fits can be taken"}, "ended in hot state"},
		{"may do nothing", workedStart + "on eStep do { if ($) { left = left - 1; } if (left == 0) announce eDone; else send this, eStep; } ignore eTick;",
			left, false, []string{"taking a message that fits lowers a number"}, "loop forever"},
		{"goes up again", workedStart + "on eStep do { if (left == 1) { left = 4; } step(); } ignore eTick;",
			left, false, []string{"the first number that changes goes down"}, "loop forever"},
		{"below 0", workedRight, "(worker().left - 2) by (e: event) :: e is eStep",
			false, []string{"no number is below 0"}, ""},
		{"defers it", workedStart[:len(workedStart)-2] + "send this, eTick; } on eStep do step; on eTick goto Off; } state Off { defer eStep, eTick;",
			left, false, []string{"while Finishes is hot, a message that fits can be taken", "a message that fits can still be taken"}, "ended in hot state"},
		{"ignores it", workedStart[:len(workedStart)-2] + "send this, eTick; } on eStep do step; on eTick goto Off; } state Off { ignore eStep, eTick;",
			left, false, []string{"taking a message that fits lowers a number"}, "ended in hot state"},
		{"waits for another", workedStart[:len(workedStart)-2] + "receive { case eTick: { } } } on eStep do step; ignore eTick;",
			left, false, []string{"while Finishes is hot, a message that fits can be taken"}, "blocked in receive"},
		{"may halt", workedStart + "on eStep do { step(); if (left == 1) raise halt; } ignore eTick;",
			left, false, []string{"while Finishes is hot, a message that fits can be taken"}, "ended in hot state"},
		{"a loop that goes on", workedStart + "on eStep do { left = left - 1; while (left == 2) { } left = left + 1; step(); } ignore eTick;",
			left, false, []string{"this loop is over after "}, "infinite loop"},
		{"a function that calls itself for ever", workedStart + "on eStep do { deep(left); step(); } ignore eTick; } fun deep(n: int) { if (n > -1) { deep(n); } } state Off {",
			left, false, []string{"deep doesn't call itself deeper than the proof follows"}, "infinite loop"},
		{"entries that go round", "entry { left = 3; announce eBegin; send this, eStep; goto A; } } state A { entry { goto B; } on eStep do step; ignore eTick; } state B { entry { goto A; } on eStep do step; ignore eTick;",
			left, false, []string{"entries whose gotos go round lower a number"}, "infinite loop"},
		{"never cold", workedStart + "on eStep do { left = left - 1; if (left == 0) { announce eDone; left = 3; announce eBegin; } send this, eStep; } ignore eTick;",
			left, true, []string{"the first number that changes goes down"}, "loop forever"},
		{"hot on the way, never cold", "entry { left = 3; send this, eTick; } on eStep do step; on eTick do { announce eBegin; announce eDone; send this, eTick; }",
			left, true, []string{"a step through a hot state lowers a number, or a message that fits can be taken"}, ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			cold := "cold "
			if c.plain {
				cold = ""
			}
			prog := program(t, worker(c.machine, c.measure, cold))
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategyProof, Workers: 4, Timeout: 3 * time.Second, Unroll: 4})
			if err != nil {
				t.Fatal(err)
			}
			var got []string
			for _, ob := range res.Failures() {
				if part, ok := strings.CutPrefix(ob.What, "measure finishes: "); ok {
					got = append(got, part)
				}
			}
			for _, lack := range c.lacks {
				if !slices.ContainsFunc(got, func(s string) bool { return strings.HasPrefix(s, lack) }) {
					t.Errorf("proved: %s", lack)
				}
			}
			if c.plain && !slices.ContainsFunc(res.Failures(), func(o p.Obligation) bool {
				return o.Hint == "Finishes counts as hot in Idle too, until it is in a cold state: declare cold where nothing is owed"
			}) {
				t.Errorf("no hint at Idle: %+v", res.Failures())
			}
			if c.lacks == nil && (len(res.Failures()) > 0 || len(res.Warnings) > 0) {
				t.Errorf("not proved: %+v; warnings %q", res.Failures(), res.Warnings)
			}
			if unsettled(res) != (c.lacks != nil) {
				t.Errorf("warnings %q", res.Warnings)
			}
			bug := ""
			if r := prog.Check(t.Context(), prog.Tests[0], p.Options{Exhaustive: true, Workers: 2}); r.Bug != nil {
				bug = r.Bug.Msg
			}
			if !strings.Contains(bug, c.bug) || (bug == "") != (c.bug == "") {
				t.Errorf("check says %q, want %q", bug, c.bug)
			}
		})
	}
}

// TestVerifyMeasureSpecRound: a spec whose entries go round keeps the machine that told it from ever going on.
func TestVerifyMeasureSpecRound(t *testing.T) {
	src := strings.Replace(worker(workedRight, workedLeft, "cold "), "on eDone goto Idle; ignore eBegin; }",
		"on eDone goto A; ignore eBegin; } state A { entry { goto B; } } state B { entry { goto A; } }", 1)
	res, err := program(t, src).Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategyProof, Workers: 4, Timeout: 3 * time.Second})
	if err != nil {
		t.Fatal(err)
	}
	if !slices.ContainsFunc(res.Failures(), func(o p.Obligation) bool {
		return o.What == "measure finishes: the gotos of Finishes's entries come to an end"
	}) {
		t.Errorf("proved: %+v", res.Failures())
	}
}

// TestVerifyMeasureStarts: the start of a machine that is there from the first counts as a message that will be taken; of a kind that a new
// makes it doesn't, as the new may never run.
func TestVerifyMeasureStarts(t *testing.T) {
	const src = `event eDone;
machine Boss { start state S { entry { BOSS } } }
machine Worker { start state S { entry { announce eDone; } } }
spec Finishes observes eDone { start hot state Waiting { on eDone goto Idle; } cold state Idle { ignore eDone; } }
init-condition exists (w: Worker) :: w is Worker;
invariant only: forall (e: event) :: inflight e ==> !(e is eDone);
invariant next: Finishes is Waiting ==> exists (w: Worker) :: !started w;
measure finishes for Finishes: (0) by (e: event) :: exists (w: Worker) :: e targets w;
`
	for _, c := range []struct {
		boss   string
		proved bool
	}{{"", true}, {"if ($) new Worker();", false}} {
		res, err := program(t, strings.Replace(src, "BOSS", c.boss, 1)).Verify(t.Context(),
			p.VerifyOptions{Strategy: p.StrategyProof, Workers: 4, Timeout: 3 * time.Second})
		if err != nil {
			t.Fatal(err)
		}
		hinted := slices.ContainsFunc(res.Failures(), func(o p.Obligation) bool {
			return o.Hint == "the start of a machine that a new makes doesn't count: Worker"
		})
		if res.OK() != c.proved || hinted == c.proved {
			t.Errorf("%s: proved %v: %+v", c.boss, res.OK(), res.Failures())
		}
	}
}

// TestVerifyMeasureSearch: a run to a state that breaks a measure is a counterexample, and an open measure leaves nothing model-checked.
func TestVerifyMeasureSearch(t *testing.T) {
	for _, c := range []struct {
		name, machine, measure string
		trace                  string // the hint of its counterexample; "": none
	}{
		{"stuck", workedStart + "on eStep do { } ignore eTick;", workedLeft,
			"Finishes is hot and no message that fits can be taken, or a number is below 0"},
		{"may halt", workedStart + "on eStep do step; on eTick do { raise halt; }", "(worker().left > 1) by (e: event) :: e is eStep",
			"Finishes is hot and no message that fits can be taken; a message to a machine that may halt doesn't count: Worker"},
		{"defers it", "entry { left = 3; announce eBegin; send this, eStep; goto Off; } ignore eStep, eTick; } state Off { defer eStep; ignore eTick;",
			"(worker().left > 1) by (e: event) :: e is eStep", "Finishes is hot and no message that fits can be taken"},
		{"waits for another", "entry { left = 3; announce eBegin; send this, eStep; receive { case eTick: { } } } on eStep do step; ignore eTick;",
			"(worker().left > 1) by (e: event) :: e is eStep", "Finishes is hot and no message that fits can be taken"},
		{"a wrong measure", workedRight, "(0) by (e: event) :: e is eStep", ""},
		{"a wrong measure of one that takes it in a receive", "entry { left = 1; announce eBegin; send this, eStep; receive { case eStep: { step(); } } }",
			"(0) by (e: event) :: e is eStep", ""},
	} {
		for _, explore := range []int{0, 20000} {
			t.Run(fmt.Sprintf("%s, explore %d", c.name, explore), func(t *testing.T) {
				t.Parallel()
				res, err := program(t, worker(c.machine, c.measure, "cold ")+"init-condition worker().left == 0;").Verify(t.Context(), p.VerifyOptions{Workers: 4,
					Timeout: 3 * time.Second, Depth: 3, Machines: 1, Messages: 2, SearchTimeout: 10 * time.Second, Explore: explore, Unroll: 2})
				if err != nil {
					t.Fatal(err)
				}
				if res.OK() || res.Exhausted {
					t.Errorf("verified %v, model-checked %v", res.OK(), res.Exhausted)
				}
				if c.trace == "" && res.Search.Exhausted != (explore > 0) {
					t.Errorf("searched every state: %v; %+v", res.Search.Exhausted, res.Search)
				}
				i := slices.IndexFunc(res.Counterexamples, func(x p.Counterexample) bool { return x.What == "measure finishes" && x.Induction == "" })
				if (i >= 0) != (c.trace != "") || i >= 0 && (res.Counterexamples[i].Hint != c.trace || !res.Counterexamples[i].Broken) {
					t.Errorf("traces %+v", res.Counterexamples)
				}
			})
		}
	}
}

// TestVerifyMeasurePremises: a measure tells that a spec cools only where all that it is proved with is proved too.
func TestVerifyMeasurePremises(t *testing.T) {
	src := worker(workedRight, workedLeft, "cold ")
	for _, c := range []struct {
		proofs string
		warns  bool
	}{
		{"Proof { prove ran, only; prove finishes using ran, only; prove default using ran, only; }", false},
		{"Proof { prove *; prove default using *; }", false},
		{"Proof { prove finishes using *; prove default using *; }", true},
		{"Proof { prove ran, only; prove default using ran, only; }", true},
	} {
		res, err := program(t, src+c.proofs).Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategyProof, Workers: 4, Timeout: 5 * time.Second})
		if err != nil {
			t.Fatal(err)
		}
		if len(res.Failures()) > 0 || unsettled(res) != c.warns {
			t.Errorf("%s: %+v, warnings %q", c.proofs, res.Failures(), res.Warnings)
		}
	}
}

// TestMeasureErrors: what a measure can't be.
func TestMeasureErrors(t *testing.T) {
	for _, c := range []struct{ measure, want string }{
		{"m for W: (0)", "W is not a spec"},
		{"m for Calm: (0)", "Calm has no hot state that a run mustn't end or stay in"},
		{"m for S: (1.5)", "a measure's numbers are of type int, or bool with false below true, not float"},
		{"m for S: (0) by (e: event, f: event) :: true", "by takes one event variable, as in by (e: event) :: e is eDone"},
		{"m for S: (0) by (n: int) :: n > 0", "by takes one event variable, as in by (e: event) :: e is eDone"},
		{"m for S: (0) by (e: event) :: 3", "bool"},
		{"m for S (0)", `expected ":"`},
		{"inv for S: (0)", "inv"},
	} {
		_, err := parse(t, `event eA; machine W { start state A { } } spec S observes eA { start hot state H { ignore eA; } } spec Calm observes eA { start state C { ignore eA; } }
invariant inv: true;
measure `+c.measure+";")
		if err == nil || !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v, want %s", c.measure, err, c.want)
		}
	}
}

// TestVerifySpecState: a rule may ask of a spec by its name what state it is in.
func TestVerifySpecState(t *testing.T) {
	const src = `event eOn;
machine M { start state A { entry { announce eOn; goto B; } } state B { } }
spec S observes eOn { start state Off { on eOn goto On; } state On { ignore eOn; } }
invariant quiet: forall (e: event) :: inflight e ==> !(e is eOn);
invariant same: (exists (m: M) :: m is B) ==> S is On;
invariant back: S is WHEN ==> !(S is On);
`
	for when, ok := range map[string]bool{"Off": true, "On": false} {
		res, err := program(t, strings.Replace(src, "WHEN", when, 1)).Verify(t.Context(), p.VerifyOptions{Workers: 4, Timeout: 3 * time.Second,
			Depth: 2, Machines: 2, Messages: 1, SearchTimeout: 10 * time.Second, Explore: 20000})
		if err != nil {
			t.Fatal(err)
		}
		if res.OK() != ok || (len(res.Counterexamples) > 0) == ok {
			t.Errorf("S is %s: %+v, traces %+v", when, res.Failures(), res.Counterexamples)
		}
	}
}
