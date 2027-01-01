package p_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// TestVerifyReductions: verify proves, for any program, that what the searches leave out loses no bug, and doesn't where they
// leave out too much.
func TestVerifyReductions(t *testing.T) {
	verify := func(t *testing.T, src string, timeout time.Duration) *p.VerifyResult {
		t.Helper()
		prog, err := parse(t, src)
		if err != nil {
			t.Fatal(err)
		}
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: timeout, Strategy: p.StrategyProof})
		if err != nil {
			t.Fatal(err)
		}
		return res
	}
	type wrong struct{ name, old, new string }
	for file, wrongs := range map[string][]wrong{
		"search.p": {
			{"good and bad states with one key", "axiom forall (s: tState, t: tState) :: key(s) == key(t) ==> bad(s) == bad(t);\n", ""},
			{"a choice that none tried stands for", "standsFor(s, c, t) in tried(t) && ", ""},
			{"steps to other keys", " && key(step(t, standsFor(s, c, t))) == key(step(s, c))", ""},
		},
		"forget.p": {
			{"what a branch reads", "axiom forall (p: int) :: !plain(p) ==> read(p, a(p)) && read(p, b(p));\n", ""},
			{"what a value read later is made of", "puts(p)) ==> read(p, a(p)) && read(p, b(p))", "puts(p)) ==> read(p, a(p))"},
			{"what is read after the next instruction", "slot != puts(p) ==> read(p, slot)", "slot != puts(p) && slot != 7 ==> read(p, slot)"},
		},
		"unread.p": {
			{"a choice read", "held && (a(at) == slot() || b(at) == slot())", "held && a(at) == slot()"},
			{"a slot written over, as if by the choice", "      if (puts(at) == slot()) {\n        held = false;", "      if (puts(at) != slot()) {\n        held = false;"},
			{"a choice read after a receive", "held && read(at, slot())", "false"},
		},
		"rename.p": {
			{"a program that tells machines apart", "sendsTo(ren(m), renamed(vars), renamed(msg), renamed(c)) == ren(sendsTo(m, vars, msg, c)) &&", ""},
			{"a rule that tells machines apart", "breaks(v, f, s) == breaks(w, g, z)", "true"},
			{"two machines with one name", "axiom forall (m: tMachine) :: renBack(ren(m)) == m;\n", ""},
		},
		"first.p": {
			{"steps whose order matters", " && does(does(s, m, c), w, d) == does(does(s, w, d), m, c)", ""},
			{"a step that another allows", "can(does(s, w, d), m, c) == can(s, m, c)", "true"},
			{"one machine for ever", " && sooner(does(s, one(s), ahead(s)), s)", ""},
			{"a bug undone", "bad(s) && can(s, m, c) ==> bad(does(s, m, c))", "true"},
		},
		"apart.p": {
			{"another with the receiver's name", "!names(vars, n()) && ", ""},
			{"a message with the receiver's name", " && !namesAny(inbox, n())", ""},
			{"a receiver that takes null", "!takesNull(v) && ", ""},
			{"a receiver that sends to itself", "dest(w, v, g, c) != w && ", ""},
			{"another that tells a spec", "untold(v) ==> !tells(w, v, g, c) && ", "untold(v) ==> "},
		},
		"coins.p": {
			{"a coin tossed in two places", "want(left(i)) == (want(i) != not(i))", "(left(i) == 0 || want(left(i)) == (want(i) != not(i)))"},
			{"a value that is no coin", "value[i] = want(i)", "value[i] = true"},
		},
		"once.p": {
			{"a place that none checks", "0 <= i && i < places() && assumed", "0 < i && i < places() && assumed"},
			{"rules shown only where a step has one place", "0 <= j && j < places() ==>", "0 <= j && places() == 1 ==>"},
			{"rules of others that don't hold at first", "axiom forall (k: tCommand) :: holds(k, begins());\n", ""},
			{"rules that rest on each other", "uses(k, o) ==> rank(o) < rank(k)", "true"},
		},
		"loop.p": {
			{"an invariant that an iteration breaks", "body(s, next) ==> keeps(next)", "body(s, next) ==> true"},
			{"a longer loop left out", "axiom forall (s: tState) :: longer() && keeps(s) && !goes(s) ==> after(s);\n", ""},
			{"an invariant that the iterations followed don't reach", "axiom forall (s: tState) :: exact(unroll(), s) ==> keeps(s);\n", ""},
		},
		"inbox.p": {
			{"a message put in front", "after += (sizeof(after), more())", "after += (0, more())"},
		},
		"order.p": {
			{"steps that begin in another order", "axiom forall (i: int, j: int) :: 0 <= i && i < j && j <= last() ==> began(i) < began(j);\n", ""},
			{"a message sent before its step begins", " && began(by(w)) < w;", ";"},
			{"a message taken before it is sent", " && m < began(i) &&", " &&"},
			{"a message passed over that counts", "flying(taken, i, w) && !passes(i, w) ==>", "flying(taken, i, w) ==>"},
			{"messages taken in any order", "flying(taken, i, w) && !passes(i, w) ==>", "false ==>"},
		},
		"before.p": {
			{"a message sent before itself", "past[t] = all;\n        all += (t);", "all += (t);\n        past[t] = all;"},
			{"messages taken in any order", "&& !passes(t, w) ==> m <= w", "&& false ==> m <= w"},
			{"the null event before a message", "if (nothing(inbox, t)) {", "if (true) {"},
			{"a message passed over that counts", "target(w) == who(t) && !passes(t, w) ==> w in taken", "target(w) == who(t) ==> w in taken"},
			{"another machine's that counts", "w in prior && target(w) == who(t) &&", "w in prior &&"},
		},
		"measure.p": {
			{"a message that fits, taken", "        assume i != at;", "        //"},
			{"one that can't be taken any more", "axiom takes(after(), fits());", "//"},
			{"messages taken in any order", "first(s, q) <= i && takes", "takes"},
			{"a message put in front", "box += (sizeof(box), more())", "box += (0, more())"},
			{"entries that go round", "axiom forall (s: tState, t: tState) :: leads(s, t) ==> left(t) < left(s);\n", ""},
		},
	} {
		text, err := os.ReadFile(filepath.Join(testdataRoot, "pogo/reductions", file)) //nolint:gosec // the repo's own programs
		if err != nil {
			t.Fatal(err)
		}
		src := string(text)
		t.Run(file, func(t *testing.T) {
			t.Parallel()
			if res := verify(t, src, 30*time.Second); !res.OK() || len(res.Warnings) > 0 {
				t.Errorf("not proved: %q, warnings %q", failures(res), res.Warnings)
			}
		})
		for _, w := range wrongs {
			t.Run(file+"/"+w.name, func(t *testing.T) {
				t.Parallel()
				if strings.Count(src, w.old) != 1 {
					t.Fatalf("%q isn't there once", w.old)
				}
				if verify(t, strings.Replace(src, w.old, w.new, 1), 2*time.Second).OK() {
					t.Error("proved")
				}
			})
		}
	}
}
