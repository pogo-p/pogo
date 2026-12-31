package p_test

import (
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// TestHeldEvent: a proof knows that an event a program holds is null or an event, not a message, wherever it comes from,
// and assumes nothing more: a line with "// fails" isn't proved, and the others are.
func TestHeldEvent(t *testing.T) {
	const decls = "event eNext: event;\nevent eB: M;\nevent eC: seq[int];\nfun outside(): event;\nfun outsides(): (e: event, n: int);\n" +
		"pure pick(n: int): event;\npure msg(m: machine): event;\npure msgs(m: machine): (e: event, n: int);\n"
	const vars = "var a: event; var s: seq[event]; var h: set[event]; var d: map[int, event]; var k: map[event, int]; var t: (n: int, u: (e: event, b: bool)); var n: int;"
	held := func(rules, body string) string {
		return steps(decls+rules, vars, "(e: event)", "var e: event;\n"+body)
	}
	// known asserts that e is one of all the events, then that it isn't eC.
	known := func(e string) string {
		return "assert " + e + " == eNext || " + e + " == eB || " + e + " == eC || " + e + " == halt || " + e + " == null;\nassert " + e + " != eC; // fails"
	}
	for name, src := range map[string]string{
		"a variable":       held("", known("a")),
		"in a tuple":       held("", known("t.u.e")),
		"in a seq":         held("", "if (sizeof(s) > 2) {\n"+known("s[1]")+"\n}"),
		"in a map":         held("", "if (3 in d) {\n"+known("d[3]")+"\n}"),
		"of a set":         held("", "foreach (e in h) {\n"+known("e")+"\n}"),
		"chosen":           held("", "if (sizeof(h) > 0) {\ne = choose(h);\n"+known("e")+"\n}"),
		"a map's key":      held("", "foreach (e in keys(k)) {\n"+known("e")+"\n}"),
		"after a loop":     held("", "e = a;\nwhile (n > 0) { n = n - 1; if ($) { e = a; } }\n"+known("e")),
		"from a function":  held("", "e = outside();\n"+known("e")),
		"from one's tuple": held("", "e = outsides().e;\n"+known("e")),
		"from a pure":      held("", "e = pick(n);\n"+known("e")),
		"from a payload":   held("", "send this, eNext, a;\n}\nfun next(e: event) {\n"+known("e")),
		"in a later step":  held("", "send this, eNext, a;\n}\nfun next(e: event) {\n"+known("a")),
		"none but one":     held("", "if (a != null && a != halt && a != eB && a != eNext) {\nassert a == eC;\nassert n == 1; // fails\n}"),
		"a pure's message": held("axiom forall (m: machine) :: m != null ==> msg(m) targets m && msgs(m).e targets m;\n", "assert n == 1; // fails"),
		"a message's rule": held("init-condition msg(null as machine) == msgs(null as machine).e;\n", "assert n == 1; // fails"),
		"in an invariant too": "event eA;\nmachine M { start state S { entry { send this, eA; } ignore eA; } }\n" +
			"spec W observes eA { var d: map[int, seq[(m: M, e: event)]]; start state S { on eA do {\nvar t: (m: M, e: event); var m: M;\n" +
			"if (1 in d && sizeof(d[1]) > 0) {\nt = d[1][0]; m = t.m;\n" +
			"assert t == (m = m, e = eA) || t == (m = m, e = halt) || t == (m = m, e = null as event);\nassert t == (m = m, e = eA); // fails\n} } } }\n" +
			"invariant read: W.d[1][0] == W.d[1][0];\nProof { prove read; }\nProof { prove default using read; }\n",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			res, err := program(t, src).Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: time.Second, Strategy: p.StrategyProof})
			if err != nil {
				t.Fatal(err)
			}
			got, want := []int(nil), failing(src)
			for _, f := range res.Failures() {
				if strings.Contains(f.What, "assertion") {
					got = append(got, f.At.Line)
				}
			}
			slices.Sort(got)
			if got = slices.Compact(got); !slices.Equal(got, want) {
				t.Errorf("unproved %v, want %v: %v\n%s", got, want, failures(res), src)
			}
		})
	}
}
