package p_test

import (
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// solves checks that the search with the solver finds a trace, which the interpreter confirms, to each line of src that ends in
// "// fails", and to no other.
func solves(t *testing.T, src string) {
	t.Helper()
	res, err := program(t, src).Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: 5 * time.Second,
		Machines: 1, Depth: 3, Messages: 1, SearchTimeout: searchTime, Unroll: 4})
	if err != nil {
		t.Fatal(err)
	}
	var got, want []int
	for i, line := range strings.Split(src, "\n") {
		if strings.HasSuffix(line, "// fails") {
			want = append(want, i+1)
		}
	}
	for _, c := range res.Counterexamples {
		if got = append(got, c.At.Line); !c.Replayed || !c.Broken {
			t.Errorf("line %d: not confirmed: %s%s", c.At.Line, c.Unplayed, c.Unbroken)
		}
	}
	if slices.Sort(got); !slices.Equal(got, want) {
		t.Errorf("traces to lines %v, want %v:\n%s", got, want, src)
	}
}

// stepping is a machine whose first step runs body, with any n and i 0; its next step runs function next, if body goes on to it.
func stepping(body string) string {
	if !strings.Contains(body, "fun next()") {
		body += "\n}\nfun next() {"
	}
	return "event eNext;\nmachine M { var n: int; var i: int; start state S { entry first; on eNext do next; }\nfun first() {\n" + body +
		"\n} }\ninit-condition forall (m: M) :: m.i == 0;\nProof { prove default; }\n"
}

// TestSolvedSeveralFail: of a step's assertions that can fail, each has a trace that passes those before it.
func TestSolvedSeveralFail(t *testing.T) {
	for name, body := range map[string]string{
		"two":                              "assert n > 0; // fails\nassert n > 5; // fails",
		"three":                            "assert n > 0; // fails\nassert n > 5; // fails\nassert n > 9; // fails",
		"the second only behind the first": "assert n > 5; // fails\nassert n > 0;",
		"in a branch":                      "if (n > 3) {\nassert n > 5; // fails\n}\nassert n > 0; // fails\nassert n != 7; // fails",
		"in a function":                    "assert n > 0; // fails\nmore();\n}\nfun more() {\nassert n > 5; // fails",
		"in a later step":                  "send this, eNext;\n}\nfun next() {\nassert n > 0; // fails\nassert n > 5; // fails",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			solves(t, stepping(body))
		})
	}
}

// TestSolvedEndless: an assertion before a loop that may never end has a trace, and a trace through a loop is confirmed where the
// interpreter runs it.
func TestSolvedEndless(t *testing.T) {
	const spin = "while (true) { n = n + 1; }"
	for name, src := range map[string]string{
		"before it":                 stepping("assert n > 0; // fails\n" + spin),
		"in the branch before it":   stepping("if (n > 3) {\nassert n > 5; // fails\n" + spin + "\n}\nassert n > 0; // fails"),
		"behind it":                 stepping(spin + "\nassert false;"),
		"in an earlier step":        stepping("send this, eNext;\n" + spin + "\n}\nfun next() {\nassert false;"),
		"in a later step":           stepping("send this, eNext;\n}\nfun next() {\nassert n > 0; // fails\n" + spin),
		"in a function":             stepping("assert n > 0; // fails\nmore();\n}\nfun more() {\n" + spin),
		"in recursion":              stepping("assert n > 0; // fails\nmore();\n}\nfun more() {\nmore();"),
		"between two":               stepping("if (n > 3) {\n" + spin + "\n}\nassert n > 0; // fails\n" + spin),
		"beside one":                stepping("if (n > 3) {\n" + spin + "\n} else {\nassert n > 0; // fails\n" + spin + "\n}"),
		"in a loop that ends":       stepping("while (i < 2) {\nassert n > i; // fails\nassert n != 7; // fails\ni = i + 1;\n}"),
		"before a loop of any size": stepping("assert n > 0; // fails\nwhile (i < n) { i = i + 1; }"),
		"in a spec's start": "event e;\nspec A observes e { start state S { entry {\nassert false; // fails\nwhile (true) { }\n} } }\n" +
			"machine M { start state S { entry { send this, e; } ignore e; } }\nProof { prove default; }\n",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			solves(t, src)
		})
	}
}
