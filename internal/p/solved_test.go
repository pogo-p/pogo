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
