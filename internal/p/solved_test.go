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
	got, want := []int(nil), failing(src)
	for _, c := range res.Counterexamples {
		if got = append(got, c.At.Line); !c.Replayed || !c.Broken {
			t.Errorf("line %d: not confirmed: %s%s", c.At.Line, c.Unplayed, c.Unbroken)
		}
	}
	if slices.Sort(got); !slices.Equal(got, want) {
		t.Errorf("traces to lines %v, want %v:\n%s", got, want, src)
	}
}

// failing are the lines of src that end in "// fails".
func failing(src string) (lines []int) {
	for i, line := range strings.Split(src, "\n") {
		if strings.HasSuffix(line, "// fails") {
			lines = append(lines, i+1)
		}
	}
	return lines
}

// stepping is a machine whose first step runs body, with any n and i 0; its next step runs function next, if body goes on to it.
func stepping(body string) string {
	return steps("event eNext;\ninit-condition forall (m: M) :: m.i == 0;\n", "var n: int; var i: int;", "()", body)
}

// steps is stepping with decls before the machine, its vars, and what next takes.
func steps(decls, vars, next, body string) string {
	if !strings.Contains(body, "fun next(") {
		body += "\n}\nfun next" + next + " {"
	}
	return decls + "machine M { " + vars + " start state S { entry first; on eNext do next; }\nfun first() {\n" + body +
		"\n} }\nProof { prove default; }\n"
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

// TestSolvedInvariantPastAsserts: a trace to a broken invariant passes the assertions of its last step, as the run would stop there.
func TestSolvedInvariantPastAsserts(t *testing.T) {
	inv := func(rule, body string) string {
		return "invariant kept: forall (m: M) :: " + rule + "\n" + stepping(body) + "Proof { prove kept; }\n"
	}
	for name, src := range map[string]string{
		"one":                            inv("m.i == 0; // fails", "assert n > 0; // fails\ni = 1;"),
		"several":                        inv("m.i == 0; // fails", "assert n > 0; // fails\nassert n > 5; // fails\ni = 1;"),
		"before it":                      inv("m.i == 0; // fails", "i = 1;\nassert n > 0; // fails"),
		"in a branch":                    inv("m.i == 0; // fails", "if (n < 3) {\nassert n > 0; // fails\n}\ni = 1;"),
		"in a later step":                inv("m.i < 2; // fails", "send this, eNext;\n}\nfun next() {\nassert n > 0; // fails\ni = 2;"),
		"before a loop":                  inv("m.i == 0; // fails", "assert n > 0; // fails\ni = 1;\nwhile (n > 5) { }"),
		"only where the assertion fails": inv("m.i == 0;", "assert n > 0; // fails\nif (n <= 0) { i = 1; }"),
		"in a spec's start": "event e;\nspec A observes e { var i: int; start state S { entry {\nassert i > 0; // fails\ni = 0 - i;\n} ignore e; } }\n" +
			"init-condition A.i < 9;\ninvariant kept: A.i >= 0; // fails\n" +
			"machine M { start state S { entry { send this, e; } ignore e; } }\nProof { prove kept; prove default; }\n",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			solves(t, src)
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

// TestSolvedAbstract: a trace has the values of an abstract type (`type T;`), null among them, as the interpreter does.
func TestSolvedAbstract(t *testing.T) {
	const types = "type T;\ntype K;\nevent eNext: T;\npure good(x: T): bool;\npure one(): T;\npure follow(x: T): T;\npure whole(t: (x: T, n: int)): bool;\npure rank(x: T, n: int, y: K): int;\n"
	abstract := func(body string) string {
		return steps(types, "var a: T; var b: T; var k: K; var t: (x: T, n: int); var s: seq[T];", "(got: T)", body)
	}
	for name, src := range map[string]string{
		"the first":               abstract("if (a == null) {\nassert b == null; // fails\n}"),
		"the second":              abstract("if (a != null) {\nassert b != null; // fails\n}"),
		"neither":                 abstract("if (a != null && b != null) {\nassert a == b; // fails\n}"),
		"both":                    abstract("if (a == null && b == null) {\nassert a == b;\nassert a != b; // fails\n}"),
		"of another type":         abstract("if (a == null) {\nassert k == null; // fails\n}"),
		"in a tuple":              abstract("if (t.x == null) {\nassert a == null; // fails\n}"),
		"in a seq":                abstract("if (sizeof(s) == 2) {\nassert s[0] == s[1]; // fails\nassert s[0] != null; // fails\n}"),
		"in a payload":            abstract("send this, eNext, a;\n}\nfun next(got: T) {\nassert got != null; // fails\nassert got == a;"),
		"assigned":                abstract("a = null;\nassert a == null;\nassert a != b; // fails"),
		"default":                 abstract("assert default(T) == null;\nassert a != default(T); // fails"),
		"given to a pure":         abstract("if (a == null) {\nassert good(a); // fails\n} else {\nassert good(a); // fails\n}"),
		"given to a pure, of two": abstract("if (a != null && b != null && a != b) {\nassert good(a) == good(b); // fails\n}"),
		"in a pure of several":    abstract("if (a != null && b != null && a != b && rank(a, -1, k) == 5) {\nassert rank(b, -1, k) == 5; // fails\n}"),
		"in a pure of a tuple":    abstract("if (t.x != a && a != null && t.x != null) {\nassert whole(t) == whole((x = a, n = t.n)); // fails\n}"),
		"in a pure of a pure":     abstract("if (a != null) {\nassert follow(follow(a)) == a; // fails\nassert follow(a) != null; // fails\n}"),
		"from a pure":             abstract("if (one() == null) {\nassert good(one()); // fails\n}\nassert a == one(); // fails"),
		"in a spec": types + "spec Seen observes eNext { start state S { on eNext do (got: T) {\nassert got != null; // fails\n} } }\n" +
			"machine M { var a: T; start state S { entry { send this, eNext, a; } ignore eNext; } }\nProof { prove default; }\n",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			solves(t, src)
		})
	}
}

// TestSolvedEvent: a trace has null and the names of events in variables of type event, as the interpreter does.
func TestSolvedEvent(t *testing.T) {
	event := func(body string) string {
		return steps("event eNext;\nevent eB: int;\npure ok(e: event): bool;\n",
			"var a: event; var b: event; var s: seq[event]; var t: (e: event, n: int); var x: any;", "()", body)
	}
	for name, src := range map[string]string{
		"null":            event("if (a == null) {\nassert b == null; // fails\n}"),
		"not null":        event("if (a != null) {\nassert b != null; // fails\n}"),
		"no event":        event("if (a == null) {\nassert a != eB;\nassert a != halt;\nassert a == default(event);\n}"),
		"assigned":        event("a = null;\nassert a == null;\nassert a != b; // fails"),
		"a name":          event("a = eB;\nassert a != null;\nassert a == eB;\nassert a != b; // fails"),
		"in a later step": event("a = null;\nb = eB;\nsend this, eNext;\n}\nfun next() {\nassert a == null;\nassert b != eB; // fails"),
		"in a tuple":      event("if (t.e == null) {\nassert t.n == 0; // fails\n}"),
		"in a seq":        event("if (sizeof(s) == 1) {\nassert s[0] != null; // fails\n}"),
		"in any":          event("x = a;\nassert x != null; // fails"),
		"given to a pure": event("if (a == null) {\nassert ok(a); // fails\n}\nif (b == eB) {\nassert ok(b); // fails\n}"),
		"no message":      event("assert a == eNext || a == eB || a == halt || a == null;\nassert a == eNext || a == halt || a == null; // fails"),
		"none in a seq":   event("if (sizeof(s) == 1) {\nassert s[0] == eNext || s[0] == eB || s[0] == halt || s[0] == null;\n}"),
		"none in a tuple": event("assert t.e == eNext || t.e == eB || t.e == halt || t.e == null;"),
		"none in any":     event("a = x as event;\nassert a == eNext || a == eB || a == halt || a == null;\nassert a == eNext || a == halt || a == null; // fails"),
		"none in any's seq": event("if (x != null) {\ns = x as seq[event];\nassert sizeof(s) >= 0;\nif (sizeof(s) == 1) {\n" +
			"assert s[0] == eNext || s[0] == eB || s[0] == halt || s[0] == null;\nassert s[0] != eB; // fails\n}\n}"),
		"none in any's tuple": event("if (x != null) {\nt = x as (e: event, n: int);\nassert t.e == eNext || t.e == eB || t.e == halt || t.e == null;\n" +
			"assert t.e != eB; // fails\n}"),
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			solves(t, src)
		})
	}
}
