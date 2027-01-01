package p_test

import (
	"slices"
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
)

// TestKeywordNames: a declaration can't be named with a P keyword, as P's parser rejects it; builtins still parse.
func TestKeywordNames(t *testing.T) {
	for src, want := range map[string]string{
		"event e; machine M { start state S { } }\nLemma safe { invariant i: true; }":                           "safe is a P keyword",
		"event halt2; machine state { start state S { } }":                                                      "state is a P keyword",
		"machine M { var keys: int; start state S { } }":                                                        "keys is a P keyword",
		"machine M { start state S { entry { var s: seq[int]; assert sizeof(s) == 0, format(\"{0}\", 1); } } }": "",
	} {
		_, err := p.Parse(p.Source{Name: "k.p", Text: src})
		switch {
		case want == "" && err != nil:
			t.Errorf("%q: %v", src, err)
		case want != "" && (err == nil || !strings.Contains(err.Error(), want)):
			t.Errorf("%q: got %v, want %q", src, err, want)
		}
	}
}

// TestWiseNumber: a test takes 1 to all of its parameters together, and any other number is an error, however large.
func TestWiseNumber(t *testing.T) {
	for wise, ok := range map[string]bool{"1": true, "2": true, "0": false, "3": false, "4294967298": false, "99999999999999999999": false, "x": false} {
		_, err := p.Parse(p.Source{Name: "w.p", Text: "param a, b: int;\nmachine Main { start state S { } }\n" +
			"test param (a in [1, 2], b in [1, 2]) (" + wise + " wise) T [main=Main]: { Main };"})
		if ok != (err == nil) || err != nil && !strings.Contains(err.Error(), "twise number must be in 1..2") {
			t.Errorf("%s wise: %v", wise, err)
		}
	}
}

// TestFairChooseTypes: choose(values, fair) takes collections whose elements have one type.
func TestFairChooseTypes(t *testing.T) {
	for args, ok := range map[string]bool{"a, a": true, "a, b": true, "a, c": false, "a, 1": false, "1, a": false} {
		_, err := p.Parse(p.Source{Name: "k.p", Text: "machine M { var a: seq[int]; var b: set[int]; var c: set[bool]; var x: int; start state S { entry { x = choose(" + args + "); } } }"})
		if (err == nil) != ok {
			t.Errorf("choose(%s): %v", args, err)
		}
	}
}

// TestKeywordNamesAllListed: every clash in every file is listed with a rename; a syntax error after a clash in its
// file (maybe the name misread) is dropped, one in another file follows the clashes.
func TestKeywordNamesAllListed(t *testing.T) {
	_, err := p.Parse(p.Source{Name: "a.p", Text: "machine M { var keys: int; var values: int; start state S { entry { keys = 1; } } }"},
		p.Source{Name: "b.p", Text: "event start;"}, p.Source{Name: "c.p", Text: "machine N { var on: int; start state S { } }"})
	want := "a.p:1:17: keys is a P keyword, so it can't be a name; rename it, e.g. to owned\n" +
		"a.p:1:32: values is a P keyword, so it can't be a name; rename it, e.g. to vals\n" +
		"b.p:1:7: start is a P keyword, so it can't be a name; rename it, e.g. to first\n" +
		"c.p:1:17: on is a P keyword, so it can't be a name; rename it, e.g. to isOn"
	if err == nil || err.Error() != want {
		t.Errorf("got %v\nwant %s", err, want)
	}
	_, err = p.Parse(p.Source{Name: "a.p", Text: "machine M { start state S { entry { x = ; } } }"},
		p.Source{Name: "b.p", Text: "machine N { var hot: int; start state S { } }"})
	if want := "b.p:1:17: hot is a P keyword, so it can't be a name; rename it, e.g. to hot_\na.p:1:41: unexpected \";\""; err == nil || err.Error() != want {
		t.Errorf("got %v\nwant %s", err, want)
	}
}

// TestImpliesChainWarning: an unparenthesized a ==> b ==> c warns (P reads it left to right); parentheses and a
// single ==> don't.
func TestImpliesChainWarning(t *testing.T) {
	for expr, want := range map[string]int{
		"a ==> b ==> c":       1,
		"a ==> b ==> c ==> d": 2,
		"(a ==> b) ==> c":     0,
		"a ==> (b ==> c)":     0,
		"a ==> b":             0,
		"a ==> b <==> c":      0,
	} {
		prog, err := p.Parse(p.Source{Name: "w.p", Text: "machine M { var a, b, c, d: bool; start state S { entry { assert " + expr + "; } } }"})
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if len(prog.Warnings) != want {
			t.Errorf("%s: %d warnings, want %d", expr, len(prog.Warnings), want)
		}
		for _, w := range prog.Warnings {
			if !strings.Contains(w.String(), "w.p:1:") || !strings.Contains(w.Msg, "(a ==> b) ==> c") {
				t.Errorf("%s: warning %q", expr, w)
			}
		}
	}
}

// TestNullQuantifierWarning: comparing a variable bound to a machine kind with null warns, as the quantifier skips
// null; the hint names the set the variable was drawn from. A `machine` binder ranges over null, so it doesn't warn.
func TestNullQuantifierWarning(t *testing.T) {
	for inv, want := range map[string]string{
		"forall (c: C, q: P) :: q in c.s ==> q != default(P)":                "always true: quantifiers skip null; write !(default(P) in c.s)",
		"forall (q: P) :: q in ps() ==> default(P) != q":                     "always true: quantifiers skip null; write !(default(P) in ps())",
		"!(exists (q: P) :: q == default(P))":                                "always false: quantifiers skip null; drop it; to keep null out of a set s, write !(default(P) in s)",
		"forall (q: P) :: forall (r: P) :: r in q.s ==> r != default(P)":     "write !(default(P) in q.s)",
		"forall (q: machine) :: q != default(machine)":                       "",
		"forall (n: int) :: n != default(int)":                               "",
		"forall (c: C) :: c.p != default(P)":                                 "",
		"forall (c: C, q: P) :: q in c.s ==> !(default(P) in c.s) && q is P": "",
	} {
		src := "event e; machine P { var s: set[P]; start state S { ignore e; } }\nmachine C { var s: set[P]; var p: P; start state S { ignore e; } }\n" +
			"pure ps(): set[P];\nTheorem T { invariant i: " + inv + "; }\nProof { prove T; }"
		prog, err := p.Parse(p.Source{Name: "n.p", Text: src})
		if err != nil {
			t.Fatalf("%s: %v", inv, err)
		}
		if want == "" {
			if len(prog.Warnings) > 0 {
				t.Errorf("%s: warnings %v, want none", inv, prog.Warnings)
			}
			continue
		}
		if len(prog.Warnings) != 1 || !strings.Contains(prog.Warnings[0].String(), want) || !strings.HasPrefix(prog.Warnings[0].String(), "n.p:4:") {
			t.Errorf("%s: warnings %v, want one with %q", inv, prog.Warnings, want)
		}
	}
}

// TestForeachVisitedOldNames: `visited` and old(x) are a foreach invariant's only where no variable or function has
// those names, and visited only over a set or map.
func TestForeachVisitedOldNames(t *testing.T) {
	const head = "event e;\nmachine M { var xs: set[int]; var q: seq[int]; var n: int;\n"
	for src, want := range map[string]string{
		head + "start state S { on e do { var k: int; foreach (k in xs) invariant n >= old(n) && !(k in visited) || true; { n = n + 1; } } } }":          "",
		head + "start state S { on e do { var k: int; foreach (k in q) invariant sizeof(visited) >= 0; { n = n + 1; } } } }":                             "visited: only a foreach over a set or map has it",
		head + "start state S { on e do { var k: int; var visited: int; foreach (k in xs) invariant visited >= 0; { visited = visited + 1; } } } }":      "",
		head + "fun old(x: int): int { return x; }\nstart state S { on e do { var k: int; foreach (k in xs) invariant old(n) == n; { n = n + 0; } } } }": "",
		head + "start state S { on e do { n = old(n); } } }": "unknown function old",
	} {
		_, err := p.Parse(p.Source{Name: "v.p", Text: src + "\ninvariant i: true;"})
		switch {
		case want == "" && err != nil:
			t.Errorf("%s:\n%v", src, err)
		case want != "" && (err == nil || !strings.Contains(err.Error(), want)):
			t.Errorf("%s:\ngot %v, want %q", src, err, want)
		}
	}
}

// TestMachineInKindSet: m: machine in a set[Car] or map[Car, _] type-checks in a proof only; in code it stays P's error.
func TestMachineInKindSet(t *testing.T) {
	const head = "event e;\nmachine Car { start state S { } }\nmachine Hall { var cars: set[Car]; var at: map[Car, int];\n"
	for src, want := range map[string]string{
		head + "start state S { } }\ninvariant i: forall (h: Hall, m: machine) :: m in h.cars && m in h.at ==> m is Car;": "",
		head + "start state S { on e do { var m: machine; assert m in cars; } } }\ninvariant i: true;":                    "",
		head + "start state S { on e do { var m: machine; if (m in cars) { m = m; } } } }\ninvariant i: true;":            "operator in doesn't apply to machine and set[Car]",
	} {
		_, err := p.Parse(p.Source{Name: "k.p", Text: src})
		switch {
		case want == "" && err != nil:
			t.Errorf("%s:\n%v", src, err)
		case want != "" && (err == nil || !strings.Contains(err.Error(), want)):
			t.Errorf("%s:\ngot %v, want %q", src, err, want)
		}
	}
}

// TestNullOfAMachinesType: null doesn't fit a variable of a machine's own type, as in P, and the error says what does.
func TestNullOfAMachinesType(t *testing.T) {
	for stmt, want := range map[string]string{
		"c = default(Call); m = null;":       "",
		"if (c == default(Call)) { m = c; }": "",
		"c = null;":                          "got null, want Call; for no machine, write default(Call)",
		"send this, eCall, null;":            "got null, want Call; for no machine, write default(Call)",
		"if (c != null) { m = c; }":          "operator != doesn't apply to Call and null; for no machine, write default(Call)",
		"if (null == c) { m = c; }":          "operator == doesn't apply to null and Call; for no machine, write default(Call)",
		"c = null as Call;":                  "can't cast null as Call; for no machine, write default(Call)",
		"c = null to Call;":                  "can't convert null to Call; for no machine, write default(Call)",
		"p = (n = 1, c = null);":             "want (n:int,c:Call); for no machine, write default(Call)",
		"if (null in s) { n = 1; }":          "operator in doesn't apply to null and set[Call]; for no machine, write default(Call)",
		"n = null;":                          "got null, want int\n",
		"if (n == null) { n = 1; }":          "operator == doesn't apply to int and null\n",
	} {
		_, err := p.Parse(p.Source{Name: "n.p", Text: "event eCall: Call;\nmachine Call { start state S { ignore eCall; } }\n" +
			"machine M { var c: Call; var m: machine; var n: int; var s: set[Call]; var p: (n: int, c: Call); start state S { entry { " + stmt + " } ignore eCall; } }"})
		switch {
		case want == "" && err != nil:
			t.Errorf("%s: %v", stmt, err)
		case want != "" && (err == nil || !strings.Contains(err.Error()+"\n", want)):
			t.Errorf("%s: got %v, want %q", stmt, err, want)
		}
	}
}

// TestLintRules: a send no state of the target's machine takes, a state no goto reaches, and a handler for an event
// nothing names each warn with the line to change; the fixed program warns of none.
func TestLintRules(t *testing.T) {
	for _, c := range []struct{ name, src, want string }{
		{"unhandled event", "event eGo;\nmachine Car { start state S { } }\nmachine M { var c: Car; start state S { entry { send c, eGo; } } }",
			"no state of Car handles, defers or ignores eGo"},
		{"unreachable state", "machine M { start state S { } state T { } }", "state M.T is never entered"},
		{"states only of each other", "machine M { start state S { } state T { entry { goto U; } } state U { entry { goto T; } } }",
			"state M.U is never entered: no goto to it runs"},
		{"state of its own", "machine M { start state S { } state T { entry { goto T; } } }", "state M.T is never entered"},
		{"goto in a function that is not called", "machine M { start state S { } state T { } fun f() { goto T; } }", "state M.T is never entered"},
		{"never entered in a spec", "event eGo;\nspec M observes eGo { start state S { on eGo do { } } state T { on eGo goto T; } }\n" +
			"machine N { start state S { entry { announce eGo; } } }", "state M.T is never entered"},
		{"every way to enter a state", "event eGo;\nmachine M { start state S { entry { f(); } on eGo do { if ($) { goto U; } } exit { } }\n" +
			"state T { on eGo goto V with { } } state U { entry { raise eGo; } on eGo goto T; }\n" +
			"state V { entry { receive { case eGo: { g(1); } } } } state W { on null goto X; } state X { }\n" +
			"fun f() { while (true) { h(); } } fun h() { raise eGo; } fun g(n: int) { if (n > 0) { k(); } } fun k() { goto W; } }\n" +
			"machine N { start state S { entry { send new M(), eGo; } } }", ""},
		{"handler never runs", "event eGo;\nmachine M { start state S { on eGo do { } } }", "M.S on eGo: nothing sends or raises eGo"},
		{"a rule about an event that is only announced", "event eDone; event eGo;\nmachine M { start state S { entry { announce eDone; } } }\n" +
			"invariant one: forall (e: eDone, f: eDone) :: sent e && sent f ==> e == f;", "`sent e` is never true: eDone is only announced"},
		{"a rule about an event that is sent too", "event eDone;\nmachine M { start state S { entry { announce eDone; send this, eDone; } ignore eDone; } }\n" +
			"invariant one: forall (e: eDone) :: sent e;", ""},
		{"a rule about an event that a function may send", "event eDone;\nfun Tell(m: machine, e: event) { send m, e; }\n" +
			"machine M { start state S { entry { announce eDone; Tell(this, eDone); } ignore eDone; } }\ninvariant one: forall (e: eDone) :: inflight e;", ""},
		{"clean", "event eGo;\nmachine Car { start state S { on eGo goto T; } state T { ignore eGo; } }\n" +
			"machine M { var c: Car; start state S { entry { send c, eGo; } } }", ""},
	} {
		prog, err := p.Parse(p.Source{Name: "l.p", Text: c.src})
		if err != nil {
			t.Fatalf("%s: %v", c.name, err)
		}
		var got []string
		for _, w := range prog.Warnings {
			got = append(got, w.Msg)
		}
		if c.want == "" && len(got) > 0 || c.want != "" && !slices.ContainsFunc(got, func(m string) bool { return strings.Contains(m, c.want) }) {
			t.Errorf("%s: warnings %q, want %q", c.name, got, c.want)
		}
	}
}
