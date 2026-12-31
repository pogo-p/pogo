package main

import "testing"

// TestVerifyNullEvent: the proof and the search take a state's `on null`, whenever the machine is idle.
func TestVerifyNullEvent(t *testing.T) {
	const does, rule = "on null goto T;", "m is S"
	proof, search := vset("strategy=proof", "timeout=2s"), vset("strategy=search", "machines=1")
	solver := vset("strategy=search", "machines=1", "explore=0")
	holds := func(name, old, with string) variant { return variant{name, old, with, proof, 0, "\nverified: "} }
	breaks := func(name, old, with string) variant { return variant{name, old, with, proof, 1, "M.S on null: "} }
	runVariants(t, `
event eX; event eGo;
machine M { var n: int; var got: any;
  start state S { entry { send this, eX; } on null goto T; defer eX; on eGo do { } }
  state T { on eX goto S; on eGo do { } }
}
init-condition forall (m: M) :: m.n == 0 && m.got == null;
invariant kept: forall (m: M) :: m is S;
invariant noGo: forall (e: eGo) :: sent e ==> false;
Proof { prove kept; prove noGo; prove default; }
`, []variant{
		breaks("a goto", does, does),
		{"a goto, run", does, does, search, 1, "M(1) in S takes the null event"},
		{"a goto, by the solver", does, does, solver, 1, "in S takes the null event"},
		holds("never", does, ""),
		breaks("a handler", does+" defer eX; on eGo do { } }\n  state T { on eX goto S; on eGo do { } }\n}\ninit-condition forall (m: M) :: m.n == 0 && m.got == null;\ninvariant kept: forall (m: M) :: m is S;",
			"on null do { n = 1; } defer eX; on eGo do { } }\n}\ninit-condition forall (m: M) :: m.n == 0 && m.got == null;\ninvariant kept: forall (m: M) :: m.n == 0;"),
		breaks("a failure in it", does, "on null do { assert n == 1; }"),
		{"a failure in it, run", does, "on null do { assert n == 1; }", search, 1, "assertion breaks after 2 steps"},
		holds("its payload", does, "on null do (x: any) { got = x; assert x == null; }"),
		breaks("its payload is null", does, "on null do (x: any) { got = x; assert x != null; }"),
		{"a goto's payload", "state T { on eX", "state T { entry (x: any) { assert x != null; } on eX", search, 1, "assertion breaks after 3 steps"},
	})
	runVariants(t, `
event eX; event eGo;
machine M { var n: int;
  start state S { entry { n = 1; } on null do { BODY } defer eX, eGo; }
}
init-condition forall (m: M) :: m.n == 0;
invariant kept: forall (m: M) :: m.n != 2;
Proof { prove kept; prove default; }
`, []variant{
		holds("nothing", "BODY", ""),
		holds("only after the entry", "BODY } defer eX, eGo; }\n}\ninit-condition forall (m: M) :: m.n == 0;\ninvariant kept: forall (m: M) :: m.n != 2;",
			"if (n == 0) { n = 2; } } defer eX, eGo; }\n}\ninit-condition forall (m: M) :: m.n == 0;\n"+
				"invariant kept: forall (m: M) :: m.n != 2 && (started m ==> m.n != 0);"),
		breaks("again and again", "BODY", "if (n == 1) { n = 3; } else { n = 2; }"),
		{"not in a receive", "BODY", "assert n != 3; n = 3; receive { case eGo: { } } n = 1;", search, 1, "\nmodel-checked: "},
		holds("with a receive", "BODY", "receive { case eGo: { } }"),
		{"not once halted", "BODY", "if (n == 3) { n = 2; } n = 3; raise halt;", search, 1, "\nmodel-checked: "},
	})
	// R takes the null event before the last message, which S sends after its first, gets there
	const early = `
event eA; event eB; event eE;
machine R { start state S { defer eE; on eB goto T; } state T { on null goto Bad; on eE goto S; }
  state Bad { entry { assert false; } ignore eE, eB; } }
`
	runVariants(t, early+`
machine Main { start state I { entry { var x: X; var r: R; r = new R(); x = new X(r); new S((x = x, r = r)); } } }
machine S { start state S { entry (w: (x: X, r: R)) { send w.x, eA; send w.r, eE; } } }
machine X { var r: R; start state S { entry (dst: R) { r = dst; } on eA do { send r, eB; } } }
test t [main=Main]: { Main, S, X, R };
`, []variant{{"before a message comes, in check", "", "", []string{"check", "-x"}, 1, "assertion failed"}})
	runVariants(t, early+`
machine S { var x: X; var r: R; start state S { entry { send x, eA; send r, eE; } } }
machine X { var r: R; start state S { on eA do { send r, eB; } } }
init-condition forall (s: S) :: s.x is X && s.r is R && s.x.r == s.r;
invariant good: forall (r: R) :: !(r is Bad);
`, []variant{{"before a message comes", "", "", vset("strategy=search", "machines=3"), 1, "in T takes the null event"}})
}
