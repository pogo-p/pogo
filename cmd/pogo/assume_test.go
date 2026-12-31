package main

import (
	"slices"
	"testing"
)

// TestVerifyAssume: a run past an assume that doesn't hold is outside the model, to the proof and to either search.
func TestVerifyAssume(t *testing.T) {
	proof, explored := vset("strategy=proof", "timeout=1s"), vset("strategy=search", "machines=1")
	solved := withVerify(slices.Clone(explored), []string{"explore=0", "depth=2"})
	const body, spec = "/* body */", "/* spec */"
	const breaks, checked = "assertion breaks after ", "\nnot verified, but model-checked: "
	vs := []variant{
		{"a failure before it, proof", body, "assert x == 1; assume false;", proof, 1, "not verified"},
		{"a failure before it, explored", body, "assert x == 1; assume false;", explored, 1, breaks},
		{"a failure before it, solved", body, "assert x == 1; assume false;", solved, 1, breaks},
		{"a failure before it in one branch, solved", body, "if ($) { assert x == 1; } assume x == 1;", solved, 1, breaks},
		{"in a spec's start", spec, "assume false;", explored, 1, "search checked nothing"},
		{"in a spec's start, failing before it", spec, "assert false; assume false;", explored, 1, breaks},
		{"in a spec's start, failing before it, solved", spec, "assert false; assume false;", solved, 1, breaks},
		{"in check", body, "assume x == 1;", []string{"check"}, 1, "assumption failed"},
	}
	for _, c := range []struct {
		name, code string
		holds      bool
	}{
		{"a failure after it", "assume x == 1; assert false;", true},
		{"one that holds", "assume x == 0; assert false;", false},
		{"of the choices", "i = choose(3); assume i > 0; assert i > 0;", true},
		{"of the choices, too few", "i = choose(3); assume i > 0; assert i > 1;", false},
		{"in a function", "no(); assert false;", true},
		{"in one branch", "if ($) { no(); } assert false;", false},
		{"in a handler", "send this, eGo, 1;", true},
		{"in a handler, not for this one", "send this, eGo, 2;", false},
		{"in a spec", "announce eTell, 1; assert false;", true},
		{"in a spec, not for this one", "announce eTell, 2; assert false;", false},
	} {
		if c.holds {
			vs = append(vs, variant{c.name + ", explored", body, c.code, explored, 1, checked},
				variant{c.name + ", solved", body, c.code, solved, 1, "no counterexample for "})
			continue
		}
		vs = append(vs, variant{c.name + ", proof", body, c.code, proof, 1, "not verified"},
			variant{c.name + ", explored", body, c.code, explored, 1, breaks}, variant{c.name + ", solved", body, c.code, solved, 1, breaks})
	}
	runVariants(t, `
event eGo: int; event eTell: int;
machine M { var x: int;
  start state S { entry { var i: int; /* body */ } on eGo do (n: int) { assume n == 2; assert x == 1; } }
  fun no() { assume false; }
}
spec Told observes eTell { start state T { entry { /* spec */ } on eTell do (n: int) { assume n == 2; } } }
init-condition forall (m: M) :: m.x == 0;
invariant zero: forall (m: M) :: m.x == 0;
test t [main=M]: { M };
`, vs)
}
