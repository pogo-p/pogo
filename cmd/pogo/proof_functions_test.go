package main

import (
	"slices"
	"testing"
)

// TestVerifyProofFunctions: a function that a proof calls only computes: one that asserts, assumes, assigns, loops, calls itself or
// chooses would have verify assume what nothing proves. check, which runs no proof, takes them.
func TestVerifyProofFunctions(t *testing.T) {
	const inv, code, loop = "invariant c: true;", "assert k == 9;", "invariant true;"
	proof, all := vset("strategy=proof", "timeout=5s"), []string{"check", "-x"}
	refusal := func(name, old, with, why string) variant {
		return variant{name, old, with, proof, 3, "the verifier can't handle a proof calling " + why + ": write it as a pure function"}
	}
	refused := func(name, old, with, why string) []variant {
		return []variant{refusal(name, old, with, why), {name + ", run", old, with, all, 0, "proven"}}
	}
	verified := func(name, old, with string) variant { return variant{name, old, with, proof, 0, "\nverified: "} }
	runVariants(t, `
event eX: int;
spec P observes eX { var v: int; start state S { on eX do (n: int) { v = v + 1; } } }
machine M {
  var k: int; var s: seq[int];
  start state S {
    entry { var i: int; s += (0, 1); k = 9; foreach (i in s) invariant k == 9; invariant true; { } assert k == 9; announce eX, 1; }
    ignore eX;
  }
  fun zero(): bool { k = 0; return true; }
  fun first(): bool { s[0] = 4; return true; }
  fun nine(): bool { return k == 9; }
  fun pick(): bool { return $; }
}
fun plus(n: int): int { var m: int; m = n; if (n < 0) { m = 0; } else { m = m + 1; } return m; }
fun twice(n: int): int { return plus(plus(n)); }
fun small(n: int): bool { assert n < 5, "small"; return true; }
fun given(n: int): bool { assume n < 5; return true; }
fun within(n: int): bool { return n < 0 || small(n); }
fun sum(q: seq[int]): int { var i: int; var t: int; foreach (i in q) { t = t + i; } return t; }
fun count(n: int): int { var i: int; while (i < n) { i = i + 1; } return i; }
fun down(n: int): int { if (n > 0) { return down(n - 1); } return 0; }
fun even(n: int): bool { if (n <= 0) { return n == 0; } return odd(n - 1); }
fun odd(n: int): bool { if (n <= 0) { return false; } return even(n - 1); }
pure any3(n: int): bool;
init-condition P.v == 0;
invariant c: true;
Proof { prove c; prove default; }
test tc [main=M]: assert P in { M };
`, slices.Concat(
		[]variant{
			verified("computes", inv, "invariant c: plus(P.v) == plus(P.v) && twice(3) == 5;"),
			verified("computes, for all", inv, "invariant c: forall (m: M) :: plus(m.k) >= 0;"),
			verified("computes, in a loop", loop, "invariant nine() && plus(1) == 2;"),
			verified("computes, in a pure function", inv, "pure two(n: int): int = twice(n); invariant c: two(3) == 5;"),
			verified("computes, in an assert's quantifier", code, "assert forall (m: M) :: plus(k) == 10;"),
			verified("asserts, in the code", code, "assert small(k - 5) && down(1) == 0;"),
			// check doesn't run a quantifier
			refusal("asserts, in an assert's quantifier", code, "assert forall (m: M) :: small(k); assert k < 5;", "small, which asserts or assumes"),
			refusal("assumes, in an assert's quantifier", code, "assert forall (m: M) :: given(k); assert k < 5;", "given, which asserts or assumes"),
			refusal("assigns, in an assume's quantifier", code, "assume forall (m: M) :: zero(); assert k == 0;", "zero, which assigns to a machine's variable"),
		},
		refused("asserts", inv, "invariant c: small(P.v);", "small, which asserts or assumes"),
		refused("assumes", inv, "invariant c: given(P.v);", "given, which asserts or assumes"),
		refused("asserts, for all", inv, "invariant c: forall (m: M) :: small(P.v);", "small, which asserts or assumes"),
		refused("asserts, inside", inv, "invariant c: within(P.v);", "within, which asserts or assumes"),
		refused("asserts, in a pure function", inv, "pure tiny(n: int): bool = small(n); invariant c: tiny(P.v);", "small, which asserts or assumes"),
		refused("asserts, in an init condition", inv, "init-condition small(P.v); invariant c: true;", "small, which asserts or assumes"),
		refused("asserts, in an axiom", inv, "axiom small(9); invariant c: true;", "small, which asserts or assumes"),
		refused("asserts, in a loop", loop, "invariant forall (m: M) :: small(9);", "small, which asserts or assumes"),
		refused("assigns, in a loop", loop, "invariant zero();", "zero, which assigns to a machine's variable"),
		refused("assigns an element, in a loop", loop, "invariant first();", "first, which assigns to a machine's variable"),
		refused("chooses, in a loop", loop, "invariant pick() || k == 9;", "pick, which makes a nondeterministic choice"),
		refused("loops", inv, "invariant c: sum(default(seq[int])) == 0;", "sum, which loops"),
		refused("loops while", inv, "invariant c: count(P.v) >= 0;", "count, which loops"),
		refused("loops, in a loop", loop, "invariant sum(s) == sum(s);", "sum, which loops"),
		refused("calls itself", inv, "invariant c: down(P.v) == 0;", "down, which calls itself"),
		refused("calls itself, in a loop", loop, "invariant down(3) == 0;", "down, which calls itself"),
		refused("calls itself through another", inv, "invariant c: even(P.v) || odd(P.v);", "even, which calls itself"),
	))
}
