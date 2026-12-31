package main

import "testing"

// TestVerifyLoopOldBound: in a loop's invariant, old(x) may read a machine or value that a quantifier around it binds.
func TestVerifyLoopOldBound(t *testing.T) {
	proof, search := vset("strategy=proof", "timeout=2s"), vset("strategy=search", "machines=2", "explore=0", "depth=3")
	rule := func(name, r string, args []string, code int, want string) variant {
		return variant{name, "RULE", r, args, code, want}
	}
	holds := func(name, r string) variant { return rule(name, r, proof, 0, "\nverified: ") }
	breaks := func(name, r string) variant { return rule(name, r, proof, 1, "not verified") }
	const others, same = "forall (m: M) :: m != this ==> m.x == old(m.x)", "forall (m: M) :: m.x == old(m.x)"
	runVariants(t, `
pure plus(m: M, n: int): int = m.x + n;
machine M { var x: int; var at: map[int, int];
  start state S { entry { var i: int; var s: set[int]; s += (4); x = 1;
    foreach (i in s) invariant RULE; { x = x + 1; at[i] = x; }
    x = 0; } }
}
init-condition forall (m: M) :: m.x == 0;
invariant zero: forall (m: M) :: m.x == 0;
`, []variant{
		holds("the other machines", others),
		breaks("all machines", same),
		holds("as the loop began", "forall (m: M) :: m == this ==> old(m.x) == 1"),
		breaks("before the handler", "forall (m: M) :: old(m.x) == 0"),
		holds("a value", "forall (k: int) :: k in old(at) ==> k in at && (k in s || at[k] == old(at[k]))"),
		breaks("a value that changes", "forall (k: int) :: k in old(at) ==> k in at && at[k] == old(at[k])"),
		holds("a quantifier in it", "forall (m: M) :: old(exists (o: M) :: o == m && o.x == m.x)"),
		holds("the same name in it", "forall (m: M) :: m != this ==> old(forall (m: M) :: m == this ==> m.x == 1)"),
		holds("a pure function", "forall (m: M, n: int) :: m != this ==> plus(m, n) == old(plus(m, n))"),
		breaks("a pure function that changes", "forall (m: M, n: int) :: plus(m, n) == old(plus(m, n))"),
		rule("the other machines, run", others, search, 1, "no counterexample"),
	})
}
