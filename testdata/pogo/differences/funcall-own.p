// P's verifier rejects its own UCLID5 code ("Procedure expected 1 arguments but received 2") for `x = f()` on a
// machine's own function, which P's checker runs. pogo verifies it. See docs/differences/verify-funcall-own.md.
machine M {
    var n: int;
    start state S {
        entry { var l: int; l = Limit(); if (l > 0) { n = 1; } }
    }
    fun Limit(): int { return 1; }
}

init-condition forall (m: M) :: m.n == 0;
invariant one_or_zero: forall (m: M) :: m.n <= 1;

Proof P { prove one_or_zero; }
