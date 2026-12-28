// P's verifier crashes ("Not supported expr (...FunCallExpr)") on a function call inside an expression, which P's
// checker runs; it takes a call only as a statement or as the whole of `x = f(...)`. pogo verifies it.
// See docs/differences/verify-funcall.md.
machine M {
    var n: int;
    start state S {
        entry { if (Limit() > 0) { n = 1; } }
    }
    fun Limit(): int { return 1; }
}

init-condition forall (m: M) :: m.n == 0;
invariant one_or_zero: forall (m: M) :: m.n <= 1;

Proof P { prove one_or_zero; }
