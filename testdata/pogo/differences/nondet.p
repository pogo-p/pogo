// P's verifier crashes ("Not supported expr (...NondetExpr)") on `$` anywhere but alone as an if condition, and on
// `$$` everywhere; P's checker runs both. pogo verifies it. See docs/differences/verify-nondet.md.
machine M {
    var b: bool;
    start state S {
        entry { b = $; }
    }
}

invariant either: forall (m: M) :: m.b || !m.b;

Proof P { prove either; }
