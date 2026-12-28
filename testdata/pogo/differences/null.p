// P's verifier crashes ("Not supported expr (...NullLiteralExpr)") on `null`, which P's checker runs. pogo verifies
// it. See docs/differences/verify-null.md.
machine M {
    var peer: machine;
    start state S {
        entry { peer = this; }
    }
}

init-condition forall (m: M) :: m.peer == null;
invariant self_or_null: forall (m: M) :: m.peer == m || m.peer == null;

Proof P { prove self_or_null; }
