// P's verifier crashes ("Not supported handler (...EventGotoState)") on `on eGo goto T`. pogo verifies it.
// See docs/differences/verify-goto-handler.md.
event eGo;

machine M {
    var n: int;
    start state S {
        entry { send this, eGo; }
        on eGo goto T;
    }
    state T {
        entry { n = n + 1; }
    }
}

init-condition forall (m: M) :: m.n == 0;
invariant nonneg: forall (m: M) :: m.n >= 0;

Proof P { prove nonneg; }
