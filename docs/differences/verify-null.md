# `null` verifies

P's verifier crashes on the `null` literal. pogo verifies it, reading `null` as the machine no machine is, as P's
runtime does.

```p
machine M {
    var peer: machine;
    start state S { entry { peer = this; } }
}
init-condition forall (m: M) :: m.peer == null;
invariant self_or_null: forall (m: M) :: m.peer == m || m.peer == null;
```

P says `Not supported expr (...NullLiteralExpr)`. pogo verifies it ([full program](../../testdata/pogo/differences/null.p)). `check` works
in both tools.

**Why:** P's checker runs `null`, but its verifier has no case for it.
