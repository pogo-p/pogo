# `as` casts verify

P's verifier crashes on an `as` cast. pogo verifies it: `x as T` is `x` itself, checked to be a `T`, as in P's runtime.

```p
machine M {
    var n: int;
    start state S { entry { n = 1; } }
}
init-condition forall (m: M) :: m.n == 0;
invariant one_or_zero: forall (x: machine) :: x is M ==> (x as M).n <= 1;
```

P says `Not supported expr (...CastExpr)`. pogo verifies it ([full program](../../testdata/pogo/differences/cast.p)). `check` works in both
tools.

**Why:** P's checker runs casts, but its verifier has no case for them.
