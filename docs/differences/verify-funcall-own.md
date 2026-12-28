# `x = f()` on a machine's own function verifies

P's verifier fails on `x = f(...)` when `f` is the machine's own function, and checks nothing. pogo verifies it.

```p
machine M {
    var n: int;
    start state S { entry { var l: int; l = Limit(); if (l > 0) { n = 1; } } }
    fun Limit(): int { return 1; }
}
```

P says `Procedure expected 1 arguments but received 2.` pogo verifies it ([full program](../../testdata/pogo/differences/funcall-own.p)).
`check` works in both tools.

**Why:** a P bug: the code it generates passes the machine to `f` twice.

**To stay compatible with P:** make `f` a global function, or call it as a statement (`Limit();`). Both verify in P.
