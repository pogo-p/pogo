# Function calls inside expressions verify

P's verifier takes a function call only as a statement (`f();`) or as the whole of `x = f(...)`. pogo verifies a call
anywhere.

```p
machine M {
    var n: int;
    start state S { entry { if (Limit() > 0) { n = 1; } } }
    fun Limit(): int { return 1; }
}
```

P says `Not supported expr (...FunCallExpr)`. pogo verifies it ([full program](../../testdata/pogo/differences/funcall.p)). A global `Limit`
crashes P the same way. `check` works in both tools.

**Why:** P's verifier turns a call into a procedure call, which its backend allows only as a statement.

`x = f()` also fails in P when `f` is the machine's own function: see [verify-funcall-own](verify-funcall-own.md).
