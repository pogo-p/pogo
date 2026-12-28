# Operands are read from left to right

An operand keeps the value it had when a later operand's call changes the variable it came from. P reads a variable next
to an operator last, after the calls on the other side.

```p
machine Main {
    var n: int;
    fun next(): int { n = n + 1; return n; }
    start state S { entry { assert n != next(); } }
}
```

pogo compares 0 with 1, so the assert holds, in `check` and in `verify`. P compares 1 with 1 and reports a bug
([full program](../../testdata/pogo/differences/operand-order.p)).

**Why:** P isn't consistent here. `n * 10 + next()`, `(n, next())` and `f(n, next())` read `n` before the call, but
`n != next()` reads it after, and so does `q[push()]` when `push` changes `q`. pogo has one rule. Where the order matters,
put the call in a statement of its own: then both tools agree.
