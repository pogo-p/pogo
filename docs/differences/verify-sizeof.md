# `sizeof` verifies

P's verifier crashes on `sizeof`. pogo verifies it: a set's cardinality, a map's key count, a seq's length.

```p
var s: set[int];
on eAdd do { s += (1); }

invariant only_one: forall (m: M, x: int) :: x in m.s ==> x == 1;
invariant at_most_one: forall (m: M) :: sizeof(m.s) <= 1;
```

P says `Not supported expr (...SizeofExpr)`. pogo verifies it ([full program](../../testdata/pogo/differences/sizeof.p)). `check` works in
both tools.

**Why:** P's compiler and checker accept `sizeof`, but its verifier has no case for it.
