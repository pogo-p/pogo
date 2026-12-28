# `$` and `$$` verify wherever they appear

P's verifier takes `$` only as a whole `if` condition, and `$$` nowhere. pogo verifies both anywhere: each is a fresh
boolean the step may choose either way.

```p
machine M {
    var b: bool;
    start state S { entry { b = $; } }
}
```

P says `Not supported expr (...NondetExpr)`. pogo verifies it ([full program](../../testdata/pogo/differences/nondet.p)). `check` works in
both tools.

**Why:** P's verifier only handles `$` directly inside an `if`.

**To stay compatible with P:** write `if ($) { b = true; } else { b = false; }`. There's no such workaround for `$$`,
which crashes P in either form.
