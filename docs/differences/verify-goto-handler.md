# `on e goto S` handlers verify

P's verifier crashes on a machine with an `on e goto S` handler. pogo verifies it as written.

```p
start state S {
    entry { send this, eGo; }
    on eGo goto T;
}
state T { entry { n = n + 1; } }
```

P says `Not supported handler (...EventGotoState)` ([full program](../../testdata/pogo/differences/goto-handler.p)). `check` works in both
tools.

**Why:** P's compiler and checker accept the handler, but its verifier has no case for it.

**To stay compatible with P:** write `on eGo do { goto T; }`, which means the same and verifies in both.
