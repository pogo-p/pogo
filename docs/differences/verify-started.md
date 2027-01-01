# `started m` says a machine ran its start entry

pogo adds `started m` to proofs; P has nothing like it. It's true unless a `goto` into the start state of `m`'s machine
is in flight to `m`.

```p
invariant promise_started: forall (e: ePromise) :: sent e ==> started e.acceptor;
```

**Why:** a proof step may assume a state where a machine has sent messages but its start entry hasn't run. The entry's
reset (say `highestPrepare = -1`) then breaks invariants about those messages. That state can't happen, and `started`
lets you say so: with the invariant above, an acceptor that hasn't started has promised nothing.

- It only reads the state and adds no assumption, so it can't make a proof unsound.
- It's an error where `m` may be a machine that some `goto` sends back into its start state.
- It isn't a keyword: a variable called `started` still works, and `started(x)` is a call.

**To stay compatible with P:** P's compiler rejects a file with `started m` in it, and here is
[why pogo adds it](README.md#why-pogo-may-add-to-ps-proofs). Keep such rules in a file that you don't give to P.
