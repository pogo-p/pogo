# Where proofs over-approximate

Every P construct verifies, but some are approximated: pogo's proof allows more behaviours than P has. So a proof may
fail on a correct program, never the reverse.

This happens with:

- recursion, and loops that run past the unrolled iterations (`verify.unroll`);
- a `while` that waits or leaves the handler, after its first iteration;
- values kept across a `receive`. Invariants can't name what a waiting machine keeps;
- recursive pure functions more than four calls deep;
- `new M(...)`, which may be any machine of kind M, with any start argument;
- `format`, which may give any text. A trace in which it gives another than a run does says `NOT REPLAYED`;
- test params (any value of their type) and the order of `keys` and `values`.

A proof has every machine there from the start, so a machine whose start entry takes an argument may begin with one that no `new` gives:

```p
machine Client { start state S { entry (s: Server) { send s, eHello; } } }   // fails: 1. Client(1) enters S with null
```

**What to do:** send what the machine needs in an event, and say in an invariant what the event carries:

```p
send new Client(), eConfig, (server = s,);
invariant configs: forall (e: eConfig) :: inflight e ==> e.server != default(Server);
```

P has no invariants for `while`, so past the exact iterations pogo may know little more than what the loop's exit says.

In recursion deeper than `verify.unroll`, a function's arguments may be anything, except for what its first asserts say:

```p
fun shares(left: int, each: int) {
  assert each > 0;                      // without it, each may be 0 in the division
  if (left / each > 0) { shares(left - each, each); given = given + 1; }
}
```

**Why:** a proof has to cover any number of iterations and calls. **What to do:** give a `foreach` invariants, begin a
recursive function with an `assert` of what holds at every call, or raise `verify.unroll`.

The error "the verifier can't handle ..." names the construct and its position. No valid program should reach it, with one
exception, which P's verifier doesn't take either.

A proof may not call a `fun` that does more than compute. This covers invariants, other proof declarations, loop invariants
and quantifiers. Such a function asserts, assumes, assigns to a machine's variable, loops, calls itself or chooses.

**Why:** proofs assume invariants, and would assume with them what such a function claims or changes. **What to do:** write
it as a `pure` function, which may call itself.

[How these are encoded](../internals/verify.md#waiting-recursion-and-raised-events).
