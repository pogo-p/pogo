# Where proofs over-approximate

Every P construct verifies, but some are approximated: pogo's proof allows more behaviours than P has. So a proof may
fail on a correct program, never the reverse.

This happens with:

- recursion, and loops that run past the unrolled iterations (`verify.unroll`);
- a `while` that waits or leaves the handler, after its first iteration;
- values kept across a `receive`. Invariants can't name what a waiting machine keeps;
- recursive pure functions more than four calls deep;
- `new M(...)`, which may be any machine of kind M, with any start argument;
- test params (any value of their type) and the order of `keys` and `values`.

P has no invariants for `while`, so past the exact iterations pogo may know little more than what the loop's exit says.

**Why:** a proof has to cover any number of iterations and calls. **What to do:** give a `foreach` invariants, or raise
`verify.unroll`.

The error "the verifier can't handle ..." names the construct and its position. No valid program should reach it.

[How these are encoded](../internals/verify.md#waiting-recursion-and-raised-events).
