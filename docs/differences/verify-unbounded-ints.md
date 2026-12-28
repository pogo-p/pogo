# Proofs treat `int` as unbounded, runs wrap at 64 bits

P's `int` is a 64-bit integer that wraps on overflow. `pogo verify` treats it as a mathematical integer that never
overflows. So a proof can hold while a run overflows and breaks the invariant.

For example, a handler does `den = 2 * den` and the invariant is `den >= 1`. It proves. A run that doubles often enough
wraps `den` and breaks it.

`pogo check` and the explicit counterexample search wrap at 64 bits like P, so they can find an overflow the proof
misses.

**Why:** the solver reasons over mathematical integers. **What to do:** if overflow matters, bound the values with an
invariant (for example `den < 1 << 62`) and prove that too.
