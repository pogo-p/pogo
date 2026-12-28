# Verdicts come from cvc5, and unknown is not proved

P's verifier uses a different backend and solver. pogo runs the bundled cvc5, so the same proof can come back unknown
in one tool and proved in the other.

`unknown` means the solver gave up or timed out. It fails the run. A false invariant usually shows as unknown, not as
a counterexample, so pogo [searches for one](verify-counterexamples.md) separately.

**Why:** logic with quantifiers over infinite sorts is undecidable. **What to do:** see
[when an invariant is unknown](../verify.md#when-an-invariant-is-unknown). The time limit is `verify.timeout`.

## Time limits

cvc5 can overrun its own time limit while simplifying a large query. pogo kills a solver that runs 1 s past twice its
limit, and the answer is unknown.

The repro is `loopChain` in [internal/smt/smt_test.go](../../internal/smt/smt_test.go) (`TestOverdue`).
[More](../internals/verify.md#time-limits).
