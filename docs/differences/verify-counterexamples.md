# What isn't proved comes with a counterexample

P's verifier names the obligation that failed and stops there. pogo also searches small worlds (a few machines) for a
way to break it.

You may get:

- **A trace:** steps from an initial state that break the invariant. pogo runs them to confirm them (`replayed`).
  `NOT REPLAYED` means it couldn't, so check them by hand. A trace marked as possibly unreachable went through a loop
  by its invariants. A replayed trace takes messages in the order that P delivers them, which a proof knows only from rules
  with [`before`](verify-before.md): without them, a rule that rests on that order has no trace, and isn't proved.
- **A counterexample to induction:** one step, from a state where the proof's invariants hold, that breaks one. That
  state may be unreachable: the proof needs a stronger invariant, or the model needs fixing.
- **"no counterexample"**, with where the solver gave up, if it did. It doesn't mean the invariant holds.

An invariant `forall (x...) :: P` is reported with the x where P fails.

**Why:** "unknown" alone doesn't say whether the model is broken or the proof is too weak.

**Settings** (`.pogo.yml`):

| Setting | Default |
|---|---|
| `verify.depth` | 10 |
| `verify.machines` (0 turns the search off) | 3 |
| `verify.messages` | 3 |
| `verify.search-timeout` | 10s |
| `verify.explore` | 1000000 states |
| `verify.explore-timeout` | 2m |
| `verify.initial` | 1024 |
| `verify.search-memory` | a quarter of available memory |

[How the search works](../internals/verify.md#counterexample-search-details).
