# Contradictory assumptions are reported

A proof proves anything if its assumptions contradict each other. P doesn't check for that. pogo does, and fails the
run with the verdict "contradictory".

It checks the axioms with the init-conditions, and each `prove` command's premises with its goals. Two of P's
tutorials fail this: see [tutorial-verdicts](tutorial-verdicts.md).

A clean result doesn't guarantee consistency: if the solver can't decide, the check passes. If cvc5 rejects every form
of the query, the check doesn't run and you get a warning.

One easy way to contradict yourself: a map read at a missing key gives one value per map type, whatever the map. So an
axiom like `fill(s, v)[i] == v` for every `i`, where `fill(s, v)` has only `s`'s keys, asks that one value to equal
every `v`. Axioms are in every check, so this makes every proof vacuous.

**Why:** a vacuous proof says nothing about your handlers. **What to do:** fix the clashing axioms, init-conditions or
invariants.

[How the check works](../internals/verify.md#the-contradiction-check).
