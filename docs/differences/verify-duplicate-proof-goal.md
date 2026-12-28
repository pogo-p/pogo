# Two `Proof` blocks may prove the same goal

P's verifier crashes when two `Proof` blocks prove the same goal. pogo checks each block's commands on their own.

```p
invariant nonneg: forall (m: M) :: m.n >= 0;
Proof A { prove nonneg; }
Proof B { prove nonneg; }
```

P says `An item with the same key has already been added.` pogo verifies it
([full program](../../testdata/pogo/differences/duplicate-proof-goal.p)).

**Why:** a P bug: it names its query files after the goals, not the block, so the two blocks collide.

**To stay compatible with P:** check one block at a time with `p compile --proof-blocks A`.
