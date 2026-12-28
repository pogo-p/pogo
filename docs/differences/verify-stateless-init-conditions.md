# Init conditions that read no state hint at an axiom

As in P, an `init-condition` is assumed only in the initial states, even one that's only about `pure` functions. pogo
adds a hint when that may be why a proof fails.

```p
pure isQuorum(q: set[machine]): bool;
init-condition forall (q: set[machine], s: set[machine]) ::
    isQuorum(q) && (forall (m: machine) :: m in q ==> m in s) ==> isQuorum(s);
```

A step proof that needs this times out, and pogo says:

```
hint: init conditions hold only at the start; quorum-monotone.p:8:16 read no state, so stated as axioms they would hold in every step
```

**What to do:** state it as an `axiom` instead, which holds in every step. pogo then verifies the
[full program](../../testdata/pogo/repros/quorum-monotone.p) in about 1 s.

**Why:** pogo doesn't assume such conditions in every step on its own, because doing so made heavy proofs slower or lose
their verdicts.

The hint appears when a step's result is unknown, its query calls a `pure` function without a body, and an init
condition also calls it while reading only such functions, machine kinds and constants.
