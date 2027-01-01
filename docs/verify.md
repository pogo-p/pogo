# pogo verify

> Experimental: we still find and fix bugs in it. `pogo verify` and the `verify` keys of `.pogo.yml` may change in any release. Check the
> same rule with [`pogo check`](check.md) too, and run your proofs again after an update.

`pogo verify` proves that your `invariant`s hold in every state the program can reach, with any number of machines.

```sh
pogo verify                   # prove everything under the current directory
pogo verify path/to/p         # one file or directory
pogo verify --proof Safety    # only this Proof block
pogo verify --dev --probe     # while writing a proof: quick, and suggests missing facts
pogo verify --fail-fast       # stop at the first counterexample
```

With `--fail-fast` the rest has no verdict (`not checked`), and which counterexample comes first can differ from run to run. Run once without
it at the end.

It exits 1 when something isn't proved. Time limits and the rest are set in [`.pogo.yml`](config.md).

## Reading the result

- **`verified`**: every invariant is proved.
- **`COUNTEREXAMPLE`**: a rule can break, and the steps show how. Fix the program, or the rule. If it says
  `NOT REPLAYED`, pogo couldn't run those steps to confirm them, so check them by hand.
- **`unknown`**: the solver couldn't decide. Most often the proof lacks a fact.

## When an invariant is unknown

Run `pogo verify --dev --probe`. It tries likely facts and names one that completes the proof:

```text
shop.p:30:11: initial states: invariant chargedOnce (unknown: ...)
     hint: proved when assuming init-condition forall (b: Bank) :: b.charges == default(int); add it if every run starts so
```

Add the hint to your program if it's true. A hinted `invariant` has to be proved as well. When nothing is left unknown,
run once without `--dev`: its short time limits make slow proofs look unknown.

Common missing facts:

- **Where variables start.** A proof lets every variable start with any value, unless an `init-condition` says otherwise.
- **That a machine isn't null**, or is of the kind you expect.
- **What a loop keeps true.** Give the loop its own `invariant`.

If no fact is missing, give each `prove` a short `using` list, or raise `verify.timeout`. [Tuning](tuning.md) says which
setting helps with what.
[More ways to help the solver](internals/verify.md#when-cvc5-needs-help).

## Good to know

- A proof treats `int` as [unbounded](differences/verify-unbounded-ints.md), but P's wraps at 64 bits, so overflow isn't
  covered.
- A proof takes the messages to a machine in any order, as P's verifier does, but a run delivers them in the order they were sent.
  So a rule that rests on that order stays unproved, until another rule says what was sent first, with
  [`before`](differences/verify-before.md). A counterexample from the start keeps the order, unless it says `NOT REPLAYED`.
- An invariant says nothing about what must happen in the end. That is for a `hot` state of a `spec`, and a
  [`measure`](differences/verify-measure.md) proves that the spec leaves it. Without one, verify only looks for a run of a few machines
  that [ends in a `hot` state](differences/verify-hot-states.md), and `pogo check` looks further.
- pogo is stricter than P: six of P's ten verification tutorials
  [don't verify as P ships them](differences/tutorial-verdicts.md).
- pogo adds a few things to P's proof language, such as [`started`](differences/verify-started.md),
  [`waiting`](differences/verify-waiting.md), [`before`](differences/verify-before.md), [`measure`](differences/verify-measure.md) and
  [`visited` and `old`](differences/verify-foreach-visited-old.md).

## More

[How verify works](how-verify-works.md), with cvc5 inside the binary. [Every detail](internals/verify.md): from P to the solver's questions, and how it searches for counterexamples.
