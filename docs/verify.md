# pogo verify

> Experimental: we still find and fix bugs in it. `pogo verify` and the `verify` keys of `.pogo.yml` may change in any release. Check the
> same rule with [`pogo check`](check.md) too, and run your proofs again after an update.

`pogo verify` proves that your `invariant`s hold in every state the program can reach, with any number of machines.

```sh
pogo verify                   # prove everything under the current directory
pogo verify path/to/p         # one file or directory
pogo verify --proof Safety    # only this Proof block
pogo verify --dev --probe     # while writing a proof: quick, and suggests missing facts
```

It exits 1 when something isn't proved. Time limits and the rest are set in [`.pogo.yml`](config.md).

## Reading the result

- **`verified`**: every invariant is proved.
- **`COUNTEREXAMPLE`**: an invariant can break, and the steps show how. Fix the program, or the invariant. If it says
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
  So a rule that holds in every run can have a counterexample here. It says `NOT IN P'S ORDER` when it takes a message before an
  earlier one of the same sender. That can be missing where a state ignored the earlier one, where another machine sent an equal message,
  and in a trace marked `NOT REPLAYED`. It never looks at the order of messages from different senders. `pogo check -x` on a test keeps P's
  order, but doesn't look at invariants: state the rule in an `assert` or a spec.
- A proof says nothing about what must happen in the end. For a spec's `hot` states, use `pogo check`.
- pogo is stricter than P: six of P's ten verification tutorials
  [don't verify as P ships them](differences/tutorial-verdicts.md).
- pogo adds a few things to P's proof language, such as [`started`](differences/verify-started.md),
  [`waiting`](differences/verify-waiting.md) and [`visited` and `old`](differences/verify-foreach-visited-old.md).

## More

[How verify works](how-verify-works.md), with cvc5 inside the binary. [Every detail](internals/verify.md): from P to the solver's questions, and how it searches for counterexamples.
