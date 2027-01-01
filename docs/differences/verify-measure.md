# `measure` proves that a spec leaves its hot states

P's verifier proves rules about every state, and nothing about what must happen in the end. pogo adds a declaration for that, next to
`invariant`:

```p
measure finishes for Finishes: (worker().left) by (e: event) :: e is eStep;
```

It says why spec `Finishes` can't stay hot: the worker's `left` goes down, and as long as there is work, an `eStep` on its way takes it
further down. Here is [the whole program](../../testdata/pogo/differences/measure.p). Once the measure is proved, no run stays hot, with any
number of machines: none ends in a `hot` state, and none goes on for ever through `hot` states without a `cold` one.

- **`for S`** names a spec with a `hot` state.
- **The numbers** are of type `int`, or `bool` with false below true. The first counts most, as in `(rounds, left)`: when `rounds` goes down,
  `left` may start anew.
- **`by (e: event) :: ...`** says which messages on their way bring the numbers down. Without it, all of them do.

## What it gives you

Invariants say that nothing wrong happens, and can't say that the work gets done. Let the worker do nothing now and then, with
`if ($) { left = left - 1; }`, and it may go round for ever, though every invariant still holds:

| | Says of that worker |
|---|---|
| The invariants alone | Proved, with a warning that nothing shows that `Finishes` leaves its hot states |
| `pogo check -x` | The run that goes round, for the machines of its `test` |
| The measure | Not proved: `taking a message that fits lowers a number`, at the handler that may not |

- **It holds for every size.** The proof is the same whether `left` begins at 3 or at a million, and for any number of machines. `pogo check`
  takes each step of a run, for the machines of its `test`, up to `check.max-steps`.
- **It settles the question.** Verify then has no run to look for that stays hot, and nothing to warn of.
- **It points at the cause.** When it isn't proved, you get the step that brings the end no nearer.

## Why pogo may add it to P

- **No P program changes.** In P no declaration begins with a name, so P's compiler accepts no file with a `measure`, and adding it changes the
  meaning of none that it accepts. `measure` isn't a keyword either: a variable called `measure` still works.
- **The program stays the same without it.** A measure is only proved, never run. Take it out, and the machines, specs and tests do what they
  did.
- **The question is P's own.** `hot` and `cold` are part of P, whose checker looks for runs that stay hot. P's verifier leaves them out, and
  a measure proves of every run what the checker asks.
- **It lets nothing wrong through.** A measure is one thing more to prove, and a wrong one fails. Why the rule is enough is
  [proved in P](../../testdata/pogo/reductions/measure.p), and pogo's tests compare it with every run of random programs.

**To stay compatible with P:** give P the files without a measure. P's compiler rejects a file that has one, as P's checker does with
each file that has a `pure` or an `invariant`, so a proof goes in a file of its own anyway.

## How it's proved

**What is proved**, of every step, as long as the spec was hot and not cold since:

| | Why |
|---|---|
| While the spec is hot, a message that fits `by` is on its way, and its machine can take it | Somebody has something to do |
| The first number that changes goes down, and no `int` is below 0 | It can't go on for ever |
| Taking a message that fits lowers a number | It does some of the work |
| A step that changes no number leaves each other message that fits on its way, and its machine able to take it | The work isn't lost |
| No handler runs for ever, by a loop, by a function that calls itself, or by entries whose `goto`s go round | Its machine takes nothing more |

This rules out a run that stays hot. Its numbers would stop changing at some point, and the message there is after that would never be taken.
But each machine that has something to take gets its turn, and takes what was sent first, so it is taken.

**When it isn't proved**, the result names the step and the row that is missing:

- **Taking a message that fits lowers a number:** often a message goes from one machine to the next. Say so with another number:
  `(client().left, exists (e: eAsk) :: inflight e)` goes down when the server takes `eAsk`, and again when the client takes the answer.
- **The first number that changes goes down:** a state that is neither `hot` nor `cold` doesn't cool a spec, as in `pogo check`. Declare
  `cold` where nothing is owed any more.
- **A message that fits can be taken:** these don't count as messages that will be taken:
  - one to a machine of a kind that may halt;
  - the start of a machine that a `new` makes. Have its maker send it an event.
- **A loop is over after N iterations:** verify follows a loop for `verify.unroll` iterations, and can't tell whether it ends later. Use
  `foreach`, or send an event for each round.

More to know:

- It rests on fairness: a machine that can always take a step takes one, as in `pogo check`. A choice with `$` is never fair, so a
  measure has to hold whichever way it goes.
- A measure is a goal like an invariant: `prove finishes using busy;` in a `Proof`. `prove *` proves it too. `using *` leaves it out; a rule
  that rests on it names it, and may take as true that while the spec is hot, a message that fits can be taken.
- The search for counterexamples looks for a run to a state where no message that fits can be taken, or a number is below 0. It doesn't look
  for one that breaks another row.
- `pogo check` skips measures: it looks for runs that stay hot by itself.
