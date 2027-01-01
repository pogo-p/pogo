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
[A proof in P](../../testdata/pogo/reductions/measure.p) of that last step is part of pogo's tests.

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
- A measure is a goal like an invariant: `prove finishes using busy;` in a `Proof`. `prove *` proves it too, `using *` leaves it out, as
  nothing else may rest on it.
- The search for counterexamples looks for a run to a state where no message that fits can be taken, or a number is below 0. It doesn't look
  for one that breaks another row.
- `pogo check` skips measures: it looks for runs that stay hot by itself.
- `measure` isn't a keyword: a variable called `measure` still works.

**To stay compatible with P:** P's compiler rejects a file with a `measure`. Keep measures in a file of their own that only pogo reads.
