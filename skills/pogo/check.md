# Check a P model

```sh
pogo check path/to/model          # each test in 1,000 random orders: quick, while you write
pogo check -x path/to/model       # every order: the answer
pogo check -x -t oneOrder .       # only the test of that name
pogo check --coverage .           # which states and handlers no test reached
```

It exits 1 on a bug. No P file yet? `pogo skill modeling`.

## What it says

| pogo prints | It means | Do |
|---|---|---|
| `BUG` | this order of events breaks a rule | read the trace, below |
| `proven: every schedule explored to its end` | no order of this test has a bug | break the model on purpose once: a bug must show up |
| `proven within limits` | the same, but the model says itself that it leaves cases out | tell the user which |
| `1000 schedules, no bug` | none in the orders it tried | run it with `-x` |
| `tested, not proven: ...` | the search was cut, for the reason it gives | see "It doesn't finish" |
| `entered 1 of 2 states ...` | the test never gets there | add what is missing to the test |
| `can't handle event eGo in state S` | the event came in a state that doesn't mention it | decide with the code what should happen: `on`, `defer` or `ignore` |
| `ended in hot state` | nothing moves any more, and what must happen in the end hasn't | find who should have moved |
| `can loop forever through hot states` | the machines go round and never get there | the trace shows the round |
| `deadlock: M(1) is blocked in receive` | it waits for an event that nobody will send | find who should have sent it |

## Read a trace

The line `trace: pogo-out/trace-<test>.txt` names the file, in the directory you run pogo in. A later bug of a test with the same name
overwrites it. pogo-out/ belongs in `.gitignore`.

1. Check each step against the code. If the code can't do that, the model is wrong: correct it and run again. Don't report that bug.
2. If it can, retell the steps in the code's terms, with its functions and lines. `Client(3)` is only a number: say "the first client".
3. The trace doesn't show what `$` chose. If the next steps don't tell, add a `print "the answer is lost";` to the model: the trace has it.
4. Propose the fix, put it in the model, and run `pogo check -x` again before you call it a fix.

`pogo check --seed <n> -t <test>` runs a random schedule again.

## It doesn't finish

Every machine multiplies the states. In this order:

1. Make the test smaller, starting with the machines that pogo names under `the states differ most`: fewer of them, fewer variables, smaller
   values, fewer tries.
2. Bound what grows for ever, such as a counter or a log, or leave it out of the model.
3. Split it into two models with a rule each.
4. Raise the limit that it names: `--set check.search-memory=8192` (MB), `--set check.max-steps=100000`.
5. Else run many random orders: `--set check.schedules=1000000`, and once with `--set check.pct=3`, which holds machines back for long. Then
   say "no bug in a million orders", not "proven".

## Then

`proven` covers this test, with its number of machines. For any number, `pogo skill verify`.

More: [what each message means](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/messages.md),
[tuning](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/tuning.md).
