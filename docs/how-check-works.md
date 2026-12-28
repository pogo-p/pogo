# How pogo check works

`pogo check` runs your P program many times, each time in a different order, and looks for a run that breaks a rule.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/how-check-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="assets/how-check-light.svg" />
  <img src="assets/how-check-dark.svg" width="900" alt="Your .p files are parsed and type checked into a program. Workers run it in pogo's interpreter, a schedule each. pogo reports ok, or a bug with its seed and trace." />
</picture>

## 1. Load the program

pogo reads the `.p` files, checks names and types as P's compiler does, and turns each function into a list of small
instructions for its own interpreter, in memory. There is nothing to build, where P turns the program into C# and builds it with .NET first.

## 2. Run one schedule

A P program is a set of machines that send each other events. Each machine has a queue, and the order in which machines
act isn't fixed. One order, from start to end, is a **schedule**. pogo runs a schedule in steps:

1. List the machines that can act: those with an event they can take, or in the middle of a handler.
2. Pick one at random.
3. Run it until it sends an event, creates a machine or has nothing left to do. Then go back to 1.

It stops when no machine can act, when a rule breaks, or after a maximum number of steps.

For the [shop example](quick-start.md#1-write-a-program), one schedule is:

```text
Shop  creates Bank
Shop  sends eCharge
Bank  takes eCharge       charges = 1
```

`choose(...)` and `$` in your program are picked at random too, so a run that loses the receipt is just another schedule.

Only one machine runs at a time, so there are no data races between machines and the same choices always give the same run.
Switching machines is cheap: it stays inside pogo, with no operating system threads.

## 3. Look for bugs

A schedule fails when:

- an `assert` is false, in a machine or in a spec watching the events;
- a machine gets an event its state doesn't handle;
- the program does something P doesn't allow, such as reading a missing map key;
- no machine can act, but one is still waiting in a `receive`, or a spec is still in a `hot` state (something that should
  have happened never did);
- a spec stays `hot` for too long.

## 4. Run many schedules

Workers run schedules side by side, by default on three quarters of your CPUs. Each schedule has a number, its **seed**: 0,
1, 2 and so on. Every random choice in it comes from the seed.

When a schedule fails, pogo runs that seed again with logging on and writes the trace. That's also why `--seed` replays a
bug exactly.

## Trying every schedule

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/how-search-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="assets/how-search-light.svg" />
  <img src="assets/how-search-dark.svg" width="900" alt="A program's runs form a tree of choices. pogo check follows random branches, and can miss the one with the bug. pogo check -x follows every branch in turn, and finds it." />
</picture>

With `--exhaustive`, pogo doesn't pick at random. It takes the first choice each time, then goes back and takes the
others, until none are left. It remembers the states it has seen, so two orders that lead to the same state are only
followed once.

It also skips orders that can't make a difference, and counts states as one when no code could tell them apart. The full
list, with what each saves: [What the search leaves out](internals/check.md#what-the-search-leaves-out).

If it finishes, there's no bug in any schedule of that test. Large programs have too many states to finish.

## Where the code is

| Step | Code |
|---|---|
| Find and read files | `internal/pload` |
| Parse, resolve names, check types | `internal/p`: `lexer.go`, `parser.go`, `resolve.go`, `typecheck.go` |
| Turn functions into instructions, and run a machine | `compile.go`, `closures.go`, `engine.go` |
| Pick the next machine | `sched.go`, `pct.go` |
| Run schedules on the workers | `explore.go` |
| Try every schedule | `exhaustive.go`; what it leaves out: `local.go`, `apart.go`, `dead.go`, `alike.go` |

More: [using it](check.md), [every detail](internals/check.md), [how verify works](how-verify-works.md).
