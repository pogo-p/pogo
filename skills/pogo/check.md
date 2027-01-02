# Check a P model

```sh
pogo check path/to/model          # each test in 1,000 random orders: quick, while you write
pogo check -x path/to/model       # every order: the answer
pogo check -x -t '^oneOrder$' .   # only the tests whose name matches
pogo check --coverage .           # which states and handlers no test reached
```

It exits 1 on a bug. No P file yet? `pogo skill modeling`.

## What it says

| pogo prints | It means | Do |
|---|---|---|
| `BUG` | this order of events breaks a rule | go from the bug to its fix, below |
| `proven: every schedule explored to its end` | no order of this test has a bug | if you have never seen the rule fail, break the model on purpose once: a bug must show up |
| `oneOrder___shops_2__lost_true` | the test `oneOrder` with the parameters `shops = 2` and `lost = true`. Those that have one value in the test aren't named | |
| `proven within limits` | the same, but the model says itself that it leaves cases out | tell the user which |
| `1000 schedules, no bug` | none in the orders it tried | run it with `-x` |
| `tested, not proven: ...` | the search was cut, for the reason it gives | see "It doesn't finish" |
| `entered 1 of 2 states ...` | the test never gets there | add what is missing to the test |
| `can't handle event eGo in state S` | the event came in a state that doesn't mention it | decide with the code what should happen: `on`, `defer` or `ignore` |
| `ended in hot state` | nothing moves any more, and what must happen in the end hasn't | find who should have moved |
| `can loop forever through hot states` | the machines go round and never get there | the trace shows the round |
| `deadlock: M(1) is blocked in receive` | it waits for an event that nobody will send | find who should have sent it |

## From a bug to its fix

After the first `BUG` come the steps that lead to it, and where they leave each machine. That is all you need: the trace file has the same.
It is for the other bugs, which are often the same one.

```text
       Shop(1) chooses false at shop.p:20                  what `$` or `choose` gave, in this line of the model
       Shop(1) sends eCharge 500 to Bank(2) at shop.p:21
       Bank(2) dequeues eCharge 500 in Open                `on eCharge` of state Open runs
     at the end:
       Bank(2) in Open, charges = 2                        the variables of each machine and spec
       Shop(1) in Paying, tries = 1; not taken yet: eBusy  and the events that still wait for it
```

1. **Start at the end.** The message is the rule that broke. Which variable is wrong there, or who waits for what? Go back up to the step
   that made it so. Mostly another machine's step came between two that the code takes for one.
2. **Find that step in the code.** Can the code do that, in this order? If not, the model is wrong: correct it, run again, and don't report
   it.
3. **Say the cause in one sentence** before you change anything: "after A and before B, C can come, as ...". Then look for the other places
   where the same can happen, such as each function that relies on the same check.
4. **Fix the cause in the model first**, not the rule or the test's numbers: the first idea is often not enough, and here you see that in
   seconds. What must not be parted becomes one step: one locked section, one transaction, one event. Give each part of the fix a `param`
   of its own.
5. **Run `pogo check -x` on all tests.** A bug again? Often the same rule breaks in a second way: back to 1. Does each say `proven`? Go
   through "Is the model too small?" below, then make the same fix in the code.
6. **Add a test to the real code** that fails without the fix. Hold one step back: a fake service that answers late or not at all, a
   callback that waits for a channel, in Go `testing/synctest`. Is there nothing to hold back, as between two locks? Run it many times.
7. **Put the real code under stress**, before the fix and after it: a small program that makes the calls of the complaint without a pause
   and checks the rule. Set limits and timers small, so that rare paths run often. It should fail before the fix, and run for a minute
   after it: if it never fails, it shows nothing, so say so. It still fails, although the model is proven? The model lacks a step: add it.

Tell the user what happens in their code's terms, with its functions and lines: "the first client", not `Client(3)`.

`pogo check --seed <n> -t <test>` runs a random schedule again.

## Is the model too small?

A wrong fix is `proven` too if the model leaves out what breaks it. Read the code around the fix once more, and add what is missing, one
thing at a time, each with a `param`, so that a test can leave it out and stay small:

- **A step in the model that is several in the code.** A job that reads, works and writes back is three. So is a change in two places:
  for a moment only one of them is done. Steps are one only if the same lock or transaction covers them: which one is it?
- **Two of each job at a time**, if the code lets them.
- **More rounds**: raise each limit on rounds, tries or values once, such as from two rounds of a job to four. A fix can be proven with two
  and fail with four.
- **A reader that looks in several places, one after the other**: a step for each. The data can move while it is between two of them.
- **What the bug has left behind**: a test that starts with the wrong data already there. If the fix doesn't help with that, tell the user.
- **The fix without one of its parts**, for each part: the rule must break. If it doesn't, that part isn't needed, or a test is missing.
  Run `pogo check -x --expect-bug '^(old|part)' .`, with a regexp for the tests that must find a bug: it exits 0 if they do and the others
  don't.

A third machine of a kind seldom finds more.

## It doesn't finish

Every machine multiplies the states. In this order:

1. Make the test smaller, starting with the machines that pogo names under `the states differ most`: fewer of them, fewer variables, smaller
   values, fewer tries.
2. Bound what grows for ever, such as a counter or a log, or leave it out of the model.
3. Split it into two models with a rule each.
4. Raise the limit that it names: `--set check.search-memory=8192` (MB), `--set check.max-steps=100000`.
5. Else run many random orders: `--set check.schedules=1000000`, and once with `--set check.pct=3`, which holds machines back for long. Then
   say "no bug in a million orders", not "proven".

## After `proven`

It covers this test, with its number of machines: tell the user so. That is enough for most fixes, once you have been through "Is the model
too small?". Only if they ask for a proof for any number of machines, `pogo skill verify`: it is experimental, and takes much longer.

More: [what each message means](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/messages.md),
[tuning](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/tuning.md).
