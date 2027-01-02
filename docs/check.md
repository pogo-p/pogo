# pogo check

`pogo check` runs your P tests under many random schedules and reports any bug it hits.

```sh
pogo check                        # every test under the current directory, 1,000 schedules each
pogo check path/to/p              # one file or directory
pogo check --list                 # list the tests with all their parameters, run none
pogo check --tests 'tcRaft.*'     # only the tests whose name matches
pogo check --exhaustive           # try every schedule instead of random ones
pogo check --coverage             # also list the states and handlers never reached
pogo check --set check.schedules=100000   # more schedules, for this run
```

It exits 1 on a bug. Set the number of schedules and the rest for good in [`.pogo.yml`](config.md).

The output names a test of a `test param` by the parameters that differ between its tests, as in `withFix___requests_3`. `--tests` takes
that name and the full one that `--list` prints.

## When it finds a bug

The shop in the [quick start](quick-start.md) loses one receipt in 5,000. 1,000 schedules miss that bug,
10,000 find it:

```text
$ pogo check --set check.schedules=10000 shop.p
BUG  oneOrder: shop.p:8:7: assertion failed: customer charged twice
     seed 2942 after 3024 schedules (1ms); trace: pogo-out/trace-oneOrder.txt
       Shop(1) enters Paying
       Shop(1) creates Bank(2) at shop.p:17
       Bank(2) enters Open
       Shop(1) sends eCharge to Bank(2) at shop.p:18
       Shop(1) chooses 0 at shop.p:20
       Bank(2) dequeues eCharge in Open
       Shop(1) sends eCharge to Bank(2) at shop.p:20
       Bank(2) dequeues eCharge in Open
     at the end:
       Shop(1) in Paying
       Bank(2) in Open, charges = 2
```

Under the first bug are the last 60 steps that led there, with what each `$` and `choose` gave and the line of the program, then where that leaves each
machine: its state, its variables, and the events it hasn't taken yet. The trace file has every step, also for the other bugs. To run the same schedule again, pass its seed and test, with the same
settings:

```sh
pogo check --seed 2942 --tests oneOrder
```

## When it finds none

A random run that passes only says those schedules were fine: a rare bug can still be there. Run more schedules, or try
them all with `--exhaustive` (`-x`), which works when the test is small enough:

```text
$ pogo check -x shop.p
ok   oneOrder: no bug in 7 states, 5000 schedules (8ms); proven: every schedule explored to its end
```

- **`proven`**: no schedule of this test has a bug.
- **`proven within limits`**: the same, but the model itself says it leaves some cases out.
- **`tested, not proven`**: the search stopped early or cut some schedules short, so a bug may remain.

`proven` covers this one test, with its number of machines. To prove a rule for any number, use
[`pogo verify`](verify.md) (experimental).

`entered 1 of 2 states of the machines; no schedule enters M.T` means that this test never gets a machine there. After `proven` it
can't. Otherwise the run may just not have come to it. `--coverage` lists them all.

## Tests that must find a bug

A test of the code before its fix, or of the fix without one of its parts, shows that the model can find the bug at all. Name such tests
with `--expect-bug`, or `check.expect-bug` in [`.pogo.yml`](config.md), and the run fails when one of them finds nothing:

```text
$ pogo check -x --expect-bug '^old' model
ok   old: finds a bug, as expected: model/shop.p:8:7: assertion failed: customer charged twice (1ms)
ok   fixed: no bug in 7 states, 5000 schedules (8ms); proven: every schedule explored to its end
```

To see the steps of such a bug, run the test without the option.

## Lint

`pogo lint` finds mistakes without running anything: an event the receiver never handles, a state that is never entered, a
handler for an event nobody sends.

```text
$ pogo lint ping.p
pogo: ping.p:2:37: warning: no state of M handles, defers or ignores eGo: P fails the run when it arrives;
add `on eGo do ...` (or `ignore eGo;`) to the states of M it may reach
    2 | machine P { start state S { entry { send new M(), eGo; } } }
      |                                     ^
```

It exits 1 on a warning. `check` and `verify` print the same warnings.

## More

[Tuning](tuning.md): what to change when a test is slow, or `-x` doesn't finish. [How check works](how-check-works.md). [Every detail](internals/check.md): what the exhaustive search skips, liveness, and `pure` functions in a run.
