# Quick start

Write a small design in P, find its bug, fix it, and prove the fix. You need pogo [installed](install.md).

## 1. Write a program

A shop charges a customer's card. Once in 5,000 times the receipt gets lost, so the shop tries again, and the customer
pays twice. Save it as `shop.p`:

```c
event eCharge; // charge the customer's card

machine Bank {
  var charges: int; // times the customer was charged
  start state Open { // the bank's only state
    on eCharge do {
      charges = charges + 1;
      assert charges <= 1, "customer charged twice";
    }
  }
}

machine Shop {
  start state Paying {
    entry {
      var bank: Bank;
      bank = new Bank();
      send bank, eCharge;
      // once in 5,000 times the receipt gets lost, so the shop tries again
      if (choose(5000) == 0) { send bank, eCharge; }
    }
    ignore eCharge;
  }
}

// for pogo check: what to run
test oneOrder [main=Shop]: { Shop, Bank };

// for pogo verify: what must always be true
init-condition forall (b: Bank) :: b.charges == 0;
invariant chargedOnce: forall (b: Bank) :: b.charges <= 1;
```

What each part means:

| In the program | Means |
|---|---|
| `event eCharge` | a message that machines can send |
| `machine Bank` | one party. It has its own variables, and an inbox where events wait their turn |
| `start state Open` | where the machine begins. A machine is always in one state |
| `on eCharge do { ... }` | what to do when this event is next in the inbox |
| `entry { ... }` | what to do on entering the state |
| `send bank, eCharge` | put the event in the bank's inbox, and go on without waiting |
| `choose(5000)` | any number from 0 to 4,999. pogo decides which |
| `assert` | a rule: if it's false here, that's a bug |
| `ignore eCharge` | drop this event if it arrives |
| `test oneOrder` | start with one `Shop`, which makes its own `Bank` |
| `init-condition` | how every `Bank` starts: with no charges |
| `invariant` | a rule that must hold at every moment, for every `Bank` |

[Learn P in 10 minutes](learn-p.md) has the rest of the language.

## 2. Check it

`pogo check` runs the test 1,000 times, each time with other choices. The receipt is never lost, so it finds nothing:

```text
$ pogo check shop.p
ok   oneOrder: 1000 schedules, no bug (1ms)
note: random schedules can miss a bug: pogo check -x tries every one
```

A **schedule** is one such run. This program is small enough to try them all, with `-x`. It finds the bug, and
tells the story:

```text
$ pogo check -x shop.p
BUG  oneOrder: shop.p:8:7: assertion failed: customer charged twice
     exhaustive search after 1 schedules, 6 states (0s); trace: pogo-out/trace-oneOrder.txt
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

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/how-search-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="assets/how-search-light.svg" />
  <img src="assets/how-search-dark.svg" width="900" alt="A program's runs form a tree of choices. pogo check follows random branches, and can miss the one with the bug. pogo check -x follows every branch in turn, and finds it." />
</picture>

`Shop(1) chooses 0 at shop.p:20` is the lost receipt: what `choose(5000)` gave, on line 20. `at the end` has each machine's state and
variables. The trace file has the same.

## 3. Fix it

The bank should ignore a charge it has already made:

```diff
-      charges = charges + 1;
+      if (charges == 0) { charges = charges + 1; }
```

```text
$ pogo check -x shop.p
ok   oneOrder: no bug in 7 states, 5000 schedules (5ms); proven: every schedule explored to its end
```

## 4. Prove it

That covers this test: one shop and one bank. `pogo verify` (experimental) proves the rule for any number of them:

```text
$ pogo verify shop.p
ok   default (11 obligations)
ok   all invariants (10 obligations)
verified: 21 obligations in 55ms (bundled)
```

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/how-proof-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="assets/how-proof-light.svg" />
  <img src="assets/how-proof-dark.svg" width="900" alt="pogo verify asks two questions: is the rule true at the start, and can any step make it false? If it starts true and no step breaks it, it is true in every state of every run." />
</picture>

An **obligation** is one small fact the proof needs, and all 21 hold. In this design no customer is charged twice, however
often receipts get lost.

### What it says before the fix

It takes longer, about 6 seconds here, as pogo also searches for the steps that break the rule. Shortened:

```text
$ pogo verify shop.p
FAIL default (11 obligations)
     shop.p:8:7: Bank.Open on eCharge: assertion (unknown: the solver gave up or timed out, ...)
COUNTEREXAMPLE shop.p:31:11: invariant chargedOnce breaks after 4 steps (2 machines)
     replayed: the interpreter runs these steps to the same states; the last one fails ...: customer charged twice
     1. Shop(2) enters Paying
          sends eCharge to Bank(1)
          sends eCharge to Bank(1)
     2. Bank(1) enters Open
     3. Bank(1) in Open takes eCharge
          Bank(1) Open, charges = 1
     4. Bank(1) in Open takes eCharge
          Bank(1) Open, charges = 2
```

Start at `COUNTEREXAMPLE`: it lists the steps that charge the customer twice. `replayed` means that pogo ran those steps
and they are real. [More on reading the result](verify.md#reading-the-result).

## 5. Use it on your project

Both commands take files or directories; without any, they use the working directory. They exit 1 on a bug or an unproved
invariant, so they work in CI as they are ([exit codes](config.md#exit-codes)).

```sh
pogo check --list path/to/p          # the tests
pogo check --tests tcX path/to/p     # one of them
pogo check -x path/to/p              # every schedule, for small programs
pogo verify path/to/p
```

To keep your settings, put a `.pogo.yml` in the project's root ([every setting](config.md)). Then `pogo check` needs no arguments:

```yaml
version: "1"
run:
  paths: [path/to/p]
check:
  schedules: 10000 # per test
```

## Let an AI assistant do it

pogo has the instructions that teach an AI assistant to model your code in P, run pogo and tell you what the result says about your
code. For Claude Code, install the first page as a skill:

```sh
mkdir -p ~/.claude/skills/pogo && pogo skill pogo > ~/.claude/skills/pogo/SKILL.md
```

It sends the assistant to the others when it needs them. `pogo skill` lists them:

| Command | Teaches |
|---|---|
| `pogo skill pogo` | which of these to use, and how to tell you the result |
| `pogo skill modeling` | to write a small P model of code or of a design, with the rule that must hold |
| `pogo skill go` | how Go's locks, channels and calls look in P |
| `pogo skill check` | to run the model, read the trace of a bug, and get a search to finish |
| `pogo skill verify` | (experimental) to prove a rule for any number of machines |
| `pogo skill lint` | what to do about each warning of `pogo lint` |
| `pogo skill gen` | (experimental) whether a Go program stops on SIGTERM |

Then ask: "model this function in P and check it with pogo for concurrency bugs". An assistant without skills can do it too: ask it to run
`pogo skill pogo` first.

## Next

[Working with pogo](workflow.md) goes from code you have to a checked model, with a function that books a seat.
