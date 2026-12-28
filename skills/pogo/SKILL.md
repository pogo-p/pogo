---
name: pogo
description: Finds concurrency bugs with pogo, by modelling code of any language in P, checking the model or proving it, and explains the results. Use for race conditions, double processing, lost updates and other bugs that depend on the order of events; to check a design before it is written; for .p files; for what pogo prints (BUG, COUNTEREXAMPLE, "proven"); and for whether a Go program stops on SIGTERM (experimental).
---

# pogo

pogo looks for an order of events in which a program goes wrong. Run it, and tell the user what the result says about **their** code,
with their functions and line numbers. They may never have seen pogo or P.

Run `pogo version` first. If it isn't installed, ask before you install it: https://github.com/pogo-p/pogo#quick-start

Go by what the user wants to know, not by the language of the code:

| Question | Use |
|---|---|
| Can requests, workers or messages get in each other's way? | a model in P, and `pogo check -x`. **Start here if you aren't sure** |
| Does the rule hold for any number of them? | `pogo verify` on the same model, once `check -x` finds nothing |
| Does a Go program stop on SIGTERM or Ctrl-C? | `pogo gen`, a work in progress that writes its own model: read [gen.md](gen.md) instead of this page. Only for this question |

## A model

A machine for each party, an event for each message, and a `test` that says what to run:

```c
event eCharge;

machine Bank {
  var charges: int;
  start state Open {
    on eCharge do {
      charges = charges + 1;
      assert charges <= 1, "charged twice";
    }
  }
}

machine Shop {
  start state Paying {
    entry {
      var bank: Bank;
      bank = new Bank();
      send bank, eCharge;
      if ($) { send bank, eCharge; } // the receipt was lost: try again
    }
    ignore eCharge;
  }
}

test oneOrder [main=Shop]: { Shop, Bank };

init-condition forall (b: Bank) :: b.charges == 0;
invariant chargedOnce: forall (b: Bank) :: b.charges <= 1;
```

This one has a bug. The fix is `if (charges == 0) { charges = charges + 1; }`.

| Command | What it does | When it finds nothing, say |
|---|---|---|
| `pogo check shop.p` | runs each test in 1,000 random orders | no bug in the orders it tried |
| `pogo check -x shop.p` | tries every order | `proven`: for this test, with its number of machines |
| `pogo verify shop.p` | proves each `invariant`, and the asserts with them | `verified`: for any number of machines |

A `spec` is an observer with asserts of its own. It only runs in a test that names it: `assert NoneLost in { Box, Chat }`. It sees the
events that machines `announce` or send. For something that must happen in the end, it is in a `hot` state until that has happened:

```c
spec NoneLost observes eAccepted, ePosted {
  start cold state Idle { on eAccepted goto Owing; }
  hot state Owing { on ePosted goto Idle; }
}
```

To wait for an answer in the middle of a handler: `receive { case eAnswer: (ok: bool) { ... } }`. Keywords such as `state` and `sent`
can't be names.

## Model the user's code

pogo checks the model, not the code: a step that you leave out or merge hides its bug. Read the code first.

1. **Agree on one rule**, about what must never happen: "two users never get the same seat". If the user names none, propose the one
   that would hurt most when broken.
2. **A machine for each thing that runs at the same time** (requests, workers, cron jobs), and for each thing they share (a database, a
   queue, a variable).
3. **An event for each step that others can get between.** A read followed by a write is two steps, unless one SQL statement or a
   lock covers both. For a transaction, look up what its isolation level allows.
4. **Let go wrong what can**, with `if ($)`: a failed call, a lost or repeated message, a timeout, a retry, a crash between two steps.
5. **Leave out** what can't affect the rule: formats, logging, real sizes and times.
6. **Write a `spec` for the rule, and a `test` for each kind of failure**, with the fewest that can clash, mostly two. A test stops at its
   first bug, which would hide the others. Use the names in the code.
7. **Run `pogo check -x`**, with `-t <name>` for one test. Give the model a directory of its own: pogo reads all `.p` files of a
   directory as one program.

More: [the language](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/learn-p.md),
[patterns for modelling](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/modelling.md),
[a worked example](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/workflow.md).

## Explain the result

- **`BUG`**: read the trace file, and check each step against the code. If the code can't do that, correct the model. If it can, retell
  the steps as a story in the code's terms, and propose the fix. `Client(3)` is only a number: say "the first client". The trace
  doesn't show what `$` chose: tell it from the next steps.
- **`ended in hot state`**: nothing moves any more, and what must happen in the end hasn't.
- **No bug**: drop the check that protects the rule, and run again. If pogo still finds nothing, the rule or the test is too weak.
- **`COUNTEREXAMPLE`** from `verify`: the steps that break the rule. With `NOT REPLAYED`, check them by hand.
- **`unknown`** without a counterexample: neither proven nor broken, mostly for a missing fact. `pogo verify --dev --probe` names it: add
  it as an `invariant`. An `init-condition` is taken as true without proof.
- **It doesn't finish**: read the [tuning guide](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/tuning.md) before you change a
  setting.
- **Anything else it prints**: [what it means](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/messages.md).

Always say what the model leaves out, how many of each it ran, and that a proof is about the model, not the code. `--dev` uses short time
limits: run without it before you say `verified`. After a fix in the code, update the model from the code and check again. Weaken a rule
only if the user agrees.
