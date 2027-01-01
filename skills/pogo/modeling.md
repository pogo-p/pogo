# Model code or a design in P

pogo checks the model, not the code: a step that you leave out or merge hides its bug. Read the code first. Is it Go? `pogo skill go` has
its locks, channels and calls in P.

**Is something wrong now and then, and nobody knows why?** Start with the rules that the code relies on. Its comments often say them:
"must", "always", "never", "invariant". For each function and background job that writes the data of the complaint, ask whether a rule
still holds after each of its steps, with the others running, and model those where you aren't sure. There can be more than one cause:
don't stop at the first.

1. **Agree on one rule**, about what must never happen: "two users never get the same seat". If the user names none, propose the one that
   would hurt most when broken.
2. **A machine for each thing that runs at the same time** (requests, workers, cron jobs), and for each thing they share (a database, a
   queue, a variable).
3. **An event for each step that others can get between.** A read followed by a write is two steps, unless one SQL statement or a lock
   covers both. A call to another system is two steps as well: the request, and its answer. For a transaction, look up what its isolation
   level allows.
4. **Let go wrong what can**, with `if ($)`: a failed call, a lost or repeated message, a timeout, a retry, a crash between two steps.
5. **Leave out** what can't affect the rule: formats, logging, real sizes and times.
6. **Write the rule**: an `assert`, or a `spec` where it is about several machines.
7. **A `test` for each kind of failure**, with the fewest machines that can clash, mostly two. A test stops at its first bug, which would
   hide the others. Sizes and failures are parameters of one setup, see below.

Use the names in the code. Give the model a directory of its own: pogo reads all `.p` files of a directory as one program.

## The language, by example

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
```

`pogo check -x` finds the bug. The fix is `if (charges == 0) { charges = charges + 1; }`.

| To say | Write |
|---|---|
| a message with data | `event eAsk: (client: Client, seat: int);` then `send db, eAsk, (client = this, seat = 1);` |
| handle it | `on eAsk do (ask: (client: Client, seat: int)) { ... }` |
| handle it and go to another state | `on eAsk goto Busy;`, or `goto Busy;` as the last statement of a handler |
| keep its data on the way, or hand it on | `on eAsk goto Busy with (ask: tAsk) { seat = ask.seat; }`, or `goto Busy, 1;` and there `entry (seat: int) { ... }` |
| not now, later; not at all | `defer eAsk;` `ignore eAsk;` An event that a state doesn't mention is a bug |
| wait in the middle of a handler | `receive { case eAnswer: (ok: bool) { ... } }` |
| the world decides | `$` is true or false, `choose(3)` is 0, 1 or 2 |
| collections | `var s: set[int]; s += (1);` `var m: map[int, bool]; m[1] = true;` `var q: seq[int]; q += (sizeof(q), 1);` |
| take out, empty, ask, count | `s -= (1);` `q -= (0);` (by index), `m -= (key);` `s = default(set[int]);` `1 in s`, `sizeof(q)` |
| a tuple with one field | `(client = this,)`, with the comma |
| a name for a type | `type tJob = (id: int, tries: int);` `enum tMode { FAST, SAFE }` |
| start a machine with a value | `new Worker((db = db, id = 1));`, which its start state takes with `entry (c: (db: Db, id: int)) { ... }` |
| no machine yet | `default(Worker)`, for a variable of type `Worker`. `null` is only for the type `machine` |
| a function | `fun Free(seat: int): bool { return !(seat in taken); }`, in a machine or outside |
| loops | `while (i < 3) { i = i + 1; }` `foreach (w in waiting) { ... }` |
| a rule here, with values in its text | `assert n <= 1, format("{0} has {1}", this, n);` |
| tell a `spec` something | `announce eBooked, 1;` No machine gets it |
| end this machine | `raise halt;` |

- Variables of a handler or function are declared at its top, the one of a `foreach` too, and get their value in a statement of its own. A
  state has none: declare them in the machine.
- Keywords can't be names: `any`, `case`, `data`, `event`, `exists`, `format`, `keys`, `machine`, `main`, `map`, `new`, `on`, `print`,
  `send`, `sent`, `set`, `start`, `state`, `test`, `this`, `to`, `type`, `union`, `values`, `with` and others.
- Messages from one machine to another arrive in the order sent. Those of different machines arrive in any order.

## A rule over several machines

A `spec` observes the events that machines send or `announce`. It only runs in a test that names it:

```c
spec NoneLost observes eAccepted, ePosted {
  start cold state Idle { on eAccepted goto Owing; }
  hot state Owing { on ePosted goto Idle; }
}
test tcLost [main=Main]: assert NoneLost in { Main, Box, Chat }; // several: assert NoneLost, InOrder in
```

`hot` is for what must happen in the end: a run that stays in a hot state is a bug. For "never", use `assert` in the spec's handler. Write a
spec for each rule: of two asserts in one, the first to fail hides the other.

## One setup, many tests

A `param` is a value that the test chooses, an `int` or a `bool`. All code can read it, so sizes, failures and a fix need no machine of
their own. Name only those that matter to a test: the others are `false` and 0, so a count that is left out tests nothing.

```c
param requests: int;
param answerLost: bool; // what can go wrong
param fixed: bool;      // the code as it is, or with the fix

test param (requests in [2], answerLost in [false, true]) asItIs [main=Main]: { Main, Db, Request };
test param (requests in [2, 3], answerLost in [true], fixed in [true]) withFix [main=Main]: { Main, Db, Request };
```

In the code: `while (i < requests) { new Request(db); i = i + 1; }`, `if (answerLost && $) { ... }`, `if (fixed) { ... }`. pogo runs a
test for each combination, here four.

## What goes wrong in the real world

- **A message lost or repeated**: send it through a function that picks `choose(3)` copies.
- **A timeout**: an event that a machine sends to itself. It can come before the answer or after it. Count the tries and stop.
- **A request that dies half way**: `if ($) { return; }` between two of its steps.
- **A crash of a whole server**: an event whose handler empties what was only in memory. Send it once, from the test's main machine.
- **An outside service**: a machine that gives any answer it could give, the bad ones too. An error doesn't mean that nothing was done: the
  work may be done, and only the answer lost.
- **A claim or lease that expires**: `$` where the code compares the time. Its owner may be dead, or only slow.

## Then

Run `pogo check -x` and follow `pogo skill check`. Without `-x` it only tries 1,000 random orders, and misses bugs that `-x` finds at once.
When it finds no bug, take out each check that protects the rule, one at a time, and run it again: if pogo still finds nothing, the rule or
the test is too weak.

More: [the language](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/learn-p.md),
[modelling](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/modelling.md),
[a worked example](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/workflow.md).
