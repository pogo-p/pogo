# Modelling your system

A P program is a sketch of your system: small enough to check, with everything in it that can go wrong. The example is
[examples/p/payment](../examples/p/payment/payment.p), where a shop charges a card over a bad network.

## What to leave out

| Leave out | Keep |
|---|---|
| JSON, HTTP, SQL, logging | who sends what to whom |
| real sizes: 1,000 clients, 50 retries | the smallest that can go wrong: 2 or 3 clients, 3 tries |
| real times: 30 seconds | that a timeout can come early or late |
| how a value is computed | which values lead to different steps |
| parts that can't affect your rule | every way a message or a machine can fail |

Start with one rule and the two or three machines it's about. Add the rest once that works.

## Things that go wrong

### A choice you don't control

`$` is true or false, and `choose(3)` is 0, 1 or 2. pogo tries the different answers, so use them wherever the world decides:

```c
if ($) { send bank, eCrash; }
```

### A message is lost, or arrives twice

P delivers every message once. For a network that doesn't, send through a function of your own:

```c
// Each message is lost, delivered, or delivered twice
fun SendOverNetwork(dest: machine, message: event, payload: any) {
  var copies: int;
  copies = choose(3);
  while (copies > 0) {
    send dest, message, payload;
    copies = copies - 1;
  }
}
```

### Messages overtake each other

Messages from **different** machines arrive in any order already. Those from one machine to another stay in order. If yours can
overtake each other, send each through a machine of its own, which only passes it on.

### A timeout

There are no clocks in P. A timeout is an event that a machine sends itself, and it may arrive before the answer or after it:

```c
fun Try() {
  tries = tries + 1;
  SendOverNetwork(bank, eCharge, (shop = this, order = 1));
  send this, eTimeout;
}
```

```c
on eTimeout do {
  if (tries == 3) { goto GaveUp; }
  Try();
}
```

Count the tries and stop, or the program never ends and `pogo check -x` can't finish.

### A crash

A crash is an event too. Its handler empties the variables that were only in memory, and leaves those on disk alone. In the
example `paid` is on disk, so the handler does nothing. If it were in memory:

```c
on eCrash do { paid = default(set[int]); } // default: the empty set
```

The example's test sends `eCrash` once. As the other machines act in between, it can arrive at any moment.

### An outside service

Make it a machine that gives any answer it could give, the bad ones included. You don't need to know how it works.

## See it work

In the example, the bank remembers on disk which orders are paid, so trying again is safe:

```text
$ pogo check -x examples/p/payment
ok   oneOrder: no bug in 3695 states, 4659 schedules (5ms); proven: every schedule explored to its end
```

Now make the crash forget them, with the handler above. A crash between two tries charges the customer twice, and pogo's trace
shows how:

```text
BUG  oneOrder: payment.p:62:7: assertion failed: customer charged twice

Shop(3) sends eCharge <shop: Shop(3), order: 1> to Bank(2)
OneOrder(1) sends eCrash to Bank(2)
Bank(2) dequeues eCharge <shop: Shop(3), order: 1> in Open
Bank(2) announces eMoneyTaken 1
Bank(2) dequeues eCrash in Open
Shop(3) dequeues eTimeout in Paying
Shop(3) sends eCharge <shop: Shop(3), order: 1> to Bank(2)
Bank(2) dequeues eCharge <shop: Shop(3), order: 1> in Open
Bank(2) announces eMoneyTaken 1
error: payment.p:62:7: assertion failed: customer charged twice
```

(Shortened to the steps that matter.)

The model also shows a question for you: a shop that gave up may have a customer who did pay. The rule doesn't cover that, so
pogo doesn't complain. [Designing invariants](invariants.md) is about finding such gaps.

## Keep it small

If `pogo check -x` doesn't finish, the model is too big. Use fewer machines, fewer tries and smaller values, or split it into
two models with a rule each. [Tuning](tuning.md#when--x-doesnt-prove-it) says what to try first.
