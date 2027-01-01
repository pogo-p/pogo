# `e before f` says which message was sent first

pogo adds two forms to proofs; P has nothing like them.

- `e before f`: messages `e` and `f` are on their way, and `e` was sent before `f`.
- `e before m`: message `e` is on its way, and was sent before whatever machine `m` sends from now on.

```p
invariant first: forall (y: eTwo, b: B) :: inflight y && y targets b && !b.one ==> exists (x: eOne) :: x targets b && x before y;
```

**Why:** a proof takes the messages to a machine in any order, but P gives it them in the order they were sent. So a proof can't know that
what `A` sends with `send b, eOne; send b, eTwo;` arrives in that order. With the rule above it does: `b` won't take `eTwo` while an `eOne`
that was sent before it still waits.

**What it gives you:** a program that is right because of the order of its messages can be proved as it is, for any number of machines.
Otherwise you'd have to change it first, so that `A` waits for an answer before it sends `eTwo`.

"Sent before" is what every run has in common:

- a machine sends its messages one after the other;
- what a machine took, and all that was sent before that, was sent before what it sends next.

So the order reaches over other machines: in [this program](../../testdata/pogo/differences/before.p) a file takes the write of one machine
before the read of another, as a probe went from the first to the second in between.

To write such a proof, say at each link of the chain what came before: `e before f` for a message on its way, `e before m` while a machine
knows it and hasn't sent it on.

- Where a rule uses `before`, a step doesn't take a message while one sent before it waits for the same machine, unless the machine's state
  defers that one, or its `receive` has no case for it. The [null event](verify-null-event.md) comes only when no message that the machine
  knows of waits. [A proof](../../testdata/pogo/reductions/before.p) shows that this leaves out no run of P.
- It says nothing of two messages that different machines sent for no reason of each other. Neither is `before` the other, though one
  arrives first.
- All machines are there from the start in a proof, so a machine made by `new` may run before it's made, and its start entry doesn't know
  what its maker knew. Have the maker send it an event to begin with.
- A `goto` on its way is an event in a rule, but before nothing, and nothing is before it.
- It isn't a keyword: a variable called `before` still works.

**To stay compatible with P:** P's compiler rejects a file with `before` in it, and here is [why pogo adds it](README.md#why-pogo-may-add-to-ps-proofs).
Without it, have the sender wait for an answer between its two sends.
