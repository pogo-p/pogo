# `waiting m` says a machine is in a `receive`

pogo adds two forms to proofs; P has nothing like them.

- `waiting m`: machine `m` is in a `receive`.
- `waiting m for eX`: it's in one with a case for `eX`.

```p
invariant answered: forall (e: eAnswer, c: Client) :: inflight e && e targets c ==> waiting c for eAnswer;
```

**Why:** a machine in a `receive` has the same state and variables as one that isn't, and an event that only the `receive`
takes is unhandled at any other time. So a proof has to say that it comes only while the machine waits. Without the rule
above, `Client never receives eAnswer in Asking` stays unproved
([full program](../../testdata/pogo/differences/waiting.p)).

- It only reads the state: it adds no assumption to a proof.
- It says nothing about the locals the machine keeps while it waits. Keep what a rule needs in a variable of the machine.
- A machine that takes `halt` in a `receive` waits no more. So a program that sends `halt` needs a rule about where it can't go, such as
  `forall (e: halt, c: Client) :: !(inflight e && e targets c)`.
- In a recursion deeper than `verify.unroll`, a proof knows `waiting m for eX` only if each `receive` in it takes `eX`, or none does.
- It isn't a keyword: a variable called `waiting` still works, and `waiting(x)` is a call. So a name has to follow, with its fields if
  any: `waiting r.client`.

**To stay compatible with P:** P's compiler rejects a file with `waiting c` in it, and here is
[why pogo adds it](README.md#why-pogo-may-add-to-ps-proofs). Without it, give each wait a state of its own, with `on eAnswer` in it, and use
`c is WaitingForAnswer`.
