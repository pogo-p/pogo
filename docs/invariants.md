# Designing invariants

An **invariant** is a rule that is true in every state your system can reach. This page is about finding good ones, for
the lock in [examples/p/lock](../examples/p/lock).

## Find the rule

Start with what would get you paged at night, and turn it around:

| The bad thing | The rule |
|---|---|
| Two clients write at once | at most one client is in state `Holding` |
| A customer pays twice | an order is charged at most once |
| Two nodes disagree | if two nodes have decided, they decided the same |
| Money disappears | what left one account has reached the other, or is on its way |

Good rules are about **what is true**, not about what happens next: "at most one holder", not "the server sends a grant and
then waits".

## Say it in P

```c
invariant oneHolder: forall (a: Client, b: Client) :: a is Holding && b is Holding ==> a == b;
```

Read it as: take any two clients `a` and `b`. If both are holding the lock, they are the same client.

| P | Means |
|---|---|
| `forall (c: Client) :: ...` | true for every client |
| `exists (c: Client) :: ...` | true for at least one |
| `a ==> b` | if a, then b |
| `c is Holding` | c is in state `Holding` |
| `s.owner` | a machine's variable. Only rules may look inside a machine |
| `inflight e` | event e was sent, and nobody has taken it yet. Never true of an event that is only announced |
| `e targets c` | event e was sent to c |

This works because the states have good names. If a rule is hard to write, the machine often misses a state.

## Give the proof its reasons

The rule alone isn't enough for [`pogo verify`](verify.md) (experimental). Use `--dev` while you write a proof: it gives up sooner.
Many `unknown` lines come first, cut here; the block to read is this one:

```text
$ pogo verify --dev examples/p/lock     # with only the rule
NOT INDUCTIVE proof.p:7:11: invariant oneHolder breaks in Client.Asking on eGranted ...
     before
          Client(1) Holding
          Client(2) Asking
          in flight: eGranted to Client(2)
     1. Client(2) in Asking takes eGranted
          Client(2) Holding
```

pogo is asking: *Client 1 has the lock, and a grant is on its way to Client 2. What then?* You know that this never happens.
pogo doesn't, until you say why: **a grant on its way means that the lock belongs to the client it goes to.**

```c
invariant granted: forall (e: eGranted, c: Client) :: inflight e && e targets c ==>
  c is Asking && server() is Held && server().owner == c;
```

`server()` is the one server. [lock.p](../examples/p/lock/lock.p) declares it with `pure`, for a value that never changes, and
an `init-condition` says that there is no other server at the start.

This is how a proof grows. Read the `before` state, say why it can't happen, add that as an invariant, and run it again.
pogo proves the new invariant too, so a wrong one doesn't slip in.

## Where to look for reasons

Most protocols need the same few kinds:

| Ask | For the lock |
|---|---|
| Where is the thing that must be unique? | with its owner, or on its way there or back: `granted`, `holding`, `released` |
| What does a message on its way tell me? | a request on its way means that its client is still asking: `asking` |
| Can there be two of them? | never two grants at once: `oneGrant` |
| Who gets which event? | only clients get grants: `toClient` |
| How does it start? | nobody has the lock: an `init-condition` |

The whole proof, with a comment for each group, is in [proof.p](../examples/p/lock/proof.p).

## Check your rules

- **Break the design on purpose**: let the server grant a second request while the lock is held. If pogo still passes, the rule
  is too weak.
- **Ask what the rule leaves out.** "Never two holders" is also true if nobody ever gets the lock. For "a client that asks
  gets it in the end", use a `spec` with a [`hot` state](messages.md#hot-state) and `pogo check`.
- **`pogo check` doesn't look at an `invariant`.** For it to find a run that breaks the rule, say the rule in an `assert` or a `spec` too.
- **Don't write an `init-condition` for something you hope is true.** pogo takes it as a fact and doesn't prove it.
- **Don't weaken a rule to make it pass**, unless it asks for more than you need.

More: [reading the result](verify.md), [how a proof works](how-verify-works.md).
