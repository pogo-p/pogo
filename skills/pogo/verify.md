# Prove a rule of a P model (experimental)

> **`pogo verify` is experimental.** Its output may change in any release, and it still has bugs. Tell the user this with the result.
> A proof doesn't replace `pogo check`: check the same rule with it too.

`pogo verify` proves an `invariant` for every state that any number of machines can reach. Find the bugs first, with `pogo check -x`: a rule
that is wrong can't be proved, and a proof takes longer. `pogo check` doesn't look at an `invariant`: write the rule as an `assert` or a
`spec` for it.

```sh
pogo verify --dev --probe .       # while you write: short time limits, and it names facts that are missing
pogo verify --fail-fast .         # is there a bug? It stops at the first one; the rest is `not checked`
pogo verify .                     # the verdict: only this one counts
```

## Write it

This whole program is proved:

```c
event eAsk: (client: Client);
event eGrant;
event eRelease;

pure server(): Server; // the server that the clients use
axiom server() is Server;

machine Server {
  var owner: Client;
  start state Free {
    on eAsk do (ask: (client: Client)) { owner = ask.client; send owner, eGrant; goto Held; }
  }
  state Held { on eRelease goto Free; defer eAsk; }
}

machine Client {
  start state Start { entry { send server(), eAsk, (client = this,); goto Asking; } }
  state Asking { on eGrant goto Holding; }
  state Holding { entry { send server(), eRelease; goto Done; } }
  state Done {}
}

// for pogo check: server() is the Server that main makes
machine TwoClients { start state Start { entry { new Server(); new Client(); new Client(); } } }
test twoClients [main=TwoClients]: { TwoClients, Server, Client };

// the rule
invariant oneHolder: forall (a: Client, b: Client) :: a is Holding && b is Holding ==> a == b;

// why: the lock is on its way to its owner, with the owner, or on its way back
invariant granted: forall (e: eGrant, m: machine) :: inflight e && e targets m ==>
  m is Asking && server() is Held && server().owner == m;
invariant holding: forall (c: Client) :: c is Holding ==> server() is Held && server().owner == c;
invariant released: forall (e: eRelease, m: machine) :: inflight e && e targets m ==>
  m == server() && server() is Held && server().owner is Done;
invariant asking: forall (e: eAsk, m: machine) :: inflight e && e targets m ==> m == server() && e.client is Asking;

// never two at once
invariant oneGrant: forall (e: eGrant, f: eGrant) :: inflight e && inflight f ==> e == f;
invariant oneRelease: forall (e: eRelease, f: eRelease) :: inflight e && inflight f ==> e == f;
invariant oneAsk: forall (e: eAsk, f: eAsk) :: inflight e && inflight f && e.client == f.client ==> e == f;
invariant askOrGrant: forall (e: eGrant, f: eAsk) :: inflight e && inflight f ==> !(e targets f.client);
```

| In a rule | Means |
|---|---|
| `forall (c: Client) :: ...`, `exists (c: Client) :: ...` | for every one, for at least one |
| `c is Holding`, `s.owner` | the state that c is in, a variable of machine s |
| `inflight e`, `sent e`, `e targets c` | event e is on its way, was ever sent, goes to c |
| `e is eGrant` | which event it is, for `e: event` |
| `Limit.taken` | the variable `taken` of the spec `Limit` |
| `waiting c`, `waiting c for eAnswer` | machine c is in a `receive`, in one with a case for that event |
| `e before f`, `e before c` | event e is on its way, and was sent before f, on its way too, or before all that machine c sends from now on |
| `forall (e: event) :: ...` | for every event of any kind, and for every `goto` on its way into its state, also one without an `entry` |
| `e.client` | a field of e's payload. Give the event named fields, one too: `event eAnswer: (n: int);` |
| `pure server(): Server;` | a value that never changes, the same for all |
| `init-condition ...` | what holds when a run starts, such as `forall (s: Server) :: s.owner == default(Client)` |
| `axiom ...` | what always holds, of values that never change |

- `init-condition` and `axiom` are **taken as true without proof**: never write what you only hope.
- A proof needs no `test`. It is about any number of machines of each kind, all there from the start, each about to run the entry of its
  start state with any argument. A variable starts with any value unless an `init-condition` says otherwise. The start
  entry of each `spec` runs after that, before any machine, and the rules are checked after it.
- Name what all machines share with a `pure` function, as `server()`. A machine that gets it with `new Client(server)` could have any server
  in a proof.
- In a rule about a list of such a machine, write `forall (q: Queue, i: int) :: ... q.waiting[i] ...`. `queue().waiting[i]` can stay unknown
  in a handler with a loop.
- `param fixed: bool;` for the code as it is and with the fix? The proof needs `axiom fixed;`, which breaks the test without the fix. Keep
  the proof in a directory beside the model, not in it: `pogo check -x model`, and `pogo verify model proof`.
- A rule about an event that is only announced, such as `forall (e: eTaken, f: eTaken) :: sent e && sent f ==> ...`, holds for any program.
  Write an `assert` in a spec, or a rule about the spec's variables.
- There is no `if` in an expression. For a `bool` write `(a ==> x) && (!a ==> y)`.
- A rule can't add up or count over all machines. Keep the total in a variable of a `spec` that is told of each change.
- pogo also proves that no `assert` fails, no event comes in a state that doesn't mention it, and no send goes to null.
- For a larger proof, group the facts and say which ones each part needs: `Lemma messages { invariant ...; }`, `Theorem Safety { ... }`,
  then `Proof { prove messages; prove Safety using messages; prove default using messages, Safety; }`. `default` is the line above.

## What it says

| pogo prints | Do |
|---|---|
| `verified` | if you ran it without `--dev`: break the model on purpose, and the proof must fail. Then it's done |
| `COUNTEREXAMPLE` with `replayed` or `explored` | a real bug: tell it as a story, as for a trace of `pogo check` |
| `COUNTEREXAMPLE` with `NOT REPLAYED` | go through the steps by hand first |
| `NOT INDUCTIVE`, as a message is taken before one sent earlier | the rule rests on the order of messages: say it, as `forall (y: eTwo) :: inflight y && !b().one ==> exists (x: eOne) :: x targets b() && x before y`. If the order goes by way of other machines, say the same of each message between, and of each machine that has taken one, with `x before c` |
| `NOT INDUCTIVE` | one step breaks the rule from the state under `before`. Say why that state can't happen, as a new invariant |
| `unknown` with a `hint` | add the fact, if it is true |
| `unknown` at many places, or after a change to the model | `pogo check -x` first: it finds a real bug in less time |
| `unknown` at `Client.Start entry` | the state handles the answer to what its `entry` sends. Send in the `entry` of one state and wait in the next |
| `unknown`, and no `before` state for the rule, or a `hint` that doesn't fit | run it with `--set verify.machines=3`: pogo looks for one among 2 machines, and a server with two clients is 3 |
| `Client never receives eGrant in Start` | say who gets which event, and in which state, as `granted` does |
| `the target isn't null` | say that the variable is set, as the `axiom` does for `server()` |
| `premise ... is used but no proof proves it` | prove that one first |

## Find the invariants

Go round: read the `before` state, ask "why can't this happen?", write the answer as an invariant, run again. pogo proves the new one
too, so a wrong one doesn't slip in. Most protocols need these:

- **Where is the thing that must be unique?** With its owner, or in a message to or from it: one invariant for each place, as `granted`,
  `holding` and `released`.
- **What does a message on its way tell**, about its sender, its receiver and the others? `asking` says that its client still waits.
- **Can there be two of them?** `oneGrant`.
- **Has the `entry` run yet?** After a `goto`, the machine is in the new state before its `entry` runs. Until then the `goto` is an event on
  its way to it: `inflight e && inflight f && e targets c && f targets c ==> e == f`, for `e: event, f: event`, says that a client that
  still has to send its request has none on its way. Leave out answers that may come late: `|| e is eAnswer || f is eAnswer`. A rule can't
  name a `goto`: write which events e is not, as `!(e is eAsk)`, rather than `e is eAnswer`.
- **Who gets which event?** The `m == server()` in `asking`.
- **What does each loop keep true?** Its own `invariant`, between the `foreach (...)` and its `{`. A `while` can't have one.
  In it, `visited` is the elements done so far, and `old(x)` what x was before the loop. The proof doesn't know that the element of a loop
  over a seq is `s[i]` for your counter i: use `s[i]`, after `i < sizeof(s)`.

## A list

After an append, pogo proves a rule with `exists (i: int)` over the list. After `r -= (i)` or `r += (0, x)` the others have moved, and it
needs to be told where to. A loop that never runs does that, as pogo proves its invariants:

```c
event ePut: int;
event eTake: int;

fun without(s: seq[int], i: int): seq[int] {
  var r: seq[int];
  var never: set[int];
  var x: int;
  r = s;
  r -= (i);
  foreach (x in never)
    invariant forall (j: int) :: 0 <= j && j < i ==> r[j] == s[j];
    invariant forall (j: int) :: i < j && j < sizeof(s) ==> r[j - 1] == s[j];
  { }
  return r;
}

machine Queue {
  var waiting: seq[int];
  var has: set[int]; // only for the proof: what has to be in waiting
  start state Open {
    on ePut do (x: int) { waiting += (sizeof(waiting), x); has += (x); }
    on eTake do (i: int) {
      if (0 <= i && i < sizeof(waiting)) {
        has -= (waiting[i]);
        waiting = without(waiting, i);
      }
    }
  }
}

init-condition forall (q: Queue) :: sizeof(q.waiting) == 0 && q.has == default(set[int]);
invariant noneLost: forall (q: Queue, x: int) :: x in q.has ==>
  (exists (i: int) :: 0 <= i && i < sizeof(q.waiting) && q.waiting[i] == x);
```

## What must happen in the end

A `measure` proves that no run stays in a `hot` state of a `spec`. Here each client asks three times, and is done after the last answer:

```c
measure served for Served: (client().left, exists (e: eAsk) :: inflight e) by (e: event) :: e is eAsk || e is eAnswer;
```

- **The numbers** in the brackets go down until the spec is in a `cold` state, the first counting most. They are an `int` that is never
  below 0, or a `bool`, which goes down from true to false. Here: how many answers are still to come, and then whether the server has still
  to get the question.
- **`by`** picks the messages that bring them down. While the spec is hot, one must be on its way to a machine that can take it, and taking
  it must lower a number. Until then no step may raise one, or leave such a message where its machine defers it.
- Say first, as invariants, what is true while the spec is hot: `Served is Waiting ==> client().left > 0`.
- Declare `cold` the states where nothing is owed. In one that is neither, the spec still counts as hot.
- Only pogo reads a `measure`: P's compiler rejects the file, so keep it in a file of its own.

[Each message it may print](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/differences/verify-measure.md).

## It stays unknown

1. Give each `prove` a short `using` list.
2. Split an invariant that says several things into several.
3. Look for rules that call each other for ever: `f(i + 1)` in a rule about every `f(i)`. Say it as a relation instead.
4. Avoid tuples that hold maps: use a variable for each.
5. Last, raise the limit: `--set verify.timeout=120s`.

## Tell the user

What the proof rests on: each `init-condition` and `axiom`, and what the model leaves out. `int` has no upper limit in a proof. An invariant
says nothing about what must happen in the end: without a `measure`, `pogo verify` only reports a run of a few machines that
`ends in hot state`, and `pogo check` looks further. If a machine is missing in that run, add the `init-condition` of its hint.

More: [invariants](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/invariants.md),
[helping the solver](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/internals/verify.md).
