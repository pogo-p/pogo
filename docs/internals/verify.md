# Verify in detail

Details behind [pogo verify](../verify.md), which is experimental. Start with [how it works](../how-verify-works.md). You don't need them to use it.

`--dump <dir>` writes each query as a standalone SMT-LIB script. `--cores` reports premises a proof never used and steps
that never run (unsat cores).

It exits 1 when an obligation isn't proved or a premise is used that no command proves.

## What `--probe` and `--dev` try

[What to do about an `unknown`](../verify.md#when-an-invariant-is-unknown) comes first.

`--probe` proves the step of each unproved obligation (the first 6) again with one candidate fact assumed at a time, 5 s each, and
prints the ones that prove it as `hint:` lines (JSON: `hint` on each failure):

- for the initial states: an `init-condition` that a machine's field has its default;
- for a step: an invariant that a machine-typed field isn't null or is of its kind, that a collection of machines holds no null,
  that no machine of a kind is in a state, or that a set or map whose keys an invariant names (`1 in m.pc`) holds no others.

Facts about a handler's locals aren't probed. Their kind needs none: a `Car`-typed local or field that a loop sets is a `Car` or null
after it, as the proof checks where it is set.

A loop without invariants of its own keeps those of the step that one arbitrary iteration keeps, each checked within
`verify.keep-timeout` (2s); an obligation unproved after a loop that dropped one prints an `after:` line naming the
loop, the invariant and, when its check ran out of time, `verify.keep-timeout` (json: `unkept`).

An obligation quantifying over a map its step stores into is also tried split on whether each variable indexing the
map equals a stored key, in at most `verify.split-cases` (8) cases; one left unknown where that left a variable out
gets a `hint:` naming the setting.

`--dev` sets `verify.timeout` to 5s and a small counterexample search (depth 5, 2 machines, 50000 states) over the config file's, where
no `--set` gives them.

## The proof language

pogo reads P's: `pure` functions, `invariant`, `axiom`, `init-condition`, `Lemma`/`Theorem` groups, `Proof` blocks with
`prove X using Y except Z` and `prove default`, `forall`/`exists [new]`, `sent`, `inflight`, `targets`, `is`, loop
invariants, and `requires`/`ensures` on foreign functions. It adds:

- `started m`: m's start entry ran, for machines nothing sends back into their start state.
- `waiting m`: m is in a `receive`; `waiting m for eX`: in one with a case for eX.
- `e before f`, `e before m`: message e is on its way, and was sent before f, on its way too, or before all that machine m sends from now
  on ([order of messages](#order-of-messages)).
- `measure name for S: (numbers) by (e: event) :: picks;`: spec S leaves its hot states ([measures](#measures)).
- In a `foreach`'s invariants, `visited`, the elements (a map's keys) its iterations have done, the whole collection
  once it ends, and `old(x)`, x as the loop began (where no variable or function has those names).
- `m in s` with m a `machine` and s a set (or map) of one machine kind, which P rejects, to say its members are that
  kind.

A quantifier over a machine kind skips null (one over `machine` doesn't), so `forall (q: Person) :: q in s ==> q !=
default(Person)` holds whatever `s` holds and leaves null possible in it. Loading warns of such a comparison and
hints the fix, `!(default(Person) in s)`. With `--format json`, load warnings are `lint` (`at`, `warning`, `hint`)
and a counterexample's hint is `Hint`, for a loop to apply.

## From P to the solver's questions

What each step of [how it works](../how-verify-works.md#from-p-to-a-question) does exactly:

1. **Load.** Groups are expanded, `using` and `except` turned into lists of goals and premises, and cyclic proofs rejected.
2. **Model the state.** Machine references become an uninterpreted sort with a fixed kind per reference. Each
   machine's state and variables are arrays indexed by reference, specs hold plain values, and P's types map to
   SMT-LIB sorts: ints, bools, strings, enums and tuples as datatypes, `set[T]` as `(Array T Bool)`, `map[K,V]` as
   arrays of options, `seq[T]` as a datatype of its length and an `(Array Int T)` holding `T`'s default past the
   end (so `==` is P's), where removing or inserting shifts indexes rather than splicing SMT-LIB sequences. Every message is a *label*: target, action (an event and its payload, or the goto that runs a
   state's entry with its argument) and a unique count. The network is two label sets, `sent` and `received`.
3. **Split into steps.** One step is one machine taking one in-flight label: an event in a state that handles it,
   or the goto that enters a state. For each prove command pogo builds a query for the initial states and one per
   (machine, state, event or entry). One more per machine takes a message that runs no code, an
   ignored event or a `halt` that the state doesn't handle: only invariants that read `inflight` can change there. A state's
   `on null` takes no label, and runs whenever its machine is idle ([why](../differences/verify-null-event.md)).
4. **Execute symbolically.** Each handler runs over terms, not values. Branches fork the state under path
   conditions and merge with `ite`. Calls inline, a pure function's with a body too, where code calls it. A loop's first `verify.unroll` iterations (default 8), and
   recursion that many calls deep, run exactly, nested loops' together up to (`verify.unroll`+1)² copies of the innermost body (two
   deep at the default; a third loop inside runs fewer exactly, none at the default). A step whose obligations, each
   carrying its unrolled script, would send more than `verify.unroll-budget` MB of queries (default 256) unrolls its loops
   half as many times until they don't, with a warning; past them a loop is cut at its invariants (a `foreach`'s: checked on entry and
   after one arbitrary iteration, assumed afterwards; a `while` has none) and a recursive call changes what it may
   arbitrarily. A loop without invariants of its own keeps the step's premises and goals where they held on entry,
   read with the machine in the one state its handler's gotos go to (a Start entry's broadcast before `goto`), and
   checked after its arbitrary iteration, each check limited to `verify.keep-timeout` (default 2s). Before the proof,
   a step whose loop doesn't keep them all is checked again one invariant at a time, and proved keeping only those
   an iteration keeps (assuming the others kept with them, until none left is broken); those dropped are known past
   the loop only by how it ended, and an obligation left unproved after the loop names the loop and each dropped
   invariant, with `verify.keep-timeout` when its check ran out of time (`Obligation.Unkept`), so a short limit never
   loses a proof silently. A `foreach` with invariants of its own is cut from the start.
   Locals start at their defaults, as in P. Sends add labels and run the observing specs, and `assert`, loop
   invariants and `requires` become obligations along the way, as does every runtime failure P stops a run on: a
   zero divisor, a failed cast, a seq index or insert position out of range, a missing map key, a map insert of a
   key already there, `choose` from nothing, a send to a null machine or of a null event, and a raised event the
   state doesn't handle. So is a value newly typed as a machine's kind: proofs take a `Node` variable to hold a Node or
   null, and P doesn't check it ([machine kinds](../differences/verify-machine-kinds.md)). A step is atomic, but in P
   the receiver of a send may run before the sender's handler ends, so a spec observing an announce or send after a send
   to another machine in the same step is an obligation too (announce first). Each is checked in every proof command, but one command proving it is enough when that
   command's goals hold, so one lemma (a map's domain, a set not empty, a field not null) can rule it out for all.
   Proof expressions (invariants, init conditions) are logic and carry none. `choose(keys(m))` is a key of m, so a map
   not equal to its default has one; an unproved `choose(n)` names the bound it needs (an init condition, for a
   body-less pure n). Not checked: `choose` from a set or map past 10000 elements (keys(m) too), and a handler that
   never ends. See [runtime failures](../differences/verify-runtime-failures.md).

   Two kinds of code are encoded in less: [loops that end after one iteration](#in-the-proof) and
   [closed entries](#closed-entries).
5. **Emit SMT-LIB.** One prelude per run (sorts, one mutually recursive datatype group, pure functions, axioms),
   then per query its constants, the assumptions (the step's precondition: the label is in flight, the bookkeeping,
   premises and goals hold) and the obligations (the goals after the step).
6. **Ask cvc5.** Each check runs in a solver process of its own, `verify.workers` at a time: a reused cvc5 keeps state
   between checks, so its verdicts would depend on what it ran before. Every solver, the search's too, starts only
   while those running, each counted at the most one has taken (256 MB at least), fit in `verify.solver-memory` (half the
   memory available at start); a note says when solvers waited for it. Every obligation is checked by
   asserting its negation under the assumptions made before it: `unsat` means proved, `sat` a counterexample,
   `unknown` (quantifiers can defeat the solver, or the timeout passes) is reported as not proved. A check that isn't
   quick is tried in [more ways at once](#a-slow-check-in-several-ways). A solver that runs 1 s past twice its limit is
   killed ([why](#time-limits)).
   With `verify.deterministic` these limits, and `verify.keep-timeout`, are cvc5's resource units instead, 400000 to a
   second (what cvc5 spends in one on a Ryzen 9 9950X3D): each way gets its whole share, a split's cases an even part
   of it, and one that gave up rather than ran out gets no second turn, so the verdicts don't depend on the clock. A
   check still stops at four times its limit in time, for phases cvc5 doesn't count.
   Init conditions are assumed only in the initial states, as in P. A step left unknown whose query calls a pure
   function that an init condition reading no state also calls gets a hint naming that condition: as an `axiom` it
   would hold in every step ([differences](../differences/verify-stateless-init-conditions.md)).
7. **Search for a counterexample** to whatever wasn't proved. The explicit search (below) runs beside the proof,
   smallest world first: a trace stops the proof's checks of the invariant it breaks ("refuted"), and what the proof
   proves leaves the search; the unrolling then runs only for invariants still open, in worlds the explicit search
   didn't cover. With `verify.fail-fast` the first trace from an initial state that the interpreter confirms settles every invariant
   ("stopped"), so the proof and both searches end there; what loops keep (step 5) is settled before the searches begin. In worlds of 1 to `verify.machines` machines, each
   machine's kind fixed, quantifiers over machines expand to finite conjunctions and loops over machines run per
   machine. The program is unrolled from its initial states up to `verify.depth` steps, and the solver's model is a trace,
   as TLC gives. An explicit search also runs the program in the interpreter, breadth first over concrete states from
   the solver's initial ones (up to `verify.initial` of them), up to `verify.explore` states or `verify.search-memory` MB: deep
   traces the unrolling gives up on, and steps that fail (an assertion, an unhandled event, a runtime error), loops
   and recursion run exactly. Where nothing in the program tells machines of a kind apart and a probe of the first
   states finds it pays, it keeps one state per renaming of them. It also looks for a state with no step left and a spec in a
   [hot state](../differences/verify-hot-states.md): only a [measure](#measures) settles that, so where a spec has one and no measure is
   proved of it, the search goes on to its limits after everything else is. For a step that broke
   an invariant without a trace, a state with up to `verify.messages` labels sent where the proof's invariants hold shows why
   the induction fails; when that state has null in a machine's set, seq or map keys, a hint names the variable and
   the invariant ruling it out (`!(default(T) in c.s)`). Where the init conditions leave no world an initial state, the search fails ("checked
   nothing") instead of reporting no counterexample; a step no small state can take is named, not counted as
   searched. A searched world is its machines and null, and its starting values are of their declared kinds (a
   `Node` variable holds a Node or null), as in the proof. A pure function without a body takes the values of the
   initial state's model, checked against the init conditions and axioms that call one: a model may give a set of
   ints no members though its sizeof is 1, or every int. Values that break a condition, that no P value is, or that
   the interpreter can't check aren't searched, and the stop says why, so no trace rests on them.
   `verify.strategy` picks how the proof and the search share the run: `race` (the default, as
   above), `proof` (no search: only the solver's verdicts), `proof-first` (the search starts once the proof ends,
   on what it left, with every core; verdicts are the solver's alone, never "refuted"), or `search` (no proof: every
   obligation is "not checked" and the search looks at every invariant and assertion; premises count as searched,
   not unproved). Search needs `verify.machines` above 0. The search keeps the states it has yet to expand encoded, most of
   them in a file in the cache directory (`$XDG_CACHE_HOME/pogo` or `~/.cache/pogo`); what stays in memory for good is
   about 50 bytes a state.
8. **Model-checked.** When nothing is proved wrong but something isn't proved, and the explicit search visited every
   state reachable in every world of up to `verify.machines` machines, from every initial state, the result is "not
   verified, but model-checked": what TLC reports as success for a model. It is not a proof: worlds with more
   machines, and initial states the search was held off (more than `verify.initial`, or sets, maps and seqs with more
   elements than the search's bound), are unchecked. A variable no init condition mentions, or a pure function
   without a body, gives endless initial states: the stop says which; constrain history variables in the init
   conditions. It still exits 1. A search stopped early (`verify.explore`, a machine created, a
   spec that halts, a choice it can't enumerate, an invariant the interpreter can't evaluate) checks nothing.

What each step leaves out to be fast: [the list](#what-verify-leaves-out).

## What verify leaves out

Nothing here proves more than the plain question would: each entry asks the same with less work, or asks something
harder to prove. Which rules cvc5 manages within its limits does depend on it.

### In the proof

| | What it does | Why "proved" still holds |
|---|---|---|
| Same question once | Obligations with the same text, of whichever `prove` command, share one check | The answer is the same |
| [Kept goals](#kept-goals) | A goal that is one of its assumptions, or a weaker one, needs no solver: most often a rule on something that the step didn't write | It is assumed, or follows from what is |
| Failures ruled out once | A failure, such as a null target, that one command proves impossible isn't checked in the others. A failure that several commands check gets 1 s in each first, and the whole `verify.timeout` only if none proves it | What that command proves holds in every run, so the failure can't happen in one. If its own rules turn out not to be proved, the other checks run after all |
| Only what changed | A step writes back only the variables it changed | The others are the same as before |
| [Closed entries](#closed-entries) | An entry that reads nothing of the state is run, not encoded | It does the same from every state |
| Short loops | A loop without invariants is taken to be over after one iteration, and encoded no further | Only once that is proved, within 1 s |
| Limited unrolling | `verify.unroll` iterations of a loop are followed exactly, fewer where a step's queries pass `verify.unroll-budget` | What comes after is cut at the loop's invariants, which allows every run and more |
| Near assumptions first | A query over 256 KB, most often from unrolled loops, is first tried with only the assumptions that share a constant with the goal, then with those that share one with them, and once more, 1 s each | What follows from some of the assumptions follows from all. Only `unsat` counts |
| [Several ways](#a-slow-check-in-several-ways) | A slow check is also tried with fewer assumptions, in cases and with other cvc5 options | Each way alone is a proof |
| No simplifier | A query over 1 MB runs without cvc5's simplifier, which can take a minute there and [keeps no time limit](#time-limits) | It is a step inside cvc5 that no answer needs |
| Room for solvers | A solver waits until it fits in `verify.solver-memory` | It is only an order |

### In the search for a counterexample

| | What is left out | Why no trace is lost |
|---|---|---|
| Settled rules | What the proof has proved leaves the search, and what a trace broke leaves the proof | One answer is enough |
| Smaller worlds first | A world, once smaller ones have a trace for everything it could break; the unrolling of one that the explicit search covered | The smallest trace is the one reported, and a covered world has no other |
| Worlds by kind | Worlds with the same machines in another order | They differ only in the machines' names |
| States seen | A state reached before, kept as a 64-bit hash | It goes on alike. Two states with one hash are [as unlikely as in check](check.md#what-the-search-leaves-out) |
| [Symmetry](#symmetry) | A state that is another one with machines of a kind swapped | No code can tell the two apart |
| [Choices never read](#choices-never-read) | The other values of a choice that the run made and didn't use | They give the same run |
| Entries without code | The step that enters a state without entry code | It changes nothing a rule can read, and commutes with every other step |
| Repeated messages | Of messages with the same content, all but one in what was `sent`; those in flight are all kept | `sent` says whether, not how often |
| [Order of messages](#order-of-messages) | Steps that take a message before one that P's inbox has first | No run takes them |
| States on disk | Nothing: the states still to expand are in a file, and about 50 bytes each stay in memory | |

### Proved in P

The arguments in these tables and in [check's](check.md#what-the-search-leaves-out) are written in P too, and `pogo verify` proves
them for any program: pure functions without a body stand for its code. They are in
[testdata/pogo/reductions](../../testdata/pogo/reductions):

| | For | What is proved |
|---|---|---|
| [search.p](../../testdata/pogo/reductions/search.p) | States seen, and all that makes two states count as one | A search that goes on from one state per key, with only some of the choices, finds a bug if there is one, where states with one key are alike: both break a rule or neither does, and each step of one has a step of the other, among those tried, to the same key |
| [forget.p](../../testdata/pogo/reductions/forget.p) | Dead variables, choices joined, the locals of a machine in a `receive` | States at one place in the code that differ only in locals not read again take the same steps |
| [unread.p](../../testdata/pogo/reductions/unread.p) | Choices never read | Two values of a choice never read leave the same state, but for such locals |
| [rename.p](../../testdata/pogo/reductions/rename.p) | Symmetry, worlds by kind | A state and its renaming stay each other's renaming and break the same rules, in a program that can't tell machines apart |
| [first.p](../../testdata/pogo/reductions/first.p) | Local steps first, steps apart, fewer pauses, entries without code | A search that in some states tries one machine's steps alone finds a bug if there is one, where those are apart from the others' and some way through them doesn't go round |
| [apart.p](../../testdata/pogo/reductions/apart.p), [inbox.p](../../testdata/pogo/reductions/inbox.p) | The same | A step that sends nothing, or to a machine that no other can send to first, is apart: it and any other's lead to the same state in both orders, and it stays so |
| [coins.p](../../testdata/pogo/reductions/coins.p) | Coins joined | What is built from coins with `&&`, `\|\|` and `!` can come out true and false |
| [once.p](../../testdata/pogo/reductions/once.p) | Failures ruled out once | Commands that each check some failures, and take it that the others don't happen, show together that no run fails or breaks a rule, if none rests on itself by way of others |
| [loop.p](../../testdata/pogo/reductions/loop.p) | Limited unrolling | What holds after the iterations followed, and in every state that the invariants allow after more, holds after the loop, where the last iteration followed ends in such a state |
| [order.p](../../testdata/pogo/reductions/order.p) | Order of messages | Steps taken whole are those of a run of P, which may go on with another machine at each send, exactly where the steps and messages have times by which each step takes what the inbox has first |
| [before.p](../../testdata/pogo/reductions/before.p) | Order of messages, in a proof | No run of P has a machine take a message, or the null event, while one that it wouldn't pass over waits, and was sent before that, or before all that the machine sends next |

[measure.p](../../testdata/pogo/reductions/measure.p) is about no row, but about what a proved [measure](#measures) means: from any state
after the last change of its numbers, each step of the machine that a message fits brings that message nearer to being taken, and no other
step puts it back.

The other rows have no such rule: they order or store work, ask a question once, or leave out assumptions, which only makes a
proof harder.

`TestVerifyReductions` runs these proofs, and breaks each in a few ways that must not be proved. The other tests have to show that
the Go code does what the P says. The P leaves out:

- hashes: `search.p` takes a key to be exact;
- function calls, and collections written in part, in `forget.p`;
- `new`, specs and a `goto` on its way in `rename.p`, and `new` in `apart.p`;
- the order of an inbox in `rename.p`, whose messages on their way are a bag, as in a proof; `check` keeps the order, and `verify`'s
  searches do where a trace needs it;
- in `order.p`, how the explicit search works out from the steps which messages came first, without times: `TestRandomOrders` compares
  both searches with P's inboxes on random programs;
- in `before.p`, that a proof, whose steps are whole handlers, has the same messages sent before the same ones as a run with the sends of
  several handlers mixed: each machine's own sends and takes say it. `TestRandomBefore` compares it with runs of random programs;
- halting, in `apart.p` and `forget.p`: the inbox of a machine that halted differs between the two orders, and no code reads it;
- how pogo works out what no iteration of a loop changes, in `loop.p`;
- cycles: `first.p` is about rules that a state breaks, and only `measure.p` is about liveness;
- that numbers can't go down for ever, in `measure.p`. `TestMeasureRule` looks for a run that stays hot, though a measure of it keeps the
  rule, in random programs small enough to know every run of, and `TestRandomMeasures` compares verify's verdicts with the rule there;
- the reductions together: each is proved alone.

### What each saves

Seconds to the verdict, one run each on 8 CPUs with nothing else running, where two runs of the same differ by about 10%.
The programs are translations in [pogo-testcases](https://github.com/pogo-p/pogo-testcases)' `tlaplus`, all proved but where it says so:

| Without | Paxos | EWD840 | LamportMutex | SchedulingAllocator | KeyValueStore | GermanData |
|---|---:|---:|---:|---:|---:|---:|
| nothing | 5.3 | 8.9 | 3.0 | 3.7 | 2.8 | 3.2 |
| same question once | 6.1 | 25.7 | 9.8 | 7.9 | 10.6 | 19.6 |
| kept goals | 6.8 | 10.6 | 4.2 | 5.7 | 4.7 | 5.9 |
| several ways | not proved | 15.0 | 3.4 | 3.4 | 2.6 | 3.0 |

The others matter in some programs only:

- **1 s first for a failure that several commands check**: ACP_NB takes 5 s instead of 71 s, Disruptor_MPMC 29 s instead of 81 s,
  and LamportMutex 3 s instead of 9 s.
- **Closed entries**: BlockDagTest is proved in 0.03 s. Without, it isn't proved after 63 s. SimpleMath takes 7.5 s instead of
  0.02 s.
- **Short loops**: a loop nested in another over an empty set is proved in 0.05 s. Without, it isn't after 73 s.
- **Near assumptions first**: BlockDagTest without closed entries has 390 checks over 256 KB, and this proves 374 of them. The
  run takes 68 s, and 119 s without.
- **Entries without code**: without, the search visits 1.3 times the states in TwoPhaseCommitVerification's Rounds, 1.5 times in
  GermanData and 1.6 times in EWD840.
- **Symmetry**: six machines that each count to 4 have 1,098 states instead of 55,986.
- **Choices never read**: a handler that chooses three times among 100, and reads the second choice only after some values of
  the first, and so on, is searched in 0.01 s instead of 3.7 s.
- **States on disk**: two million states of LamportMutex take 313 MB in all, and 449 MB with those still to expand in memory.

### Kept goals

pogo compares a goal with each of its assumptions, and asks cvc5 only where none gives it. An assumption gives a goal in two
ways:

- **Word for word:** the step wrote nothing that the rule reads.
- **Weaker:** the two differ only in sets that have more elements in the goal, and only where more elements make it weaker.
  Every step receives a message, which adds it to `received`. So `inflight e ==> P` is weaker after the step, as fewer
  messages are in flight, and needs no solver. `sent e ==> inflight e || P` is stronger, and goes to cvc5.

"Where" goes by the formula: `not` and the left of `==>` turn weaker into stronger, `&&`, `||`, the right of `==>`, `forall`
and `exists` keep it. Anywhere else, as beside `==`, the two must be the same.

### Closed entries

An entry is *closed* when it reads no machine variable before writing it, no payload, `this` or test parameter, doesn't
send, create, receive, announce or raise, and has no loop invariants (a run doesn't check them). It runs the same from
every state, so pogo runs it by the interpreter, as TLC evaluates an ASSUME, with every `choose`, `$` and order of a
`foreach` over a set or map tried, merging paths at a loop's head on equal states and keeping calls by their inputs. If
every run ends without failing within a million statements, its obligations hold. The step then ends in one of the runs'
ends, each variable a literal, and the goals are proved there. Otherwise the step is encoded like any other.

### A slow check, in several ways

cvc5 can drown in premises a step doesn't need, and one set of options proves at once what another never does. So a check
that takes more than 1 s gets company: the next way starts each second, or as soon as one gives up:

1. with every assumption: how each check starts;
2. with the goal before the step as the only rule assumed, and without cvc5's conflict-based instances;
3. in cases, starting with the second way: when the step stores into a map or set at key `k` and the goal quantifies a variable `x`
   that indexes it, `x == k` and `x != k` are checked in turn, without the premises after the step. At most
   `verify.split-cases` (8) cases; an obligation left unknown where that left a variable out gets a hint naming the setting;
4. with every assumption, but not asking for models, for which cvc5 takes another strategy;
5. without the premises after the step, and with cvc5's extended rewriting of quantifiers;
6. with every assumption and that rewriting, and without cvc5's extra array solver, unless the check has a constant array.

The first `unsat` proves it. `sat` counts only from the ways with every assumption. Each way gets 5 s before the first,
third and fourth get the rest of `verify.timeout`, if they ran out of time and didn't give up. With a `verify.timeout` up to
10 s there are no such turns, and a way may find no free slot in time.

### Symmetry

Machines of a kind are told apart by a `foreach`, `keys` or `values` over machines (id order), a set of them indexed, or a
param over them. Where nothing does, the search takes a world's first 4096 states both ways and keeps
symmetry where they are at least 2 states per state up to renaming, as each costs about 1.6 plain ones.

A pure function without a body over machines is no reason against it: its table of values is a part of the state, renamed
with the machines. Only where the search takes the values of one model (for a type it can't list, or given null) are the
machines told apart.

### Choices never read

The search runs a handler once per combination of its choices, but a `local = choose(...)` the run never reads can't
change it, so its other alternatives are skipped (TLC's lazy `\E`); a `choose` inside an expression is read at once.
Order tests so each comes before the next choice it reads: `ok(m1) && m2 != m1 && ok(m2)` runs n times plus n per `m1`
that passes, `m1 != m2 && ok(m1) && ok(m2)` n² times.

## Initial states

Every machine in its start state with the goto into it in flight, nothing received, the
`init-condition`s holding, and variables arbitrary otherwise. From there each spec's start entry runs, as in P before any
machine: what it does is checked, and the goals are checked after it. The search starts from states whose sets and maps hold
up to a bound of keys. The solver seldom finds models of init conditions quantified over ints and other unbounded
sorts, so the explicit search enumerates states without them. It checks each state against them, and where a state
breaks one, it adds that condition's instances at the keys where it breaks, which exclude the state. Every initial
state is still enumerated. pogo also checks that the init conditions, and each
prove command's premises and goals, don't contradict each other: a refutation is reported as "contradictory", since
every proof under those assumptions would hold vacuously. P starts every variable at its default value, so a
warning names the init conditions that no start satisfies, with a machine of each kind and every variable its
start entry doesn't set at its default, for any pure functions: the proof may then cover no run (say `n == -1` for
an `int` nothing sets). A warning, not a failure, as a condition may describe the state after the start entries ran,
and given only when the solver settles it within 2 s.

## When cvc5 needs help

With no fact missing, a true obligation can still time out:

- **An `exists` over a set or sequence**, such as a quorum, has to be found again after every step. Say it with one
  value that a step keeps, and derive the set from that in a single state (`passed` in
  [Sailfish.p](https://github.com/pogo-p/pogo-testcases/blob/main/tlaplus/specifications/dag-consensus/Sailfish.p)).
- **A `forall` inside another** is often not instantiated. State facts on a sequence's elements per index, with the
  index quantified beside the rest (`same`, there).
- **Induction**, on a path's length say, isn't something cvc5 does, nor does it build a sequence for an `exists`. A
  machine can build the path in a variable, and one that follows any path a node per event has the induction as its
  invariants
  ([ReachabilityTest.p](https://github.com/pogo-p/pogo-testcases/blob/main/tlaplus/specifications/MisraReachability/ReachabilityTest.p)).
- **Elements of a `seq[Node]`** may need an invariant that each `is Node`: a `forall (n: Node)` skips null, and
  `!= default(Node)` can be too little.

## Measures

A [measure](../differences/verify-measure.md) is an invariant with more to prove of each step. Each is a command of its own, with the
premises and the other goals of the `prove` that names it, so that what it asks doesn't slow their checks.

As an invariant it says: while the spec is hot, a message that fits `by` is on its way and *can be taken*, and while it is *warm*, no number
is below 0. Warm are the hot states, and those on a way from one to another that passes no cold state.

- **Can be taken:** the state of the machine it goes to has a handler for it or ignores it, or the machine is in a `receive` with a case for
  it. A `goto` on its way always can, as its machine takes it first, unless it is the start of a kind that a `new` makes: to a proof that
  machine is there before the `new` runs, if it ever does. Nothing that goes to a kind that may halt counts.
- Events that the program never sends are on their way in no run, so nothing is asked of them.

The rest is asked of each step that begins and ends with the spec warm, and doesn't pass a cold state. The numbers before and after are
compared from the first on, a bool as 0 or 1. Where none changes:

- the message taken didn't fit;
- each other one that could be taken before still can;
- an entry didn't `goto` a state that entries alone lead back from, by the `goto`s in their code;
- a step that passed a hot state, and didn't end in one, leaves a message that fits. `check` doesn't count such a state unless there is a
  choice in it, so a measure asks for a little more there.

And of every step, whatever the spec's state: it ends. A `while` that goes on after the iterations followed, a function that calls itself
deeper than that, and a spec's entries that go round have to be shown not to happen, each with its own failure. A `foreach` always ends.

A proved measure settles that its spec cools once all that its proof rests on is proved as well. The search then doesn't look for a run that
ends in the spec's hot state, and the warning goes. While a measure is open, nothing is "model-checked": the explicit search looks at the
states that a measure allows, not at its steps.

## Waiting, recursion and raised events

Seqs are SMT-LIB datatypes (above), strings SMT strings, floats IEEE doubles rounding to nearest even; integer `/` and
`%` truncate toward zero and fail on zero, as Go's do. An any value is a datatype: null, or a value of one of the sorts
wrapped in it; `as` checks the wrapped sort as P's cast does, and collections convert element by element. What a program
casts out of one is a value it can hold: an event is no message, and a seq is well formed. A search's initial states have
any values of all those sorts, but no collection or tuple in an any that is itself inside an any's value.

A `while` whose body may wait or leave the handler runs its first iteration from the state it starts in. Other
iterations run as their invariants say: they hold on entry and after an arbitrary iteration, and the loop ends where
they hold and it is done, or where one iteration breaks, returns or leaves the handler.

What such an iteration may change, its condition's calls included, is arbitrary before it and after the loop; the rest
stays as it was. Which is which is read off the code. pogo compares that with what the iteration then does change, and
stops with an internal error if it missed something, as the proof would be wrong. It does the same for every call.

A recursive call past `verify.unroll` makes whatever the function may change arbitrary, its result too. What may fail in
calls that deep is checked in one more run, from that state and with arbitrary arguments: of the function, and of every
other in its recursion. All deeper calls start in such a state, so one run in a step covers them, made once all that
leads to it has run. It assumes the asserts that the function begins with, as each call past `verify.unroll` is checked
for those. What the run ends in is dropped: the arbitrary state covers it. A spec's entry that its own gotos lead to again, and an event that its own handler raises
again through recursion, get such a run too. The search for a counterexample has none, as P may never reach that state.

A function that may wait or leave the handler and calls itself only as the last thing it does runs as a loop instead,
each tail call an iteration. Other recursion that may wait either returns, as above, or leaves the machine waiting
somewhere inside it: each later step there takes an event one of its receives takes, changes what it may, and waits
again or returns, the caller going on exactly. Recursion that may goto or raise may also, on a path of its own, take
each such goto (its entry's argument arbitrary) or raise (its payload arbitrary): once the handler ends, each target or
event once over all the paths to it; one reached again from its own run makes the machine arbitrary. A recursive pure
function expands four recursive calls deep; a call deeper is an arbitrary function of its arguments, as a definition
that may not terminate can't be an equation.

A `receive` ends the step: the machine waits, its locals (every function's on the way) kept in a hidden variable, and a
later step takes an in-flight event of one of the cases and runs the case, then the rest: of the block, the loop again,
the foreach's next elements (its progress kept as the elements visited, unrolled or not), the caller with the result,
the goto whose exit or `with` function received. A call that may wait inside a larger expression runs first as a
statement of its own, its result and the parts evaluated before it kept in temporaries.

A raised event is taken at once, in the same step, by the state's handler.

## Counterexample search details

Unrolling: at each depth the solver is asked whether some invariant (or an assertion in a handler) can break. pogo
keeps the trace from the smallest world, and the shortest one in it. A world stops deepening where the solver first
gives up, or once smaller worlds have a trace for everything it could break: the report says how deep each world got.

The explicit search finds the shortest traces and takes every message in flight and every outcome of each `$` and
`choose`. Entering a state without entry code is no step of it: that step changes nothing an invariant can read and
commutes with every other, so only its orders are left out. Its traces don't list that step; the unrolling's do, so the
two can count one trace's steps differently. A machine in a `receive` waits as in `check`: where it is in its code, in the
functions it is in too, is a part of the state, with the locals still read from there on. A quantifier the interpreter
can't range over (an int without a domain where the body can be false: a bound like `0 <= i && i + 1 < n` or `i in s`
before the `==>`, under a `!`, or a side of a `==` of bools) leaves that invariant to the solver, and the report says so.
So does an `e: event` that a goto on its way could decide: to a proof, as in P's verifier, that is an event too, of no
kind. `inflight e ==> !(e is eA)` is fine, `inflight e ==> e is eA` isn't. A world it covered entirely isn't unrolled.

Replay: the search uses the proofs' encoding, so each trace's steps are run in the interpreter from the model's first
state and must reach each of the model's states; the report says where they part (the encoding or the trace reader is
then wrong). The interpreter then evaluates the broken invariant in the last state, the top-level forall's variables
bound to the model's witnesses: the report says it fails there, that it HOLDS (its encoding is wrong), or what the
interpreter can't evaluate (a quantifier over ints, or over labels the body doesn't limit to sent ones). A trace
through a loop over anything but machines runs that loop by its invariants, and is marked possibly unreachable instead
of replayed.

### Order of messages

To a proof the messages on their way are in no order, unless a rule uses `before` (below). P puts each in its receiver's inbox when it is
sent, and gives a machine the first one that its state doesn't defer. Both searches begin without that order, as most traces don't need
it. Once a replayed trace takes a message before one that P gives the machine first, it is dropped, and that world is searched again with
the order kept.

A step of a trace is a whole handler, but in a run of P another machine may go on at each send. So the second of two steps may have sent its
message before the first one did. What the steps do say:

- a machine sends its messages one after the other, and what it took was sent before what it sends next;
- of the messages to a machine that it wouldn't have passed over, the one that it took was sent first.

The explicit search keeps, as a part of the state, which messages in flight came before which by these two. The unrolling gives each
message and each step a time that keeps to them. A world searched with the order has more states, so it may end sooner at a limit. A
trace that couldn't be replayed isn't looked at for its order.

`before` in a rule is the first of these two alone, which each step adds to without a look at the others. Where a rule uses it, the state
has two more parts: for each machine the messages sent before all that it sends from now on, and for each message those sent before it. A
send gives the message what its machine has, and adds the message to that. A machine that takes a message adds it and what it has. The
bookkeeping says that all of these were sent.

Each step that takes a message then assumes that none to the same machine, sent before it, still waits, unless the machine passes it over:
its state defers it, or its `receive` has no case for it. For the null event, which comes at the end of the inbox, none that the machine
has may wait. So do the checks that no event comes unhandled, and each step of the unrolling, which takes longer for it: 60 seconds
instead of 6 for the 6 steps of 3 machines in one test. The explicit search can't evaluate `before` and leaves such rules to the solver. A state before an induction step prints the order too: `eOne to B(2) (before eTwo to B(2))`.

## The contradiction check

Each run asks the solver to refute the axioms and init-conditions, and per `prove` command the bookkeeping plus
premises plus goals. The check is per command, not per step: many (machine, state, event) steps are legitimately
impossible and hold vacuously by design; what must not happen is the shared hypothesis being impossible.

Each solver is capped at 1 s (refutations take tens of milliseconds) and uses model-based instantiation, which refutes
contradicting axioms that E-matching leaves unknown. A query cvc5 rejects is asked again in a form it takes more often,
then without model-based instantiation. Two rejections are known:

- "write-chains connecting two different constant arrays": from a quantifier over sets or maps in the axioms or init
  conditions, whose instantiation candidates are store chains. The retry ranges each such quantifier over references:
  an uninterpreted sort with a function to the set or map, and one reference to the empty one. A model of the original
  is a model of this, so refuting it refutes the original; it is weaker, so the original goes first. `--dump` writes
  both, `NNN-MM.smt2` and `NNN-MM.retry.smt2`.
- "An uninterpreted constant was preregistered to the UF theory": a quantifier reading an array of machines (any
  `var of: Proc`). In the retry each array that is only read is a function. A `seq[machine]` holds its array inside a
  datatype, so cvc5 rejects the retry too, and only the run without model-based instantiation answers.

## Time limits

cvc5 1.5 doesn't check `:tlimit-per` while it simplifies a query. Substituting a long chain of definitions, each using
the one before (what an unrolled loop is), takes it far longer than the limit: 1,000 steps of a loop that empties a set
run past 15 s under a limit of 1 s, and end at 1 s with `:simplification none` and no `:produce-models` (with models
they overrun again). Smaller queries need the simplifier (without it, two TLA+ translations, echo and tcp, don't
verify), so pogo turns it off only for queries over 1 MB.
