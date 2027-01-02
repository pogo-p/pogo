# Differences from P

How pogo departs from upstream P ([p-org/P](https://github.com/p-org/P)). Where P's verifier is unsound (it accepts a
claim that doesn't hold), pogo doesn't follow it.

## pogo rejects what P accepts

| Page | In one line |
|---|---|
| [Goals checked in the initial states](verify-initial-states.md) | An invariant that's false at the start fails |
| [Contradictory assumptions](verify-contradictions.md) | A proof that holds only because its assumptions clash fails |
| [Runtime failures are obligations](verify-runtime-failures.md) | A proof must rule out sends to null, missing keys and the like |
| [A machine variable holds its own kind](verify-machine-kinds.md) | A proof must rule out an `N` in a `K` variable |
| [Observing after a send](verify-observe-after-send.md) | A spec mustn't observe an event after a send in the same step |
| [A spec handles what it observes](verify-spec-handles.md) | An event that a spec's state has no handler for fails |
| [Messages taken without a handler](verify-messages-dropped.md) | An ignored event, or `halt`, doesn't stay in flight |
| [`on null`](verify-null-event.md) | P's verifier leaves these handlers out |
| [Unproven premises fail](verify-unproven-premises.md) | Using a lemma nothing proves fails the run |
| [Proof constructs in proof contexts](verify-proof-contexts.md) | Quantifiers and the like can't appear in ordinary code |
| [Hot states](verify-hot-states.md) | A run that ends with a spec in a `hot` state fails |
| [Tests with another machine in place](verify-test-bindings.md) | A proof says nothing of a test with `Broken -> Server`: pogo warns |
| [Tutorial verdicts](tutorial-verdicts.md) | Six of P's verification tutorials don't verify as shipped |
| [Module-system regressions](module-system-regressions.md) | Three programs P labels correct have real bugs |

## Works in pogo, not in P

| Page | In one line |
|---|---|
| [`announce`](verify-announce.md) | P's verifier crashes on it |
| [`sizeof`](verify-sizeof.md) | P's verifier crashes on it |
| [`$` and `$$`](verify-nondet.md) | P's verifier crashes on most uses |
| [`null`](verify-null.md) | P's verifier crashes on it |
| [`as` casts](verify-cast.md) | P's verifier crashes on them |
| [Function calls inside expressions](verify-funcall.md) | P's verifier crashes on them |
| [`x = f()` on a machine's own function](verify-funcall-own.md) | P's verifier fails on its own code |
| [`on e goto S` handlers](verify-goto-handler.md) | P's verifier crashes on them |
| [Two Proof blocks proving one goal](verify-duplicate-proof-goal.md) | P's verifier crashes on this |
| [Entry before events](verify-entry-before-events.md) | True invariants that P's encoding can fail |
| [Counterexamples](verify-counterexamples.md) | What isn't proved comes with a failing run or state |
| [`started m`](verify-started.md) | Say that a machine ran its start entry |
| [`waiting m`, `waiting m for eX`](verify-waiting.md) | Say that a machine is in a `receive` |
| [`e before f`, `e before m`](verify-before.md) | Say which message was sent first, and prove what rests on that |
| [`measure`](verify-measure.md) | Prove that a spec leaves its `hot` states |
| [`visited` and `old(x)` in foreach invariants](verify-foreach-visited-old.md) | Say what a loop has done so far |
| [A machine in a set of one kind, in proofs](verify-machine-in-kind-set.md) | Say that a set's members are of one kind |
| [Casting an event to its kind (`e as eX`)](verify-event-cast.md) | pogo accepts it, P doesn't |
| [Smaller gaps](smaller-gaps.md) | `seq` in proofs, proofs beside tests in one file, and seven more |

### Why pogo may add to P's proofs

`started`, `waiting`, `before` and `measure` aren't in P, and its compiler rejects a file that uses one. Without them, some correct programs
have no proof. They take nothing away from P:

- **No P program changes.** Each stands where P allows no name, as in `started m`, `x before y` or `measure m for S`. So no file that P
  accepts uses one, and a variable of that name still works.
- **They're only for proofs.** Machines and specs can't do anything with them, so what runs stays plain P.
- **They let nothing wrong through.** `started` and `waiting` only read the state. `before` leaves out only steps that no run of P takes, and
  a `measure` is one thing more to prove. A proof in P says why, for [`before`](../../testdata/pogo/reductions/before.p) and for
  [`measure`](../../testdata/pogo/reductions/measure.p).

Keep the rules that use them in a file that you don't give to P. P's checker rejects each file with a `pure` or an `invariant` as it is.

## Differs in use, or isn't supported

| Page | In one line |
|---|---|
| [No .pproj](no-pproj.md) | Pass files or directories instead |
| [Foreign functions don't run](foreign-functions.md) | No C# or Java: give them a body in P |
| [No size caps, one statement budget](no-caps.md) | Only memory limits sizes; endless steps are reported |
| [Operands are read from left to right](operand-order.md) | P reads some variables after a later call |
| [Schedulers, coverage, codegen](schedulers.md) | No compiling P; two of P's scheduler families are left out |
| [Where proofs over-approximate](verify-unsupported.md) | Some correct programs may not prove |
| [Solver verdicts](verify-solver-verdicts.md) | A different solver, and unknown isn't proved |
| [Unbounded ints in proofs](verify-unbounded-ints.md) | Proofs don't cover overflow |
| [Init conditions that read no state](verify-stateless-init-conditions.md) | pogo hints at stating them as axioms |
