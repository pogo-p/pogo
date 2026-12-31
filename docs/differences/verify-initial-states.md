# Every goal is checked in the initial states

P's verifier checks a `prove` command's goals only after each step, never in the initial states. pogo checks them there
too, so it's stricter than P.

```p
invariant bad: forall (e1: eVote, e2: eVote) :: e1.voter == e2.voter ==> e1 == e2;
```

P passes this although it's false in every state: it ranges over every label, sent or not, so no step can break it.
pogo reports it at the initial states.

**Why:** induction needs a base case, so P's check is unsound without it. (P only checks the default command's premises
there.)

For this reason three of P's tutorials don't verify under pogo ([tutorial-verdicts](tutorial-verdicts.md)). pogo also
checks that the assumptions themselves can hold ([verify-contradictions](verify-contradictions.md)).

An `init-condition` says what holds before anything runs. The `entry` of each spec's start state runs next, before any
machine, and pogo checks the goals after it:

```p
spec Total observes eAdd {
    var sum: int;
    start state Init { entry { sum = 5; } }
}
init-condition Total.sum == 0;
invariant five: Total.sum == 5;
```

Here `five` holds, and an invariant `Total.sum == 0` doesn't.
