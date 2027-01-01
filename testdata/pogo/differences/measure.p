// A measure proves that the worker finishes: docs/differences/verify-measure.md.
event eBegin; event eStep; event eDone;

machine Worker {
  var left: int;
  start state On {
    entry { left = 3; announce eBegin; send this, eStep; }
    on eStep do {
      left = left - 1;
      if (left == 0) { announce eDone; } else { send this, eStep; }
    }
  }
}

spec Finishes observes eBegin, eDone {
  start cold state Idle { on eBegin goto Waiting; ignore eDone; }
  hot state Waiting { on eDone goto Idle; ignore eBegin; }
}

pure worker(): Worker;
axiom forall (w: Worker) :: w == worker(); // there is one

invariant busy: Finishes is Waiting ==> started worker() && worker().left > 0;
invariant steps: forall (e: event) :: inflight e ==> !(e is eBegin) && !(e is eDone);

measure finishes for Finishes: (worker().left) by (e: event) :: e is eStep;
