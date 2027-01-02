// A worker defers its steps until it is told to begin, and raises the next one itself.
event eStep; event eGo; event eNext; event eBegin; event eEnd;

machine Worker {
  var left: int; var ticks: int;
  start state Waiting {
    defer eStep;
    entry {
      left = 2;
      announce eBegin;
      send this, eStep;
      send this, eGo;
    }
    on eGo do { goto Working; }
    exit { ticks = ticks + 1; }
  }
  state Working {
    ignore eGo;
    entry { assert ticks == 1; }
    on eStep do {
      left = left - 1;
      if (left == 0) {
        announce eEnd;
        goto Over;
      } else {
        raise eNext;
      }
    }
    on eNext do {
      send this, eStep;
    }
  }
  state Over {
    ignore eStep, eGo, eNext;
  }
}

spec Ends observes eBegin, eEnd {
  var ends: int;
  start cold state Idle {
    on eBegin do { goto Busy; }
    ignore eEnd;
  }
  hot state Busy {
    on eEnd do {
      ends = ends + 1;
      assert ends == 1;
      goto Idle;
    }
    ignore eBegin;
  }
}

pure worker(): Worker;
axiom worker() != default(Worker) && forall (w: Worker) :: w == worker();
init-condition Ends.ends == 0 && worker().ticks == 0 && worker().left == 0;
invariant told: forall (e: event) :: inflight e ==> !(e is eBegin) && !(e is eEnd);
invariant fresh: !started worker() ==> Ends is Idle && Ends.ends == 0 && worker().ticks == 0 && worker().left == 0 && worker() is Waiting;
invariant quiet: !started worker() ==> forall (e: event) :: inflight e ==> !(e is eStep) && !(e is eGo) && !(e is eNext);
invariant waits: started worker() && worker() is Waiting ==> worker().left == 2 && worker().ticks == 0 && Ends is Busy && exists (e: eGo) :: inflight e && e targets worker();
invariant works: worker() is Working ==> worker().left > 0 && worker().ticks == 1 && Ends is Busy;
invariant over: worker() is Over ==> Ends is Idle && worker().left == 0;
invariant ends: Ends is Busy ==> started worker() && Ends.ends == 0;
invariant nexts: forall (e: eNext) :: inflight e ==> worker() is Working && forall (f: eStep) :: inflight f ==> false;
invariant gos: forall (e: eGo) :: inflight e ==> worker() is Waiting;
invariant one_step: forall (e: eStep, f: eStep) :: inflight e && inflight f ==> e == f;
invariant one_next: forall (e: eNext, f: eNext) :: inflight e && inflight f ==> e == f;
invariant one_go: forall (e: eGo, f: eGo) :: inflight e && inflight f ==> e == f;
invariant owes: Ends is Busy ==> exists (e: event) :: inflight e && (e is eStep || e is eNext) && e targets worker();
invariant steps: forall (e: eStep) :: inflight e ==> Ends is Busy;
measure ends_work for Ends: (worker().left, exists (e: eGo) :: inflight e, exists (e: eNext) :: inflight e) by (e: event) :: e is eGo || e is eNext || e is eStep && worker() is Working;

test run [main=Worker]: assert Ends in { Worker };
