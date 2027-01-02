// A boss gives a worker that it makes a job, done a tick at a time, and halts once the worker says so. The worker defers what comes too early.
event eJob: (n: int, boss: Boss); event eTick; event eDone; event eBegin; event eEnd;

machine Boss {
  var w: Worker; var n: int;
  start state Waiting {
    entry {
      w = new Worker();
      n = 2;
      announce eBegin;
      send w, eJob, (n = n, boss = this);
    }
    on eDone do { raise halt; }
  }
}

machine Worker {
  var left: int; var boss: Boss;
  start state Idle {
    defer eTick;
    on eJob do (j: (n: int, boss: Boss)) {
      left = j.n;
      boss = j.boss;
      send this, eTick;
      goto Busy;
    }
  }
  state Busy {
    defer eJob;
    entry { assert left > 0; }
    on eTick do {
      left = left - 1;
      if (left == 0) {
        announce eEnd;
        send boss, eDone;
        goto Rest;
      } else {
        send this, eTick;
      }
    }
  }
  state Rest {
    ignore eTick, eJob;
  }
}

spec Works observes eBegin, eEnd {
  var begun: int;
  start cold state Idle {
    on eBegin do {
      begun = begun + 1;
      goto Open;
    }
    ignore eEnd;
  }
  hot state Open {
    on eEnd do {
      assert begun == 1;
      goto Over;
    }
    ignore eBegin;
  }
  cold state Over {
    ignore eBegin, eEnd;
  }
}

pure boss(): Boss;
axiom boss() != default(Boss) && forall (b: Boss) :: b == boss();
init-condition Works.begun == 0 && forall (w: Worker) :: w.left == 0;
pure working(e: event): bool = e is eJob || e is eTick;
invariant told: forall (e: event) :: inflight e ==> !(e is eBegin) && !(e is eEnd);
invariant fresh: !started boss() ==> Works is Idle && Works.begun == 0 && forall (e: event) :: inflight e ==> !working(e);
invariant unused: !started boss() ==> forall (w: Worker) :: w is Idle && w.left == 0;
invariant begun: Works is Open ==> Works.begun == 1 && started boss() && boss().w != default(Worker);
invariant stays: forall (e: halt, w: Worker) :: !(inflight e && e targets w);
invariant jobs: forall (e: eJob) :: inflight e ==> e.n == 2 && e.boss == boss() && e targets boss().w && boss().w is Idle && boss().w.left == 0;
invariant ticks: forall (e: eTick) :: inflight e ==> e targets boss().w && boss().w is Busy;
invariant open: forall (e: event) :: inflight e && working(e) ==> Works is Open;
invariant dones: forall (e: eDone) :: inflight e ==> e targets boss();
invariant busy: forall (w: Worker) :: w is Busy ==> w.left > 0 && w.boss == boss();
invariant alone: forall (e: event, f: event) :: inflight e && inflight f && working(e) && working(f) ==> e == f;
invariant owes: Works is Open ==> exists (e: event) :: inflight e && working(e);
measure works for Works: (exists (e: eJob) :: inflight e, boss().w.left) by (e: event) :: working(e);

test run [main=Boss]: assert Works in { Boss, Worker };
