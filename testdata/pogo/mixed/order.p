// A sends B a message, then has C send it another: B takes them in that order.
event eOne; event eAsk: (b: B); event eTwo; event eBegin; event eEnd;

machine A {
  var b: B; var c: C;
  start state Sending {
    entry {
      b = new B();
      c = new C();
      announce eBegin;
      send b, eOne;
      send c, eAsk, (b = b,);
      goto Sent;
    }
  }
  state Sent { }
}

machine B {
  var one: bool;
  start state Taking {
    on eOne do { one = true; }
    on eTwo do {
      assert one;
      announce eEnd;
      goto Done;
    }
  }
  state Done {
    ignore eOne, eTwo;
  }
}

machine C {
  start state Waiting {
    on eAsk do (q: (b: B)) { send q.b, eTwo; }
  }
}

spec Ends observes eBegin, eEnd {
  start cold state Idle {
    on eBegin do { goto Open; }
    ignore eEnd;
  }
  hot state Open {
    on eEnd do { goto Over; }
    ignore eBegin;
  }
  cold state Over {
    ignore eBegin, eEnd;
  }
}

pure a(): A;
axiom a() != default(A) && forall (x: A) :: x == a();
init-condition forall (b: B) :: !b.one;
pure moves(e: event): bool = e is eAsk || e is eTwo;
invariant told: forall (e: event) :: inflight e ==> !(e is eBegin) && !(e is eEnd);
invariant fresh: !started a() ==> Ends is Idle && (forall (b: B) :: b is Taking) && forall (e: event) :: inflight e ==> !(e is eOne) && !moves(e);
invariant alone: forall (e: event, f: event) :: inflight e && inflight f && moves(e) && moves(f) ==> e == f;
invariant first: forall (y: eTwo, b: B) :: inflight y && y targets b && !b.one ==> exists (x: eOne) :: x targets b && x before y;
invariant chain: forall (q: eAsk) :: inflight q && !q.b.one ==> exists (x: eOne) :: x targets q.b && x before q;
invariant ones: forall (e: eOne) :: inflight e ==> exists (b: B) :: e targets b;
invariant asks: forall (e: eAsk) :: inflight e ==> e.b != default(B) && e.b is Taking && exists (c: C) :: e targets c;
invariant twos: forall (e: eTwo) :: inflight e ==> exists (b: B) :: e targets b && b is Taking;
invariant owes: Ends is Open ==> exists (e: event) :: inflight e && moves(e);
measure ends for Ends: (exists (e: eAsk) :: inflight e, exists (e: eTwo) :: inflight e, exists (e: eOne) :: inflight e)
  by (e: event) :: moves(e);

test run [main=A]: assert Ends in { A, B, C };
