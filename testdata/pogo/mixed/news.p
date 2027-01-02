// A paper makes two readers, tells each of every issue, and takes what they say back.
event eIssue: (n: int, by_: Paper); event eRead: (reader: Reader, n: int); event ePrint;

machine Paper {
  var readers: set[Reader]; var n: int; var read: int;
  start state Open {
    entry {
      var i: int;
      while (i < 2) {
        readers += (new Reader());
        i = i + 1;
      }
      send this, ePrint;
    }
    on ePrint do {
      var r: Reader;
      n = n + 1;
      foreach (r in readers)
        invariant forall (e: eIssue) :: inflight e ==> e.n <= n && e.n > 0 && e.by_ == this && exists (x: Reader) :: e targets x;
        invariant forall (e: eRead) :: inflight e ==> e.n <= n && e.n > 0 && e targets this;
        invariant forall (e: ePrint) :: inflight e ==> e targets this;
      {
        send r, eIssue, (n = n, by_ = this);
      }
      if (n < 2) {
        send this, ePrint;
      }
    }
    on eRead do (x: (reader: Reader, n: int)) {
      assert x.n <= n;
      read = read + 1;
    }
  }
}

machine Reader {
  var last: int;
  start state Reading {
    on eIssue do (x: (n: int, by_: Paper)) {
      assert x.n > 0;
      last = x.n;
      send x.by_, eRead, (reader = this, n = x.n);
    }
  }
}

pure paper(): Paper;
axiom paper() != default(Paper) && forall (p: Paper) :: p == paper();
init-condition paper().n == 0 && paper().read == 0 && paper().readers == default(set[Reader]) && forall (r: Reader) :: r.last == 0;
invariant issues: forall (e: eIssue) :: inflight e ==> e.n <= paper().n && e.n > 0 && e.by_ == paper() && exists (x: Reader) :: e targets x;
invariant reads: forall (e: eRead) :: inflight e ==> e.n <= paper().n && e.n > 0 && e targets paper();
invariant prints: forall (e: ePrint) :: inflight e ==> e targets paper();
invariant lasts: forall (r: Reader) :: r.last <= paper().n && r.last >= 0;
invariant counts: paper().n >= 0 && paper().read >= 0;
invariant known: !(default(Reader) in paper().readers);

test run [main=Paper]: { Paper, Reader };
