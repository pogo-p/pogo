// Clients that are there from the start take two turns each with a lock, and ask for the second before they end the first.
event eName: (c: Client); event eLock: (c: Client); event eGrant; event eUnlock; event eOver;

machine Client {
  var l: Lock; var turns: int;
  start state Idle {
    entry {
      send l, eName, (c = this,);
      send l, eLock, (c = this,);
    }
    on eGrant do {
      turns = turns + 1;
      if (turns < 2) {
        send l, eLock, (c = this,);
      }
      send l, eUnlock;
    }
  }
}

machine Lock {
  var user: Client; var named: set[Client];
  start state Free {
    on eName do name;
    on eLock do (q: (c: Client)) {
      assert q.c in named;
      user = q.c;
      send user, eGrant;
      goto Held;
    }
  }
  state Held {
    defer eLock;
    on eName do name;
    on eUnlock do {
      announce eOver;
      goto Free;
    }
  }
  fun name(q: (c: Client)) {
    named += (q.c);
  }
}

spec Mutex observes eGrant, eOver {
  start state Open {
    on eGrant do { goto Shut; }
    on eOver do { assert false; }
  }
  state Shut {
    on eOver do { goto Open; }
    on eGrant do { assert false; }
  }
}

pure lock(): Lock;
axiom lock() != default(Lock) && forall (l: Lock) :: l == lock();
init-condition forall (c: Client) :: c.l == lock() && c.turns == 0;
init-condition forall (l: Lock) :: l.user == default(Client) && l.named == default(set[Client]);
invariant same: forall (c: Client) :: c.l == lock();
invariant names: forall (e: eName) :: inflight e ==> e targets lock();
invariant asks: forall (e: eLock) :: inflight e ==> e targets lock() && e.c != default(Client) && started e.c && e.c.turns < 2;
invariant asks_once: forall (e: eLock, f: eLock) :: inflight e && inflight f && e.c == f.c ==> e == f;
invariant first: forall (e: eLock) :: inflight e && !(e.c in lock().named) ==> exists (n: eName) :: n.c == e.c && n before e;
invariant grants: forall (e: eGrant) :: inflight e ==> e targets lock().user && lock() is Held && lock().user.turns < 2 && lock().user in lock().named;
invariant granted: forall (e: eGrant, f: eLock) :: inflight e && inflight f ==> f.c != lock().user;
invariant unlocks: forall (e: eUnlock) :: inflight e ==> e targets lock() && lock() is Held;
invariant grant: forall (e: eGrant, f: eGrant) :: inflight e && inflight f ==> e == f;
invariant unlock: forall (e: eUnlock, f: eUnlock) :: inflight e && inflight f ==> e == f;
invariant free: lock() is Free ==> Mutex is Open;
invariant over: forall (e: eOver) :: inflight e ==> false;
invariant both: forall (e: eGrant, f: eUnlock) :: inflight e && inflight f ==> false;
invariant held: lock() is Held ==> Mutex is Shut &&
  ((exists (e: eGrant) :: inflight e && e targets lock().user) || exists (e: eUnlock) :: inflight e && e targets lock());
invariant fresh: forall (c: Client) :: !started c ==> c.turns == 0 && lock().user != c;
invariant waits: forall (c: Client) :: started c && c.turns < 2 ==>
  (exists (e: eLock) :: inflight e && e.c == c) || lock().user == c && exists (e: eGrant) :: inflight e && e targets c;
