// Clients ask for a lock, which defers them while one has it.
event eGo: (l: Lock); event eLock: (c: Client); event eGrant; event eUnlock;

machine Main {
  start state S {
    entry {
      var l: Lock; var c: Client;
      l = new Lock();
      c = new Client();
      send c, eGo, (l = l,);
      c = new Client();
      send c, eGo, (l = l,);
    }
  }
}

machine Client {
  var l: Lock; var has: bool;
  start state Idle {
    on eGo do (g: (l: Lock)) {
      l = g.l;
      send l, eLock, (c = this,);
      receive {
        case eGrant: { has = true; }
      }
      assert has;
      has = false;
      send l, eUnlock;
    }
  }
}

machine Lock {
  var user: Client;
  start state Free {
    on eLock do (q: (c: Client)) {
      user = q.c;
      send user, eGrant;
      goto Held;
    }
  }
  state Held {
    defer eLock;
    on eUnlock do { goto Free; }
  }
}

spec Mutex observes eLock, eGrant, eUnlock {
  start state Open {
    on eGrant do { goto Shut; }
    ignore eLock;
    on eUnlock do { assert false; }
  }
  state Shut {
    on eUnlock do { goto Open; }
    ignore eLock;
    on eGrant do { assert false; }
  }
}

pure lock(): Lock;
axiom lock() != default(Lock) && forall (l: Lock) :: l == lock();
init-condition forall (c: Client) :: !c.has;
pure turn(e: event): bool = e is eGrant || e is eUnlock;
invariant gos: forall (e: eGo) :: inflight e ==> e.l == lock() && exists (c: Client) :: e targets c;
invariant asks: forall (e: eLock) :: inflight e ==> e targets lock() && waiting e.c for eGrant && !e.c.has;
invariant asks_once: forall (e: eLock, f: eLock) :: inflight e && inflight f && e.c == f.c ==> e == f;
invariant grants: forall (e: eGrant) :: inflight e ==> e targets lock().user && waiting lock().user for eGrant && lock() is Held && Mutex is Shut;
invariant granted: forall (e: eGrant, f: eLock) :: inflight e && inflight f ==> f.c != lock().user;
invariant unlocks: forall (e: eUnlock) :: inflight e ==> e targets lock() && lock() is Held && Mutex is Open;
invariant one: forall (e: event, f: event) :: inflight e && inflight f && turn(e) && turn(f) ==> e == f;
invariant free: lock() is Free ==> Mutex is Open && forall (e: event) :: inflight e ==> !turn(e);
invariant waits: forall (c: Client) :: waiting c ==> c.l == lock() && !c.has;
invariant idle: forall (c: Client) :: !c.has;

test run [main=Main]: assert Mutex in { Main, Client, Lock };
