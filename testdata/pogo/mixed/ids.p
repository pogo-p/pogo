// A client makes a server and asks it with a fresh id each time. An answer is to a question that is still open.
event eReq: (from: Client, id: int); event eResp: (id: int); event eBegin; event eEnd;

machine Server {
  var served: int;
  start state Serving {
    on eReq do (r: (from: Client, id: int)) {
      served = served + 1;
      send r.from, eResp, (id = r.id,);
    }
  }
}

machine Client {
  var s: Server; var next: int; var open: set[int];
  start state Asking {
    entry {
      s = new Server();
      announce eBegin;
      ask();
      ask();
    }
    on eResp do (r: (id: int)) {
      assert r.id in open;
      open -= (r.id);
      if (next < 3) {
        ask();
      } else if (sizeof(open) == 0) {
        announce eEnd;
        goto Done;
      }
    }
  }
  state Done { }
  fun ask() {
    open += (next);
    send s, eReq, (from = this, id = next);
    next = next + 1;
  }
}

spec Answers observes eBegin, eEnd {
  start cold state Idle {
    on eBegin do { goto Open; }
    ignore eEnd;
  }
  hot state Open {
    on eEnd do { goto Idle; }
    ignore eBegin;
  }
}

pure client(): Client;
axiom client() != default(Client) && forall (c: Client) :: c == client();
init-condition client().next == 0 && client().open == default(set[int]);
invariant told: forall (e: event) :: inflight e ==> !(e is eBegin) && !(e is eEnd);
invariant low: forall (i: int) :: i in client().open ==> i < client().next;
invariant reqs: forall (e: eReq) :: inflight e ==> e.from == client() && e.id in client().open && exists (s: Server) :: e targets s;
invariant resps: forall (e: eResp) :: inflight e ==> e targets client() && e.id in client().open;
invariant one_req: forall (e: eReq, f: eReq) :: inflight e && inflight f && e.id == f.id ==> e == f;
invariant one_resp: forall (e: eResp, f: eResp) :: inflight e && inflight f && e.id == f.id ==> e == f;
invariant one_of: forall (e: eReq, f: eResp) :: inflight e && inflight f ==> e.id != f.id;
invariant begun: started client() ==> client().s != default(Server);
invariant fresh: !started client() ==> client() is Asking && Answers is Idle && client().next == 0 && client().open == default(set[int]) && forall (e: event) :: inflight e ==> !(e is eResp) && !(e is eReq);
invariant done: client() is Done ==> forall (i: int) :: !(i in client().open);

test run [main=Client]: assert Answers in { Client, Server };
