// A client asks a server it makes, waits for each answer in a receive, and then has a logger halt.
event eGo; event eAsk: (from: Client); event eAnswer; event eBye; event eBegin; event eEnd;

machine Client {
  var s: Server; var l: Logger; var left: int;
  start state Asking {
    entry {
      left = 2;
      s = new Server();
      l = new Logger();
      announce eBegin;
      send this, eGo;
    }
    on eGo do {
      send s, eAsk, (from = this,);
      receive {
        case eAnswer: { left = left - 1; }
      }
      if (left == 0) {
        announce eEnd;
        send l, eBye;
      } else {
        send this, eGo;
      }
    }
  }
}

machine Server {
  var asked: int;
  start state Serving {
    on eAsk do (q: (from: Client)) {
      asked = asked + 1;
      send q.from, eAnswer;
    }
  }
}

machine Logger {
  start state Logging {
    on eBye do { raise halt; }
  }
}

spec Served observes eBegin, eEnd {
  start cold state Idle {
    on eBegin do { goto Owing; }
    on eEnd do { assert false; }
  }
  hot state Owing {
    on eEnd do { goto Idle; }
    ignore eBegin;
  }
}

pure client(): Client;
axiom client() != default(Client) && forall (c: Client) :: c == client();
pure working(e: event): bool = e is eGo || e is eAsk || e is eAnswer;
invariant told: forall (e: event) :: inflight e ==> !(e is eBegin) && !(e is eEnd);
invariant stays: forall (e: halt) :: !(inflight e);
invariant gos: forall (e: eGo) :: inflight e ==> e targets client() && started client() && !waiting client() && Served is Owing;
invariant asks: forall (e: eAsk) :: inflight e ==> e.from == client() && e targets client().s && waiting client() for eAnswer;
invariant answers: forall (e: eAnswer) :: inflight e ==> e targets client() && waiting client() for eAnswer;
invariant byes: forall (e: eBye) :: inflight e ==> exists (l: Logger) :: e targets l;
invariant one: forall (e: event, f: event) :: inflight e && inflight f && working(e) && working(f) ==> e == f;
invariant owes: Served is Owing ==> started client() && client().left > 0 && exists (e: event) :: inflight e && working(e);
invariant waits: waiting client() ==> Served is Owing;
invariant has: started client() ==> client().s != default(Server) && client().l != default(Logger);
measure served for Served: (client().left, exists (e: eGo) :: inflight e, exists (e: eAsk) :: inflight e) by (e: event) :: working(e);

test run [main=Client]: assert Served in { Client, Server, Logger };
