// A client waits for its answer in a receive. Only `waiting` says that the answer on its way will be taken: a client that waits is
// in the same state, with the same variables, as one that doesn't.
event eAsk: (client: Client);
event eAnswer;

pure server(): Server;
axiom server() != default(Server);

machine Server {
  start state Up {
    on eAsk do (r: (client: Client)) { send r.client, eAnswer; }
  }
}

machine Client {
  start state Asking {
    entry {
      send server(), eAsk, (client = this,);
      receive { case eAnswer: { } }
    }
  }
}

invariant asked: forall (e: eAsk) :: inflight e ==> waiting e.client for eAnswer;
invariant answered: forall (e: eAnswer, c: Client) :: inflight e && e targets c ==> waiting c for eAnswer;

// A client has one thing on its way: its question, or the answer
invariant oneAsk: forall (e: eAsk, f: eAsk) :: inflight e && inflight f && e.client == f.client ==> e == f;
invariant oneAnswer: forall (e: eAnswer, f: eAnswer, c: Client) :: inflight e && inflight f && e targets c && f targets c ==> e == f;
invariant askOrAnswer: forall (e: eAsk, f: eAnswer) :: inflight e && inflight f ==> !(f targets e.client);

invariant toServer: forall (e: eAsk, m: machine) :: inflight e && e targets m ==> m is Server;
invariant toClient: forall (e: eAnswer, m: machine) :: inflight e && e targets m ==> m is Client;
