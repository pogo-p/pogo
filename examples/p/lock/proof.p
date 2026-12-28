// The proof, for pogo verify: any number of clients. docs/invariants.md builds it up.

// How it starts: nobody has the lock
init-condition !OneAtATime.held;

// The rule
invariant oneHolder: forall (a: Client, b: Client) :: a is Holding && b is Holding ==> a == b;

// Why it's true: the lock is in one place. It's on its way to its owner, with the owner, or on its way back.
invariant granted: forall (e: eGranted, c: Client) :: inflight e && e targets c ==>
  c is Asking && server() is Held && server().owner == c;
invariant holding: forall (c: Client) :: c is Holding ==> server() is Held && server().owner == c;
invariant released: forall (e: eRelease) :: inflight e ==>
  server() is Held && server().owner is Finished && !OneAtATime.held;
invariant specAgrees: OneAtATime.held ==> server() is Held;

// A client asks once, then waits for the answer
invariant asking: forall (e: eAcquire) :: inflight e ==> e.client is Asking;
invariant asksOnce: forall (e: eAcquire, f: eAcquire) :: inflight e && inflight f && e.client == f.client ==> e == f;
invariant notBoth: forall (e: eGranted, f: eAcquire) :: inflight e && inflight f ==> !(e targets f.client);
invariant working: forall (e: eWorkDone, c: Client) :: inflight e && e targets c ==> c is Holding;

// There's never more than one of these on its way
invariant oneGrant: forall (e: eGranted, f: eGranted) :: inflight e && inflight f ==> e == f;
invariant oneDone: forall (e: eWorkDone, f: eWorkDone) :: inflight e && inflight f ==> e == f;
invariant oneRelease: forall (e: eRelease, f: eRelease) :: inflight e && inflight f ==> e == f;

// Who gets which event
invariant oneServer: server() != default(Server) && forall (s: Server) :: s == server();
invariant toServer: forall (e: event, m: machine) ::
  inflight e && e targets m && (e is eAcquire || e is eRelease) ==> m == server();
invariant toClient: forall (e: event, m: machine) ::
  inflight e && e targets m && (e is eGranted || e is eWorkDone) ==> m is Client;
