// A lock that many clients share: only one may hold it at a time.
event eAcquire: (client: Client); // "I want the lock"
event eGranted;                   // "it's yours"
event eRelease;                   // "I'm done with it"
event eWorkDone;                  // a client tells itself that its work is over

// There's one server, and every client knows it
pure server(): Server;
init-condition server() != default(Server) && forall (s: Server) :: s == server();

machine Server {
  var owner: Client;
  start state Free {
    on eAcquire do (request: (client: Client)) {
      owner = request.client;
      send owner, eGranted;
      goto Held;
    }
  }
  state Held {
    defer eAcquire; // leave requests in the inbox until the lock is free
    on eRelease goto Free;
  }
}

machine Client {
  start state Start {
    entry {
      send server(), eAcquire, (client = this,);
      goto Asking;
    }
  }
  state Asking {
    on eGranted do {
      send this, eWorkDone;
      goto Holding;
    }
  }
  state Holding {
    on eWorkDone do {
      send server(), eRelease;
      goto Finished;
    }
  }
  state Finished {}
}
