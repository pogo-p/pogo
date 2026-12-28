// A rule that watches the events: between two grants there's a release
spec OneAtATime observes eGranted, eRelease {
  var held: bool;
  start state Watching {
    on eGranted do {
      assert !held, "two clients hold the lock";
      held = true;
    }
    on eRelease do { held = false; }
  }
}

// A small world to try it in
machine ThreeClients {
  start state Init {
    entry {
      new Server();
      new Client();
      new Client();
      new Client();
    }
  }
}

test threeClients [main=ThreeClients]:
  assert OneAtATime in { ThreeClients, Server, Client };
