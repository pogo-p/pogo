// retry.p without the bug: the client retries for ever, so the search must cut the retry loop as a revisit.
event eReq: machine;
event eResp;
event eLost;

machine Server {
  start state Serve {
    on eReq do (c: machine) {
      if (choose(10) == 9) { send c, eLost; } else { send c, eResp; }
    }
  }
}

machine Main {
  var server: machine;
  var tries: int;
  start state Init {
    entry { server = new Server(); goto Asking; }
  }
  state Asking {
    entry {
      tries = tries + 1;
      if (tries > 6) { tries = 6; }
      send server, eReq, this;
    }
    on eLost goto Asking;
    on eResp goto Done;
  }
  state Done {}
}
