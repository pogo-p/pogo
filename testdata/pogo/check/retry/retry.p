// A client retries a request; the claim is "6 retries are always enough".
// The network loses 1 in 10 messages, so the bug needs 6 losses in a row: 1 schedule in a million.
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
      assert tries <= 6, "gave up: 6 requests lost in a row";
      send server, eReq, this;
    }
    on eLost goto Asking;
    on eResp goto Done;
  }
  state Done {}
}
