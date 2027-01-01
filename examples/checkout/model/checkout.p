// The model of POST /payments, for requests with the same Idempotency-Key. Each SQL statement is one step of the machine Store.
event eClaim: Request;
event eClaimed: bool;
event eFinish;
event eRelease;
event eCharge: Request;
event eCharged: bool;       // the provider's answer: false if it refuses the card
event eNoAnswer;            // the request to the provider times out, or its connection breaks
event eMoneyTaken;          // for the rule

// The row of the key
machine Store {
  var claimed: bool;
  var paid: bool;
  start state Open {
    on eClaim do (request: Request) {
      // $: the claim is older than claimTime. Its server may have died, or only be slow
      if (!claimed || (!paid && $)) {
        claimed = true;
        send request, eClaimed, true;
      } else {
        send request, eClaimed, false;
      }
    }
    on eFinish do { if ($) { paid = claimed; } } // else the database fails
    on eRelease do { if ($ && !paid) { claimed = false; } }
  }
}

// The payment provider: one charge for each key, as its documentation promises
machine Provider {
  var charged: bool;
  start state Open {
    on eCharge do (request: Request) {
      if (!charged) {
        if ($) { send request, eCharged, false; return; }
        charged = true;
        announce eMoneyTaken;
      }
      send request, eCharged, true;
    }
  }
}

// One call of pay. The client's next try is another Request
machine Request {
  var store: Store;
  var provider: Provider;
  start state Claiming {
    entry (at: (store: Store, provider: Provider)) {
      store = at.store;
      provider = at.provider;
      send store, eClaim, this;
    }
    on eClaimed do (mine: bool) {
      if (mine) { goto Charging; }
      goto Answered; // with the receipt of whoever claimed it, which changes nothing
    }
  }
  state Charging {
    entry {
      if ($) { goto Dead; } // the server dies here, or any time below
      send provider, eCharge, this;
      if ($) { send this, eNoAnswer; }
    }
    on eCharged do (ok: bool) {
      if ($) { goto Dead; }
      if (ok) { send store, eFinish; } else { send store, eRelease; }
      goto Answered; // it waits for the database, but does the same whether that worked or not
    }
    on eNoAnswer do {
      if ($) { goto Dead; }
      send store, eRelease;
      goto Answered;
    }
  }
  state Answered { ignore eCharged, eNoAnswer; }
  state Dead { ignore eCharged, eNoAnswer; }
}

spec PaidOnce observes eMoneyTaken {
  var paid: bool;
  start state Watching {
    on eMoneyTaken do {
      assert !paid, "the customer paid twice";
      paid = true;
    }
  }
}

param requests: int;

machine Client {
  start state Start {
    entry {
      var at: (store: Store, provider: Provider);
      var i: int;
      at = (store = new Store(), provider = new Provider());
      while (i < requests) { new Request(at); i = i + 1; }
    }
  }
}

test param (requests in [2, 3]) retries [main=Client]: assert PaidOnce in { Client, Store, Provider, Request };
