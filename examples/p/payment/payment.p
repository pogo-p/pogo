// A shop charges a card over a network that loses and repeats messages, at a bank that may crash.
event eCharge: (shop: Shop, order: int); // please charge this order
event eReceipt: int;                     // this order is paid
event eTimeout;                          // the shop has waited long enough
event eCrash;
event eMoneyTaken: int;                  // for the rules only: the bank took the money for this order

machine Shop {
  var bank: Bank;
  var tries: int;
  start state Paying {
    entry (b: Bank) {
      bank = b;
      Try();
    }
    on eTimeout do {
      if (tries == 3) { goto GaveUp; }
      Try();
    }
    on eReceipt goto Paid;
  }
  state Paid { ignore eTimeout, eReceipt; }
  state GaveUp { ignore eReceipt; }

  fun Try() {
    tries = tries + 1;
    SendOverNetwork(bank, eCharge, (shop = this, order = 1));
    send this, eTimeout; // it may arrive before the receipt or after it: both can happen
  }
}

machine Bank {
  var paid: set[int]; // on disk: survives a crash
  start state Open {
    on eCharge do (charge: (shop: Shop, order: int)) {
      if (!(charge.order in paid)) {
        paid += (charge.order);
        announce eMoneyTaken, charge.order;
      }
      SendOverNetwork(charge.shop, eReceipt, charge.order);
    }
    on eCrash do {
      // what was only in memory is gone; `paid` is still there
    }
  }
}

// Each message is lost, delivered, or delivered twice
fun SendOverNetwork(dest: machine, message: event, payload: any) {
  var copies: int;
  copies = choose(3);
  while (copies > 0) {
    send dest, message, payload;
    copies = copies - 1;
  }
}

spec ChargedOnce observes eMoneyTaken {
  var orders: set[int];
  start state Watching {
    on eMoneyTaken do (order: int) {
      assert !(order in orders), "customer charged twice";
      orders += (order);
    }
  }
}

machine OneOrder {
  start state Init {
    entry {
      var bank: Bank;
      bank = new Bank();
      new Shop(bank);
      send bank, eCrash; // at any moment, as the others act in between
    }
  }
}

test oneOrder [main=OneOrder]: assert ChargedOnce in { OneOrder, Shop, Bank };
