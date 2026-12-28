event eCharge; // charge the customer's card

machine Bank {
  var charges: int; // times the customer was charged
  start state Open { // the bank's only state
    on eCharge do {
      charges = charges + 1;
      assert charges <= 1, "customer charged twice";
    }
  }
}

machine Shop {
  start state Paying {
    entry {
      var bank: Bank;
      bank = new Bank();
      send bank, eCharge;
      // once in 5,000 times the receipt gets lost, so the shop tries again
      if (choose(5000) == 0) { send bank, eCharge; }
    }
    ignore eCharge;
  }
}

// for pogo check: what to run
test oneOrder [main=Shop]: { Shop, Bank };

// for pogo verify: what must always be true
init-condition forall (b: Bank) :: b.charges == 0;
invariant chargedOnce: forall (b: Bank) :: b.charges <= 1;
