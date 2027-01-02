// A shop fills two orders, and for each asks a bank for the money in a function that receives. One spec waits for the money, one for the orders.
event eOrder; event ePay: (shop: Shop); event ePaid; event eShip; event eOwed; event eMoney; event eBegin; event eEnd;

machine Shop {
  var left: int; var bank: Bank;
  start state Open {
    entry {
      left = 2;
      bank = new Bank();
      announce eBegin;
      send this, eOrder;
    }
    on eOrder do {
      collect();
      send this, eShip;
    }
    on eShip do {
      left = left - 1;
      if (left == 0) {
        announce eEnd;
      } else {
        send this, eOrder;
      }
    }
  }
  fun collect() {
    announce eOwed;
    send bank, ePay, (shop = this,);
    receive {
      case ePaid: { announce eMoney; }
    }
  }
}

machine Bank {
  var paid: int;
  start state Banking {
    on ePay do (p: (shop: Shop)) {
      paid = paid + 1;
      send p.shop, ePaid;
    }
  }
}

spec Money observes eOwed, eMoney {
  start cold state Even {
    on eOwed do { goto Owing; }
    on eMoney do { assert false; }
  }
  hot state Owing {
    on eMoney do { goto Even; }
    on eOwed do { assert false; }
  }
}

spec Orders observes eBegin, eMoney, eEnd {
  var paid: int;
  start cold state Idle {
    on eBegin do { goto Filling; }
    ignore eMoney, eEnd;
  }
  hot state Filling {
    on eMoney do { paid = paid + 1; }
    on eEnd do {
      assert paid == 2;
      goto Filled;
    }
    ignore eBegin;
  }
  cold state Filled {
    ignore eBegin, eMoney, eEnd;
  }
}

pure shop(): Shop;
axiom shop() != default(Shop) && forall (s: Shop) :: s == shop();
init-condition Orders.paid == 0 && shop().left == 0;
pure asks(e: event): bool = e is ePay || e is ePaid;
pure working(e: event): bool = e is eOrder || e is eShip || asks(e);
invariant told: forall (e: event) :: inflight e ==> !(e is eBegin) && !(e is eEnd) && !(e is eOwed) && !(e is eMoney);
invariant fresh: !started shop() ==> Orders is Idle && Orders.paid == 0 && Money is Even && forall (e: event) :: inflight e ==> !working(e);
invariant one: forall (e: event, f: event) :: inflight e && inflight f && working(e) && working(f) ==> e == f;
invariant mine: forall (e: event) :: inflight e && (e is eOrder || e is eShip || e is ePaid) ==> e targets shop();
invariant pays: forall (e: ePay) :: inflight e ==> e.shop == shop() && e targets shop().bank;
invariant asked: forall (e: event) :: inflight e && asks(e) ==> waiting shop() for ePaid;
invariant rests: forall (e: event) :: inflight e && (e is eOrder || e is eShip) ==> !waiting shop();
invariant waits: waiting shop() ==> Money is Owing && Orders is Filling;
invariant owing: Money is Owing ==> waiting shop() && exists (e: event) :: inflight e && asks(e);
invariant filling: Orders is Filling ==> started shop() && shop().left > 0 && exists (e: event) :: inflight e && working(e);
invariant busy: forall (e: event) :: inflight e && working(e) ==> Orders is Filling;
invariant ships: forall (e: eShip) :: inflight e ==> Orders.paid + shop().left == 3;
invariant orders: forall (e: event) :: inflight e && (e is eOrder || asks(e)) ==> Orders.paid + shop().left == 2;
invariant banks: started shop() ==> shop().bank != default(Bank);
measure money for Money: (exists (e: ePay) :: inflight e) by (e: event) :: asks(e);
measure filled for Orders: (shop().left, exists (e: eOrder) :: inflight e, exists (e: ePay) :: inflight e, exists (e: ePaid) :: inflight e) by (e: event) :: working(e);

test run [main=Shop]: assert Money, Orders in { Shop, Bank };
