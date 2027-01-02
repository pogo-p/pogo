// A clock counts its cogs, raises its own start, says at each tick that it is on, and says that it is off as it leaves.
event eStart; event eTick; event eOn; event eOff;

machine Clock {
  var left: int; var cogs: set[int];
  start state Off {
    entry {
      var c: int;
      cogs += (1);
      cogs += (2);
      foreach (c in cogs)
        invariant left == sizeof(visited);
      {
        left = left + 1;
      }
      assert left == 2;
      raise eStart;
    }
    on eStart do {
      announce eOn;
      send this, eTick;
      goto Run;
    }
  }
  state Run {
    on eTick do {
      left = left - 1;
      announce eOn;
      if (left == 0) {
        stop();
      }
      send this, eTick;
    }
    exit { announce eOff; }
  }
  state Done {
    ignore eTick;
  }
  fun stop() {
    goto Done;
  }
}

spec Light observes eOn, eOff {
  var ons: int;
  start cold state Dark {
    on eOn do {
      ons = ons + 1;
      goto Lit;
    }
  }
  hot state Lit {
    on eOff do {
      assert ons == 1;
      goto Out;
    }
    ignore eOn;
  }
  cold state Out { }
}

pure clock(): Clock;
axiom clock() != default(Clock) && forall (c: Clock) :: c == clock();
init-condition Light.ons == 0 && clock().left == 0 && clock().cogs == default(set[int]);
invariant told: forall (e: event) :: inflight e ==> !(e is eOn) && !(e is eOff) && !(e is eStart);
invariant fresh: !started clock() ==> Light is Dark && Light.ons == 0 && clock().left == 0 && clock().cogs == default(set[int]) && clock() is Off;
invariant off: clock() is Off ==> forall (e: eTick) :: inflight e ==> false;
invariant started_on: started clock() ==> !(clock() is Off);
invariant runs: clock() is Run ==> clock().left > 0 && Light is Lit && started clock();
invariant lit: Light is Lit ==> Light.ons == 1 && clock() is Run && exists (e: eTick) :: inflight e && e targets clock();
invariant done: clock() is Done ==> forall (e: eTick) :: inflight e ==> false;
invariant one: forall (e: eTick, f: eTick) :: inflight e && inflight f ==> e == f;
measure dark for Light: (clock().left) by (e: event) :: e is eTick;

test run [main=Clock]: assert Light in { Clock };
