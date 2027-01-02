// A host calls the guests that it makes, takes each off its set as they come, and shuts the door behind the last.
event eCall: (host: Host); event eCome: (guest: Guest); event eShut;

machine Host {
  var guests: set[Guest]; var away: set[Guest];
  start state Calling {
    entry {
      var i: int; var g: Guest;
      while (i < 2) {
        guests += (new Guest());
        i = i + 1;
      }
      away = guests;
      foreach (g in guests)
        invariant away == guests && !(default(Guest) in guests);
        invariant forall (e: eShut) :: !(inflight e);
        invariant forall (e: eCome) :: !(inflight e);
        invariant forall (e: eCall) :: inflight e ==> e.host == this && exists (x: Guest) :: e targets x && x in visited;
        invariant forall (e: eCall, f: eCall, x: Guest) :: inflight e && inflight f && e targets x && f targets x ==> e == f;
      {
        send g, eCall, (host = this,);
      }
      goto Waiting;
    }
  }
  state Waiting {
    on eCome do (c: (guest: Guest)) {
      var g: Guest;
      assert c.guest in away;
      away -= (c.guest);
      if (away == default(set[Guest])) {
        foreach (g in guests)
          invariant started this;
          invariant forall (e: event) :: inflight e ==> !(e is eCall) && !(e is eCome);
          invariant forall (e: eShut) :: inflight e ==> exists (x: Guest) :: e targets x && x in visited;
          invariant forall (e: eShut, f: eShut, x: Guest) :: inflight e && inflight f && e targets x && f targets x ==> e == f;
        {
          send g, eShut;
        }
        goto Shut;
      }
    }
  }
  state Shut { }
}

machine Guest {
  var came: bool;
  start state Home {
    on eCall do (c: (host: Host)) {
      came = true;
      send c.host, eCome, (guest = this,);
      goto Out;
    }
  }
  state Out {
    on eShut do {
      assert came;
      goto In;
    }
  }
  state In { }
}

pure host(): Host;
axiom host() != default(Host) && forall (h: Host) :: h == host();
init-condition host().guests == default(set[Guest]) && host().away == default(set[Guest]) && forall (g: Guest) :: !g.came;
invariant fresh: !started host() ==> host() is Calling && host().guests == default(set[Guest]) && host().away == default(set[Guest]) && forall (g: Guest) :: g is Home;
invariant quiet: !started host() ==> forall (e: event) :: inflight e ==> !(e is eCall) && !(e is eCome) && !(e is eShut);
invariant calling: started host() == !(host() is Calling);
invariant calls: forall (e: eCall) :: inflight e ==> e.host == host() && exists (g: Guest) :: e targets g && g in host().away && g is Home;
invariant comes: forall (e: eCome) :: inflight e ==> e targets host() && e.guest in host().away && e.guest is Out;
invariant call_once: forall (e: eCall, f: eCall, g: Guest) :: inflight e && inflight f && e targets g && f targets g ==> e == f;
invariant come_once: forall (e: eCome, f: eCome) :: inflight e && inflight f && e.guest == f.guest ==> e == f;
invariant known: forall (g: Guest) :: g in host().away ==> g in host().guests;
invariant came: forall (g: Guest) :: g is Out ==> g.came;
invariant here: forall (g: Guest) :: started host() && g in host().guests && !(g in host().away) ==> !(g is Home);
invariant named: !(default(Guest) in host().guests);
invariant inside: forall (g: Guest) :: g is In ==> host() is Shut;
invariant last: host() is Shut ==> host().away == default(set[Guest]);
invariant shuts: forall (e: eShut) :: inflight e ==> host() is Shut && exists (g: Guest) :: e targets g && g in host().guests && g is Out;
invariant shut_once: forall (e: eShut, f: eShut, g: Guest) :: inflight e && inflight f && e targets g && f targets g ==> e == f;

test run [main=Host]: { Host, Guest };
