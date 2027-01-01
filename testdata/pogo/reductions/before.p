// What a machine took, and all that was sent before that, was sent before what it sends next. Where rules use `before`, a proof keeps
// this, and takes it that no message to a machine that came before the one it takes, or before the null event, still waits to be taken.
// That leaves out no run of P: at each time one machine sends, takes what its inbox has first, or takes the null event.

pure who(t: int): int;             // the machine that does something at time t
pure posts(t: int): bool;          // it sends a message, named by that time
pure target(w: int): int;          // to this machine
pure some(t: int): int;            // or it takes this one, if P gives it that
pure idle(t: int): bool;           // or the null event
pure passes(t: int, w: int): bool; // whether it leaves w in its inbox then for one behind it

event eNext;

machine Times {
  var t: int;
  var inbox: set[int]; // of all machines: what was sent and not taken
  var taken: set[int];
  var past: map[int, set[int]];  // for each message, those that the proof has sent before it
  var knows: map[int, set[int]]; // and for each machine, before all that it sends from now on

  start state S {
    entry { send this, eNext; }
    on eNext do {
      var all: set[int];
      var w: int;
      if (who(t) in knows) {
        all = knows[who(t)];
      }
      if (posts(t)) {
        past[t] = all;
        all += (t);
        inbox += (t);
      } else if (idle(t)) {
        if (nothing(inbox, t)) {
          assert allTaken(all, taken, t);
        }
      } else if (first(inbox, t, some(t))) {
        assert allTaken(past[some(t)], taken, t);
        inbox -= (some(t));
        taken += (some(t));
        foreach (w in past[some(t)])
          invariant forall (x: int) :: (x in all) == (x in old(all) || x in visited);
        {
          all += (w);
        }
        all += (some(t));
      }
      knows[who(t)] = all;
      t = t + 1;
      send this, eNext;
    }
  }
}

// What P does: m is the first to the machine that it doesn't pass over, and the null event comes if there is none
pure first(inbox: set[int], t: int, m: int): bool = m in inbox && target(m) == who(t) && !passes(t, m) &&
  (forall (w: int) :: w in inbox && target(w) == who(t) && !passes(t, w) ==> m <= w);
pure nothing(inbox: set[int], t: int): bool = forall (w: int) :: w in inbox && target(w) == who(t) ==> passes(t, w);

// What a proof assumes of a step, where prior has what it takes to have been sent before
pure allTaken(prior: set[int], taken: set[int], t: int): bool =
  forall (w: int) :: w in prior && target(w) == who(t) && !passes(t, w) ==> w in taken;

init-condition forall (r: Times) :: r.inbox == default(set[int]) && r.taken == default(set[int]) && r.knows == default(map[int, set[int]]);

// Why: what came before a message has an earlier time, and is in an inbox or taken
invariant known: forall (r: Times, m: int, w: int) :: m in r.knows && w in r.knows[m] ==> w < r.t && (w in r.inbox || w in r.taken);
invariant earlier: forall (r: Times, l: int, w: int) :: l in r.inbox ==>
  l in r.past && l < r.t && (w in r.past[l] ==> w < l && (w in r.inbox || w in r.taken));

Proof {
  prove known, earlier;
  prove default using known, earlier;
}
