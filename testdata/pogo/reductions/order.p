// A trace of whole handlers is one of P's, where another machine may go on at each send, if its steps and messages have times that the
// constraints in internal/p/arrivals.go allow: each step takes what P's inbox has first then, and every run of P has such times.

// Any steps, 0 to last(), in the order in which they begin
pure last(): int;
pure began(i: int): int;
axiom last() >= 0 && began(0) >= 0;
axiom forall (i: int, j: int) :: 0 <= i && i < j && j <= last() ==> began(i) < began(j);

// The messages to one machine, each named by the time at which it is sent: by a step that has begun
pure posts(): set[int];
pure by(w: int): int;
axiom forall (w: int) :: w in posts() ==> 0 <= by(w) && by(w) <= last() && began(by(w)) < w;
axiom forall (w: int, i: int) :: w in posts() && 0 <= i && i <= last() ==> w != began(i); // one thing at a time

// Whether step i is the machine's, whether it leaves w in its inbox then for one behind it, and a message to take
pure its(i: int): bool;
pure passes(i: int, w: int): bool;
pure some(i: int): int;

event eNext;

machine Times {
  var t: int;
  var step: int;       // how many have begun
  var inbox: set[int]; // P's: what was sent until now and not taken
  var taken: set[int];

  start state S {
    entry { send this, eNext; }
    on eNext do {
      if (t in posts()) {
        inbox += (t);
      }
      if (step <= last() && t == began(step)) {
        if (its(step)) {
          assert firstInbox(inbox, step, some(step)) == firstFlying(taken, step, some(step));
          if (firstInbox(inbox, step, some(step))) {
            inbox -= (some(step));
            taken += (some(step));
          }
        }
        step = step + 1;
      }
      t = t + 1;
      send this, eNext;
    }
  }
}

// What P does: m is the first in the inbox that the machine doesn't pass over
pure firstInbox(inbox: set[int], i: int, m: int): bool = m in inbox && !passes(i, m) &&
  (forall (w: int) :: w in inbox && !passes(i, w) ==> m <= w);

// What the searches ask of step i: a message in flight is one that a step before sent and none took
pure flying(taken: set[int], i: int, w: int): bool = w in posts() && by(w) < i && !(w in taken);
pure firstFlying(taken: set[int], i: int, m: int): bool = flying(taken, i, m) && !passes(i, m) && m < began(i) &&
  (forall (w: int) :: flying(taken, i, w) && !passes(i, w) ==> m <= w);

init-condition forall (r: Times) :: r.t == 0 && r.step == 0 && r.inbox == default(set[int]) && r.taken == default(set[int]);

// Why: the inbox has what was sent until now and not taken, and the steps before have begun
invariant inboxes: forall (r: Times, w: int) :: (w in r.inbox) == (w in posts() && w < r.t && !(w in r.taken));
invariant past: forall (r: Times, w: int) :: w in r.taken ==> w < r.t;
invariant begun: forall (r: Times) :: 0 <= r.step && r.step <= last() + 1 && (r.step <= last() ==> r.t <= began(r.step)) &&
  (r.step > 0 ==> began(r.step - 1) < r.t);

Proof {
  prove inboxes, past, begun;
  prove default using inboxes, past, begun;
}
