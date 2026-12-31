// cvc5 1.5.0 crashes, with model-based instantiation, on the query whether these invariants contradict each other. verify asks again
// without it. The invariants don't hold: a pure function may give a message.
event eA;
event eB: int;
pure pick(m: machine): event;
pure one(): event;
machine M {
  var all: seq[event];
  start state S {
    entry {
      send this, eA;
    }
    ignore eA, eB;
  }
}
invariant known: forall (m: M) :: pick(m) == eA || pick(m) == eB || pick(m) == halt || pick(m) == null;
invariant last: one() == eA || one() == eB || one() == halt || one() == null;
Proof { prove known, last; }
