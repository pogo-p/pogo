// A loop may be followed for some iterations, and what comes after a longer one taken to start in any state that its invariants allow
// (`verify.unroll`): what holds after the loop in all of those runs holds however long it goes on.
type tState;

// Any loop, whose body may make choices, and what the solver has shown of its invariants
pure enters(): tState;
pure goes(s: tState): bool;               // its condition
pure body(s: tState, next: tState): bool; // an iteration may lead from s to next
pure keeps(s: tState): bool;              // its invariants, and that what no iteration changes is as it was (vexec.go, framed)
axiom forall (s: tState, next: tState) :: keeps(s) && goes(s) && body(s, next) ==> keeps(next);

// The states that following n iterations comes to, and whether a run goes on after the last one followed
pure unroll(): int;
pure exact(n: int, s: tState): bool;
pure longer(): bool;
axiom unroll() >= 0 && exact(0, enters());
axiom forall (n: int, s: tState, next: tState) :: exact(n, s) && n < unroll() && goes(s) && body(s, next) ==> exact(n + 1, next);
axiom forall (s: tState) :: exact(unroll(), s) ==> keeps(s);
axiom forall (s: tState) :: exact(unroll(), s) && goes(s) ==> longer();

// What the solver has shown to hold after the loop
pure after(s: tState): bool;
axiom forall (n: int, s: tState) :: n <= unroll() && exact(n, s) && !goes(s) ==> after(s);
axiom forall (s: tState) :: longer() && keeps(s) && !goes(s) ==> after(s);

// Any run: where its iterations lead
pure leads(n: int): tState;

event eNext;

machine Loop {
  var n: int;
  var s: tState;

  start state Begin {
    entry {
      s = enters();
      n = 0;
      send this, eNext;
      goto Running;
    }
  }
  state Running {
    on eNext do {
      if (!goes(s)) {
        assert after(s);
      } else if (body(s, leads(n))) {
        s = leads(n);
        n = n + 1;
        send this, eNext;
      }
    }
  }
}

invariant kept: forall (l: Loop) :: l is Running ==> l.n >= 0 && (l.n >= unroll() ==> keeps(l.s));
invariant followed: forall (l: Loop) :: l is Running ==> l.n <= unroll() && exact(l.n, l.s) || l.n > unroll() && longer();
invariant begun: forall (l: Loop, e: eNext) :: inflight e && e targets l ==> !(l is Begin);

Proof {
  prove kept, followed, begun;
  prove default using kept, followed, begun;
}
