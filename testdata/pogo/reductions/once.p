// A failure that one proof command shows impossible needs no check in the others, which take it that it doesn't happen
// (docs/internals/verify.md, "Failures ruled out once"): together they still show that no run fails or breaks a rule.
type tState;
type tChoice;

// Any program: a step goes through places in the code, each of which may fail
pure begins(): tState;
pure step(s: tState, c: tChoice): tState;
pure places(): int;
pure fails(s: tState, c: tChoice, place: int): bool;

// Any commands: what the rules of each say of a state, and which one checks the failure at a place
type tCommand;
pure holds(k: tCommand, s: tState): bool;
pure checks(place: int): tCommand;
pure uses(k: tCommand, other: tCommand): bool; // the rules it assumes, beside its own: never in a circle (resolve.go refuses that)
pure rank(k: tCommand): int;
pure ranks(): int;
axiom forall (k: tCommand) :: 0 <= rank(k) && rank(k) < ranks();
axiom forall (k: tCommand, o: tCommand) :: uses(k, o) ==> rank(o) < rank(k);
axiom forall (k: tCommand) :: holds(k, begins());

// What the solver has shown for each: from the rules that it uses, and with no failure before,
pure assumed(k: tCommand, s: tState): bool;
axiom forall (k: tCommand, s: tState) :: holds(k, s) && (forall (o: tCommand) :: uses(k, o) ==> holds(o, s)) ==> assumed(k, s);
// there is none in the places it checks,
axiom forall (s: tState, c: tChoice, i: int) :: 0 <= i && i < places() && assumed(checks(i), s) &&
  (forall (j: int) :: 0 <= j && j < i ==> !fails(s, c, j)) ==> !fails(s, c, i);
// and its rules hold after the step if nothing in it failed and those that it uses hold there
axiom forall (k: tCommand, s: tState, c: tChoice) :: assumed(k, s) && (forall (j: int) :: 0 <= j && j < places() ==> !fails(s, c, j)) &&
  (forall (o: tCommand) :: uses(k, o) ==> holds(o, step(s, c))) ==> holds(k, step(s, c));

pure pick(t: int): tChoice;

event eNext;

// Any run
machine Run {
  var t: int;
  var s: tState;
  var place: int;
  var known: int; // the rules of the commands of a lower rank hold after the step

  start state Begin {
    entry {
      s = begins();
      place = 0;
      known = 0;
      send this, eNext;
      goto Running;
    }
  }
  state Running {
    on eNext do {
      if (place < places()) {
        assert !fails(s, pick(t), place);
        place = place + 1;
      } else if (known < ranks()) {
        known = known + 1;
      } else {
        known = 0;
        s = step(s, pick(t));
        t = t + 1;
        place = 0;
      }
      send this, eNext;
    }
  }
}

// The rule: every command's rules hold in every state
invariant all: forall (r: Run, k: tCommand) :: r is Running ==> holds(k, r.s);

invariant none: forall (r: Run, j: int) :: r is Running && 0 <= j && j < r.place ==> !fails(r.s, pick(r.t), j);
invariant after: forall (r: Run, k: tCommand) :: r is Running && rank(k) < r.known ==> holds(k, step(r.s, pick(r.t)));
invariant full: forall (r: Run) :: r is Running ==> r.known >= 0 && (r.known > 0 ==> r.place >= places());
invariant within: forall (r: Run) :: r is Running ==> 0 <= r.place;
invariant begun: forall (r: Run, e: eNext) :: inflight e && e targets r ==> !(r is Begin);

Proof {
  prove all, none, after, full, within, begun;
  prove default using all, none, after, full, within, begun;
}
