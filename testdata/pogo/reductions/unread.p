// The other values of a choice that a step put in a local and didn't read may go untried (compiler.lazily, replaying.settle,
// explorer.waits): any two of them leave a state the same, but for locals that no code reads again. Where the step ends in a
// receive, a choice still in a local that is read later counts as read.

// Any program, as in forget.p
pure a(p: int): int;
pure b(p: int): int;
pure puts(p: int): int;
pure gives(p: int, x: int, y: int): int;
pure next(p: int, x: int, y: int): int;

pure ends(p: int): bool;            // the step ends at p: in a receive, or with its handler
pure read(p: int, slot: int): bool; // from p on, as forget.p says: no local once the handler is over

// Where the choice was made: the place after it, the local it is put in, and two of its values
pure after(): int;
pure slot(): int;
pure value(): int;
pure other(): int;

event eNext;

// The rest of the step, with either value
machine Step {
  var at: int;
  var one: map[int, int];
  var two: map[int, int];
  var held: bool; // the choice is still in its slot
  var used: bool; // it counts as read: the search tries the others

  start state S {
    entry {
      at = after();
      one[slot()] = value();
      two[slot()] = other();
      held = true;
      send this, eNext;
    }
    on eNext do {
      var x: int;
      var y: int;
      if (held && (a(at) == slot() || b(at) == slot())) {
        used = true;
        return;
      }
      x = get(one, a(at));
      y = get(one, b(at));
      assert x == get(two, a(at)) && y == get(two, b(at)); // so the instruction does the same in both
      one[puts(at)] = gives(at, x, y);
      two[puts(at)] = gives(at, x, y);
      if (puts(at) == slot()) {
        held = false;
      }
      at = next(at, x, y);
      if (ends(at)) {
        if (held && read(at, slot())) {
          used = true;
        }
        goto Ended;
      }
      send this, eNext;
    }
  }
  state Ended { ignore eNext; }

  fun get(m: map[int, int], s: int): int {
    if (s in m) {
      return m[s];
    }
    return 0;
  }
}

init-condition forall (s: Step) :: s.one == s.two;

// The rule: where the step ends with the choice unread, both are the same state
invariant same: forall (s: Step, i: int) :: s is Ended && !s.used && read(s.at, i) ==>
  (i in s.one) == (i in s.two) && (i in s.one ==> s.one[i] == s.two[i]);

// Why: they differ in the choice's slot alone, while it is there
invariant apart: forall (s: Step, i: int) :: !(s.held && i == slot()) ==>
  (i in s.one) == (i in s.two) && (i in s.one ==> s.one[i] == s.two[i]);

Proof {
  prove same, apart;
  prove default using same, apart;
}
