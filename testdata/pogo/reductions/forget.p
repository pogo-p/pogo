// A state may forget the locals that no code reads before writing them again (internal/p/dead.go, explorer.waits): two runs of any
// program that differ only there take the same steps, and others see the same of both.

// Any program: the instruction at place p reads the slots a(p) and b(p), makes a choice c, writes slot puts(p) and goes on
pure a(p: int): int;
pure b(p: int): int;
pure puts(p: int): int;
pure gives(p: int, c: int, x: int, y: int): int; // what it writes
pure next(p: int, c: int, x: int, y: int): int;  // where it goes on
pure shows(p: int, c: int, x: int, y: int): int; // what others see of it: what it sends, or that it fails
// it only gives a value: where it goes on and what others see don't depend on what it reads
pure plain(p: int): bool;
axiom forall (p: int, c: int, x: int, y: int) :: plain(p) ==>
  next(p, c, x, y) == next(p, c, 0, 0) && shows(p, c, x, y) == shows(p, c, 0, 0);

// What is read from p on: any answer that agrees with what the instruction there does. dead.go finds the smallest
pure read(p: int, slot: int): bool;
axiom forall (p: int) :: !plain(p) ==> read(p, a(p)) && read(p, b(p));
axiom forall (p: int, c: int, x: int, y: int) :: read(next(p, c, x, y), puts(p)) ==> read(p, a(p)) && read(p, b(p));
axiom forall (p: int, c: int, x: int, y: int, slot: int) :: read(next(p, c, x, y), slot) && slot != puts(p) ==> read(p, slot);

// Any run: what it does at time t, forget a slot or take a step, and which slot or choice
pure forgets(t: int): bool;
pure pick(t: int): int;

event eNext;

// A run, and the same one forgetting
machine Runs {
  var t: int;
  var at: int;
  var all: map[int, int];
  var some: map[int, int];

  start state S {
    entry { send this, eNext; }
    on eNext do {
      var x: int;
      var y: int;
      var x2: int;
      var y2: int;
      if (forgets(t)) {
        if (!read(at, pick(t))) {
          some -= (pick(t));
        }
      } else {
        x = get(all, a(at));
        y = get(all, b(at));
        x2 = get(some, a(at));
        y2 = get(some, b(at));
        assert shows(at, pick(t), x, y) == shows(at, pick(t), x2, y2) && next(at, pick(t), x, y) == next(at, pick(t), x2, y2);
        all[puts(at)] = gives(at, pick(t), x, y);
        some[puts(at)] = gives(at, pick(t), x2, y2);
        at = next(at, pick(t), x, y);
      }
      t = t + 1;
      send this, eNext;
    }
  }

  // a slot without a value reads as 0
  fun get(m: map[int, int], slot: int): int {
    if (slot in m) {
      return m[slot];
    }
    return 0;
  }
}

init-condition forall (r: Runs) :: r.all == r.some;

invariant alike: forall (r: Runs, slot: int) :: read(r.at, slot) ==>
  (slot in r.all) == (slot in r.some) && (slot in r.all ==> r.all[slot] == r.some[slot]);

Proof {
  prove alike;
  prove default using alike;
}
