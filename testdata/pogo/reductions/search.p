// A search that goes on from only the first state it meets of each key, and tries only some choices there, misses no bug: whatever
// the program, the keys and the choices are, if the two axioms hold. They are what a reduction has to show, as the other files do.
type tState;
type tChoice;
type tKey;

// The program, and the rule that a bug breaks
pure begins(): tState;
pure step(s: tState, c: tChoice): tState;
pure choices(s: tState): set[tChoice];
pure bad(s: tState): bool;

// The search: a state's key, the choices tried in a state, and which of t's stands for s's choice c
pure key(s: tState): tKey;
pure tried(s: tState): set[tChoice];
pure standsFor(s: tState, c: tChoice, t: tState): tChoice;

axiom forall (s: tState, t: tState) :: key(s) == key(t) ==> bad(s) == bad(t);
axiom forall (s: tState, c: tChoice, t: tState) :: key(s) == key(t) && c in choices(s) ==>
  standsFor(s, c, t) in tried(t) && key(step(t, standsFor(s, c, t))) == key(step(s, c));

event eNext;

machine Search {
  var first: map[tKey, tState]; // the first state met of each key
  var todo: set[tState];
  var found: bool;
  var at: tState; // of the run

  start state Searching {
    entry {
      reach(begins());
      send this, eNext;
    }
    on eNext do {
      var s: tState;
      var c: tChoice;
      if (sizeof(todo) == 0) {
        at = begins();
        goto Running;
      }
      s = choose(todo);
      foreach (c in tried(s))
        invariant s in todo && key(begins()) in first;
        invariant forall (d: tChoice) :: d in visited ==> key(step(s, d)) in first;
        invariant forall (k: tKey) :: k in first ==> key(first[k]) == k && (bad(first[k]) ==> found);
        invariant forall (t: tState) :: t in todo ==> key(t) in first && first[key(t)] == t;
        invariant forall (k: tKey, d: tChoice) :: k in first && !(first[k] in todo) && d in tried(first[k]) ==>
          key(step(first[k], d)) in first;
      {
        reach(step(s, c));
      }
      todo -= (s);
      send this, eNext;
    }
  }

  // Once the search is over, any run of the program
  state Running {
    entry { send this, eNext; }
    on eNext do {
      var c: tChoice;
      if (sizeof(choices(at)) > 0) {
        c = choose(choices(at));
        assert standsFor(at, c, first[key(at)]) in tried(first[key(at)]); // the search took that step
        at = step(at, c);
        send this, eNext;
      }
    }
  }

  fun reach(s: tState) {
    if (!(key(s) in first)) {
      first[key(s)] = s;
      todo += (s);
      if (bad(s)) {
        found = true;
      }
    }
  }
}

init-condition forall (s: Search) :: s.first == default(map[tKey, tState]) && s.todo == default(set[tState]) && !s.found;

// The rule: a run that comes to a bug means that the search found one
invariant noneMissed: forall (s: Search) :: s is Running && bad(s.at) ==> s.found;

// Why: a state that the search is done with has the keys of all its steps in first, so a run never comes to another key
invariant covers: forall (s: Search) :: s is Running ==> key(s.at) in s.first && key(begins()) in s.first;
invariant over: forall (s: Search, t: tState) :: s is Running ==> !(t in s.todo);
invariant closed: forall (s: Search, k: tKey, c: tChoice) ::
  k in s.first && !(s.first[k] in s.todo) && c in tried(s.first[k]) ==> key(step(s.first[k], c)) in s.first;
invariant reported: forall (s: Search, k: tKey) :: k in s.first ==> key(s.first[k]) == k && (bad(s.first[k]) ==> s.found);
invariant pending: forall (s: Search, t: tState) :: t in s.todo ==> key(t) in s.first && s.first[key(t)] == t;
invariant begun: forall (e: eNext, s: Search) :: inflight e && e targets s ==> key(begins()) in s.first;

Proof {
  prove noneMissed, covers, over, closed, reported, pending, begun;
  prove default using noneMissed, covers, over, closed, reported, pending, begun;
}
