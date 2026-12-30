// A search that in some states tries only one machine's steps misses no bug, whatever the program is, if the axioms hold: any path to
// a bug can be turned into one that the search takes. apart.p shows the axioms about two steps.
type tState;
type tMachine;
type tChoice;

pure can(s: tState, m: tMachine, c: tChoice): bool;    // in s, m can take a step with choice c,
pure does(s: tState, m: tMachine, c: tChoice): tState; // which leads here
pure bad(s: tState): bool;                             // a rule was broken on the way
axiom forall (s: tState, m: tMachine, c: tChoice) :: bad(s) && can(s, m, c) ==> bad(does(s, m, c));

// m's steps in s don't touch the others', nor in what those lead to
pure apart(s: tState, m: tMachine): bool;
axiom forall (s: tState, m: tMachine, w: tMachine, d: tChoice) :: apart(s, m) && w != m && can(s, w, d) ==> apart(does(s, w, d), m);
axiom forall (s: tState, m: tMachine, c: tChoice, w: tMachine, d: tChoice) :: apart(s, m) && w != m && can(s, w, d) ==>
  can(does(s, w, d), m, c) == can(s, m, c);
axiom forall (s: tState, m: tMachine, c: tChoice, w: tMachine, d: tChoice) ::
  apart(s, m) && w != m && can(s, w, d) && can(s, m, c) ==>
  can(does(s, m, c), w, d) && does(does(s, m, c), w, d) == does(does(s, w, d), m, c);

// Where the search tries one machine alone, and its choice that doesn't go round: it uses up an event or a pause (a local step), or it
// leads to a state that is new or that the search is done with (a step apart)
pure alone(s: tState): bool;
pure one(s: tState): tMachine;
pure ahead(s: tState): tChoice;
pure sooner(s: tState, t: tState): bool; // s has fewer of those left than t, or the search is done with it first: no row is endless
axiom forall (s: tState) :: alone(s) ==> apart(s, one(s)) && can(s, one(s), ahead(s)) && sooner(does(s, one(s), ahead(s)), s);

// Any path to a bug: its states, and who takes each step with which choice
pure length(): int;
pure states(): map[int, tState];
pure machines(): map[int, tMachine];
pure choices(): map[int, tChoice];
axiom length() >= 0 && bad(states()[length()]);
axiom forall (i: int) :: 0 <= i && i <= length() ==> i in states();
axiom forall (i: int) :: 0 <= i && i < length() ==> i in machines() && i in choices() &&
  can(states()[i], machines()[i], choices()[i]) && states()[i + 1] == does(states()[i], machines()[i], choices()[i]);

event eNext;

// The search has come to at[t], and the steps from there to at[end] are a path to a bug
machine Search {
  var t: int;
  var end: int;
  var at: map[int, tState];
  var who: map[int, tMachine];
  var pick: map[int, tChoice];
  var k: int;      // where it looks for a step of the machine tried alone
  var added: bool; // there was none

  start state Begin {
    entry {
      end = length();
      at = states();
      who = machines();
      pick = choices();
      t = 0;
      k = 0;
      added = false;
      send this, eNext;
      goto Walking;
    }
  }
  state Walking {
    on eNext do {
      var m: tMachine;
      var c: tChoice;
      if (t == end) {
        goto Found;
      }
      m = one(at[t]);
      if (!alone(at[t])) {
        t = t + 1; // every step is tried
        k = t;
      } else if (k == end) { // m takes none: it can take one after the bug
        c = ahead(at[t]);
        who[k] = m;
        pick[k] = c;
        at[k + 1] = does(at[k], m, c);
        end = k + 1;
        added = true;
      } else if (who[k] != m) {
        k = k + 1;
      } else if (k > t) { // m's step comes before the one that it follows
        c = pick[k];
        who[k] = who[k - 1];
        pick[k] = pick[k - 1];
        who[k - 1] = m;
        pick[k - 1] = c;
        at[k] = does(at[k - 1], m, c);
        k = k - 1;
      } else {
        // so it ends: each step leaves fewer to the bug, or as many from a state that the search is done with sooner
        assert !added || sooner(at[t + 1], at[t]);
        t = t + 1;
        k = t;
        added = false;
      }
      send this, eNext;
    }
  }
  state Found { ignore eNext; }
}

// The rule: the search comes to a bug
invariant found: forall (s: Search) :: s is Found ==> bad(s.at[s.t]);

// Why: what is left is always a path to a bug,
invariant ends: forall (s: Search) :: s is Walking ==> 0 <= s.t && s.t <= s.k && s.k <= s.end && bad(s.at[s.end]);
invariant present: forall (s: Search, i: int) :: s is Walking && s.t <= i && i <= s.end ==> i in s.at;
invariant steps: forall (s: Search, i: int) :: s is Walking && s.t <= i && i < s.end ==> i in s.who && i in s.pick &&
  can(s.at[i], s.who[i], s.pick[i]) && s.at[i + 1] == does(s.at[i], s.who[i], s.pick[i]);
// and up to k only others take steps
invariant others: forall (s: Search, i: int) :: s is Walking && s.t <= i && i < s.k ==> alone(s.at[s.t]) && s.who[i] != one(s.at[s.t]);
invariant stays: forall (s: Search, i: int) :: s is Walking && s.t <= i && i <= s.k && alone(s.at[s.t]) ==>
  apart(s.at[i], one(s.at[s.t]));
invariant enabled: forall (s: Search, i: int, c: tChoice) :: s is Walking && s.t <= i && i <= s.k && alone(s.at[s.t]) ==>
  can(s.at[i], one(s.at[s.t]), c) == can(s.at[s.t], one(s.at[s.t]), c);
invariant way: forall (s: Search) :: s is Walking && s.added ==> s.k < s.end && alone(s.at[s.t]) &&
  s.who[s.k] == one(s.at[s.t]) && s.pick[s.k] == ahead(s.at[s.t]);
invariant begun: forall (s: Search, e: eNext) :: inflight e && e targets s ==> !(s is Begin);

Proof {
  prove found, ends, present, steps, others, stays, enabled, way, begun;
  prove default using found, ends, present, steps, others, stays, enabled, way, begun;
}
