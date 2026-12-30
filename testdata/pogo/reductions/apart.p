// A step that sends to a machine no other can send to first is apart from all others (internal/p/apart.go), whatever the program is:
// the two orders lead to the same state, and that stays so after any steps of the others. This is what first.p asks.
// A step that takes no message, such as a start or what follows a pause, is one where waits is true and rest leaves the inbox as it is.
type tMachine;
type tVars; // of a machine, with its state
type tMsg;
type tInbox;
type tChoice;
type tSpec; // what one spec, any of them, is told so far
type tState = (vars: map[tMachine, tVars], inbox: map[tMachine, tInbox], told: tSpec);

// Any program: machine w takes a message, or null, and makes a choice
pure sets(w: tMachine, v: tVars, g: tMsg, c: tChoice): tVars;    // its variables after,
pure posts(w: tMachine, v: tVars, g: tMsg, c: tChoice): bool;    // whether it sends one,
pure dest(w: tMachine, v: tVars, g: tMsg, c: tChoice): tMachine; // to whom
pure says(w: tMachine, v: tVars, g: tMsg, c: tChoice): tMsg;     // and which,
pure tells(w: tMachine, v: tVars, g: tMsg, c: tChoice): bool;    // whether it tells the spec that
pure takesNull(v: tVars): bool;

// What the spec, when it is told a message, or isn't, knows then
pure hears(was: tSpec, yes: bool, g: tMsg): tSpec;
axiom forall (was: tSpec, g: tMsg) :: hears(was, false, g) == was;

// An inbox: whether a message in it isn't deferred, the first such if there is one, the inbox without that, and with one more or not
pure waits(v: tVars, q: tInbox): bool;
pure next(v: tVars, q: tInbox): tMsg;
pure rest(v: tVars, q: tInbox): tInbox;
pure put(q: tInbox, yes: bool, g: tMsg): tInbox;
axiom forall (q: tInbox, g: tMsg) :: put(q, false, g) == q;
// inbox.p shows this one
axiom forall (v: tVars, q: tInbox, yes: bool, g: tMsg) :: waits(v, q) ==>
  waits(v, put(q, yes, g)) && next(v, put(q, yes, g)) == next(v, q) && rest(v, put(q, yes, g)) == put(rest(v, q), yes, g);

// Who has machine n's name, in its variables or in a message: a step makes up none, but for its own
pure names(v: tVars, n: tMachine): bool;
pure namesIn(g: tMsg, n: tMachine): bool;
pure namesAny(q: tInbox, n: tMachine): bool;
axiom forall (w: tMachine, v: tVars, g: tMsg, c: tChoice, n: tMachine) :: w != n && !names(v, n) && !namesIn(g, n) ==>
  !names(sets(w, v, g, c), n) && (posts(w, v, g, c) ==> dest(w, v, g, c) != n && !namesIn(says(w, v, g, c), n));
axiom forall (q: tInbox, g: tMsg, n: tMachine) :: namesAny(put(q, true, g), n) == (namesAny(q, n) || namesIn(g, n));
axiom forall (v: tVars, q: tInbox, n: tMachine) :: !namesAny(q, n) ==> !namesIn(next(v, q), n) && !namesAny(rest(v, q), n);

// What the code can still do from the state that a machine is in, and from all that it can go to from there
pure silent(w: tMachine, v: tVars): bool; // sends nothing, but to itself
axiom forall (w: tMachine, v: tVars, g: tMsg, c: tChoice) :: silent(w, v) ==> silent(w, sets(w, v, g, c)) &&
  (posts(w, v, g, c) ==> dest(w, v, g, c) == w);
pure untold(v: tVars): bool; // tells the spec nothing
axiom forall (w: tMachine, v: tVars, g: tMsg, c: tChoice) :: untold(v) ==> !tells(w, v, g, c) && untold(sets(w, v, g, c));
pure discreet(w: tMachine, v: tVars): bool; // takes no null, and sends nothing to itself nor its name to others
axiom forall (w: tMachine, v: tVars, g: tMsg, c: tChoice) :: discreet(w, v) ==> !takesNull(v) && discreet(w, sets(w, v, g, c)) &&
  (posts(w, v, g, c) ==> dest(w, v, g, c) != w && !namesIn(says(w, v, g, c), w));

// Machine m's step, with any choice: its variables, the message it takes, whether it sends one, to whom, and whether it tells the spec
pure m(): tMachine;
pure c(): tChoice;
pure v(): tVars;
pure g(): tMsg;
pure posting(): bool = posts(m(), v(), g(), c());
pure n(): tMachine = dest(m(), v(), g(), c());
pure telling(): bool = tells(m(), v(), g(), c());

// It is apart in a state: it is m's next one, n (if another) takes only messages, and each other machine w can't send to n
pure ready(vars: tVars, inbox: tInbox): bool = vars == v() && waits(v(), inbox) && next(v(), inbox) == g();
pure cannot(w: tMachine, vars: tVars, inbox: tInbox): bool = silent(w, vars) ||!names(vars, n()) && !namesAny(inbox, n());

// Any run of the others: who takes a step at time t, and with which choice
pure who(t: int): tMachine;
pure pick(t: int): tChoice;
pure whose(): tMachine;

pure begin(): tState;
axiom ready(begin().vars[m()], begin().inbox[m()]) && (posting() && n() != m() ==> discreet(n(), begin().vars[n()]));
axiom forall (w: tMachine) :: w in begin().vars && w in begin().inbox && (telling() && w != m() ==> untold(begin().vars[w])) &&
  (posting() && w != m() && w != n() ==> cannot(w, begin().vars[w], begin().inbox[w]));

event eNext;

machine Others {
  var t: int;
  var s: tState;

  start state S {
    entry {
      s = begin();
      send this, eNext;
      goto Going;
    }
  }
  state Going {
    on eNext do {
      var w: tMachine;
      var one: tState;
      var two: tState;
      w = who(t);
      if (w != m() && can(s, w)) {
        one = does(s, m(), c());
        assert can(one, w);
        one = does(one, w, pick(t));
        s = does(s, w, pick(t));
        two = does(s, m(), c());
        assert one.vars[whose()] == two.vars[whose()];
        assert one.inbox[whose()] == two.inbox[whose()];
        assert one.told == two.told;
      }
      t = t + 1;
      send this, eNext;
    }
  }

  fun can(of: tState, w: tMachine): bool {
    return waits(of.vars[w], of.inbox[w]) || takesNull(of.vars[w]);
  }

  fun does(of: tState, w: tMachine, d: tChoice): tState {
    var was: tVars;
    var msg: tMsg;
    var x: tMachine;
    was = of.vars[w];
    msg = next(was, of.inbox[w]);
    x = dest(w, was, msg, d);
    of.vars[w] = sets(w, was, msg, d);
    of.inbox[w] = rest(was, of.inbox[w]);
    of.inbox[x] = put(of.inbox[x], posts(w, was, msg, d), says(w, was, msg, d));
    of.told = hears(of.told, tells(w, was, msg, d), says(w, was, msg, d));
    return of;
  }
}

invariant all: forall (o: Others, w: tMachine) :: o is Going ==> w in o.s.vars && w in o.s.inbox;
invariant begun: forall (o: Others, e: eNext) :: inflight e && e targets o ==> !(o is S);

// It stays apart
invariant still: forall (o: Others) :: o is Going ==> ready(o.s.vars[m()], o.s.inbox[m()]);
invariant receiver: forall (o: Others) :: o is Going && posting() && n() != m() ==> discreet(n(), o.s.vars[n()]);
invariant senders: forall (o: Others, w: tMachine) :: o is Going && posting() && w != m() && w != n() ==>
  cannot(w, o.s.vars[w], o.s.inbox[w]);
invariant tellers: forall (o: Others, w: tMachine) :: o is Going && telling() && w != m() ==> untold(o.s.vars[w]);

Proof {
  prove all, begun, still, receiver, senders, tellers;
  prove default using all, begun, still, receiver, senders, tellers;
}
