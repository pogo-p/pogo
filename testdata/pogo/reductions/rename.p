// States that are each other with machines renamed may share a key (internal/p/symmetry.go): two runs of any program that begin as
// each other's renaming stay so, step by step, and break the same rules.
type tMachine;
type tValue; // of a variable, a message or a choice: it may hold machines
type tFlying = (dest: tMachine, msg: tValue);

// A renaming of machines, and what it makes of a value: each machine in it renamed. No two get the same name
pure ren(m: tMachine): tMachine;
pure renBack(m: tMachine): tMachine;
pure renamed(v: tValue): tValue;
pure renamedBack(v: tValue): tValue;
axiom forall (m: tMachine) :: renBack(ren(m)) == m;
axiom forall (v: tValue) :: renamedBack(renamed(v)) == v;

// Any program: machine m, with its variables in one value, takes a message and makes a choice
pure sets(m: tMachine, vars: tValue, msg: tValue, c: tValue): tValue;      // its variables after
pure sendsTo(m: tMachine, vars: tValue, msg: tValue, c: tValue): tMachine; // whom it sends a message,
pure says(m: tMachine, vars: tValue, msg: tValue, c: tValue): tValue;      // and which
// and whether a state breaks a rule: its machines, how many there are of each message on its way, and what was ever sent
pure breaks(vars: map[tMachine, tValue], flying: map[tFlying, int], posted: set[tFlying]): bool;

// Nothing in it tells machines apart but whether they are the same: what verifier.asymmetric looks for
axiom forall (m: tMachine, vars: tValue, msg: tValue, c: tValue) ::
  sets(ren(m), renamed(vars), renamed(msg), renamed(c)) == renamed(sets(m, vars, msg, c)) &&
  sendsTo(ren(m), renamed(vars), renamed(msg), renamed(c)) == ren(sendsTo(m, vars, msg, c)) &&
  says(ren(m), renamed(vars), renamed(msg), renamed(c)) == renamed(says(m, vars, msg, c));
axiom forall (v: map[tMachine, tValue], w: map[tMachine, tValue], f: map[tFlying, int], g: map[tFlying, int], s: set[tFlying],
    z: set[tFlying]) :: sameVars(v, w) && sameFlying(f, g) && sameSent(s, z) ==> breaks(v, f, s) == breaks(w, g, z);

// The second is the first renamed
pure sameVars(v: map[tMachine, tValue], w: map[tMachine, tValue]): bool = forall (m: tMachine) ::
  (ren(m) in w) == (m in v) && (m in v ==> w[ren(m)] == renamed(v[m]));
pure sameFlying(f: map[tFlying, int], g: map[tFlying, int]): bool = forall (d: tMachine, v: tValue) ::
  ((dest = ren(d), msg = renamed(v)) in g) == ((dest = d, msg = v) in f) &&
  ((dest = d, msg = v) in f ==> g[(dest = ren(d), msg = renamed(v))] == f[(dest = d, msg = v)]);
pure sameSent(s: set[tFlying], z: set[tFlying]): bool = forall (d: tMachine, v: tValue) ::
  ((dest = ren(d), msg = renamed(v)) in z) == ((dest = d, msg = v) in s);

// Any run: who takes a step at time t, which message and with which choice
pure who(t: int): tMachine;
pure takes(t: int): tValue;
pure pick(t: int): tValue;

event eNext;

// A run, and the renamed one
machine Runs {
  var t: int;
  var vars: map[tMachine, tValue];
  var flying: map[tFlying, int];
  var posted: set[tFlying];
  var varsToo: map[tMachine, tValue];
  var flyingToo: map[tFlying, int];
  var postedToo: set[tFlying];

  start state S {
    entry { send this, eNext; }
    on eNext do {
      var m: tMachine;
      var msg: tValue;
      var was: tValue;
      var f: tFlying;
      m = who(t);
      msg = takes(t);
      f = (dest = m, msg = msg);
      if (m in vars && f in flying && flying[f] > 0) {
        was = vars[m];
        flying[f] = flying[f] - 1;
        vars[m] = sets(m, was, msg, pick(t));
        f = (dest = sendsTo(m, was, msg, pick(t)), msg = says(m, was, msg, pick(t)));
        flying[f] = count(flying, f) + 1;
        posted += (f);

        m = ren(m);
        msg = renamed(msg);
        f = (dest = m, msg = msg);
        assert m in varsToo && f in flyingToo && flyingToo[f] > 0; // it can take the step too
        was = varsToo[m];
        flyingToo[f] = flyingToo[f] - 1;
        varsToo[m] = sets(m, was, msg, renamed(pick(t)));
        f = (dest = sendsTo(m, was, msg, renamed(pick(t))), msg = says(m, was, msg, renamed(pick(t))));
        flyingToo[f] = count(flyingToo, f) + 1;
        postedToo += (f);
      }
      t = t + 1;
      send this, eNext;
    }
  }

  fun count(of: map[tFlying, int], f: tFlying): int {
    if (f in of) {
      return of[f];
    }
    return 0;
  }
}

init-condition forall (r: Runs) :: sameVars(r.vars, r.varsToo) && sameFlying(r.flying, r.flyingToo) && sameSent(r.posted, r.postedToo);

// The rule: one is a bug where the other is
invariant sameBugs: forall (r: Runs) :: breaks(r.vars, r.flying, r.posted) == breaks(r.varsToo, r.flyingToo, r.postedToo);

// Why: each is the other's renaming
invariant renamings: forall (r: Runs) ::
  sameVars(r.vars, r.varsToo) && sameFlying(r.flying, r.flyingToo) && sameSent(r.posted, r.postedToo);

Proof {
  prove sameBugs, renamings;
  prove default using sameBugs, renamings;
}
