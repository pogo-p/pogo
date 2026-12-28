type tNominate = (voteFor: machine);

event eNominate : tNominate;

// pogo: the ring's order and links range over the servers, not every machine: P's machine includes null, which
// these conditions would put in the ring, and a ring holding null yet no one's right is infinite, so the proof
// would cover no finite ring. P's original quantifies over machine.
pure le(x: machine, y: machine): bool;
init-condition forall (x: Server) :: le(x, x);
init-condition forall (x: Server, y: Server) :: le(x, y) || le(y, x);
init-condition forall (x: Server, y: Server, z: Server) :: (le(x, y) && le(y, z)) ==> le(x, z);
init-condition forall (x: Server, y: Server) :: (le(x, y) && le(y, x)) ==> (x == y);

Lemma less_than {
  invariant le_refl: forall (x: Server) :: le(x, x);
  invariant le_symm: forall (x: Server, y: Server) :: le(x, y) || le(y, x);
  invariant le_trans: forall (x: Server, y: Server, z: Server) :: (le(x, y) && le(y, z)) ==> le(x, z);
  invariant le_antisymm: forall (x: Server, y: Server) :: (le(x, y) && le(y, x)) ==> (x == y);
}
Proof {
  prove less_than;
}

pure btw(x: machine, y: machine, z: machine): bool;
init-condition forall (w: Server, x: Server, y: Server, z: Server) :: (btw(w, x, y) && btw(w, y, z)) ==> btw(w, x, z);
init-condition forall (x: Server, y: Server, z: Server) :: btw(x, y, z) ==> !btw(x, z, y);
init-condition forall (x: Server, y: Server, z: Server) :: btw(x, y, z) || btw(x, z, y) || (x == y) || (x == z) || (y == z);
init-condition forall (x: Server, y: Server, z: Server) :: btw(x, y, z) ==> btw(y, z, x);

Lemma between_rel {
  invariant btw_1: forall (w: Server, x: Server, y: Server, z: Server) :: (btw(w, x, y) && btw(w, y, z)) ==> btw(w, x, z);
  invariant btw_2: forall (x: Server, y: Server, z: Server) :: btw(x, y, z) ==> !btw(x, z, y);
  invariant btw_3: forall (x: Server, y: Server, z: Server) :: btw(x, y, z) || btw(x, z, y) || (x == y) || (x == z) || (y == z);
  invariant btw_4: forall (x: Server, y: Server, z: Server) :: btw(x, y, z) ==> btw(y, z, x);
}
Proof {
  prove between_rel;
}

pure right(x: machine): machine;
init-condition forall (x: Server) :: x != right(x);
init-condition forall (x: Server, y: Server) :: (x != y && y != right(x)) ==> btw(x, right(x), y);
init-condition forall (x: Server, y: Server) :: !btw(x, y, right(x));
init-condition forall (x: Server, n: Server, m: Server) :: m == right(n) ==> (btw(n, m, x) || x == m || x == n);
// pogo: P stops a run on a send to null, which P's verifier doesn't check (its null is an unconstrained machine), so
// pogo needs every right neighbour to be a server; P's original has no such condition.
init-condition forall (x: Server) :: right(x) != null;

Lemma right_rel {
  invariant right_neq_self: forall (x: Server) :: x != right(x);
  invariant btw_right: forall (x: Server, y: Server) :: (x != y && y != right(x)) ==> btw(x, right(x), y);
  invariant Aux1: forall (x: Server, y: Server) :: !btw(x, y, right(x));
  invariant right_btw: forall (x: Server, n: Server, m: Server) :: m == right(n) ==> (btw(n, m, x) || x == m || x == n);
  invariant right_not_null: forall (x: Server) :: right(x) != null; // pogo: see above
}
Proof {
  prove right_rel;
}

machine Server {
  start state Proposing {
    entry {
      send right(this), eNominate, (voteFor=this,);
    }
    on eNominate do (n: tNominate) {
      if (n.voteFor == this) {
        goto Won;
      } else if (le(this, n.voteFor)) {
        send right(this), eNominate, (voteFor=n.voteFor,);
      } else {
        send right(this), eNominate, (voteFor=this,);
      }
    }
  }
  state Won {
    ignore eNominate;
  }
}



// voteFor is the running max
Lemma lemmas {
  invariant LeaderMax: forall (x: Server, y: Server) :: x is Won ==> le(y, x);
  invariant Aux: forall (x: Server, y: Server) :: (le(x, y) && le(y, x)) ==> x == y;
  invariant NoBypass: forall (n: Server, m: Server, e: eNominate) :: (inflight e && e targets m && btw(e.voteFor, n, m)) ==> le(n, e.voteFor);
  invariant SelfPendingMax: forall (n: Server, m: Server, e: eNominate) :: (inflight e && e targets m && e.voteFor == m) ==> le(n, m);
  invariant VoteIsServer: forall (e: eNominate) :: inflight e ==> e.voteFor is Server; // pogo: the ring is the servers
}
Proof {
  prove lemmas using less_than, between_rel, right_rel;
}

// Main theorems
Theorem Safety {
  invariant UniqueLeader: forall (x: Server, y: Server) :: (x is Won && y is Won) ==> x == y;
}
Proof {
  prove Safety using lemmas_LeaderMax, lemmas_Aux;
  prove default;
}