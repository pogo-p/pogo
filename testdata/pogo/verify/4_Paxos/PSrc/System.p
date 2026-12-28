// PVerifier Paxos Consensus Protocol Implementation
// ============================================================================
// TYPE DEFINITIONS
// ============================================================================

type tProposal = (id: int, value: int);
type tPrepareReq = (proposalId: int, proposer: Proposer);
type tPromiseResp = (proposalId: int, acceptedId: int, acceptedValue: int, acceptor: Acceptor);
type tAcceptReq = (proposalId: int, value: int, proposer: Proposer);
type tAcceptedResp = (proposalId: int, value: int, acceptor: Acceptor);

// ============================================================================
// EVENT DEFINITIONS
// ============================================================================

// Phase 1: Prepare/Promise
event ePrepare: tPrepareReq;
event ePromise: tPromiseResp;
event eReject: (proposalId: int, acceptor: Acceptor);

// Phase 2: Accept/Accepted
event eAccept: tAcceptReq;
event eAccepted: tAcceptedResp;

// Learning and coordination
event eChosen: (value: int, proposalId: int, proposer: Proposer);
event ePropose: (value: int);

// ============================================================================
// PURE FUNCTIONS (System Configuration)
// ============================================================================

pure proposers(): set[machine];
pure acceptors(): set[machine];
pure learners(): set[machine];
pure isQuorum(s: set[machine]): bool;
pure proposalId(p: machine): int;
init-condition forall (m1: Proposer, m2: Proposer) :: (m1 == m2) == (proposalId(m1) == proposalId(m2));

// ============================================================================
// PROPOSER MACHINE
// ============================================================================

machine Proposer {
    var currentProposalId: int;
    var proposedValue: int;
    var promiseSet: set[machine];
    var acceptSet: set[machine];
    var highestAcceptedId: int;
    var highestAcceptedValue: int;
    
    start state Idle {
        // pogo: nothing sent ePropose, so no proposal ever started; each proposer now proposes its initial value
        entry {
            send this, ePropose, (value = proposedValue,);
        }

        on ePropose do (payload: (value: int)) {
            var a: machine;
            proposedValue = payload.value;
            promiseSet = default(set[machine]);
            acceptSet = default(set[machine]);
            highestAcceptedId = -1;
            highestAcceptedValue = -1;
            assume currentProposalId == proposalId(this);
            assume forall (m: Proposer) :: m != this ==> m.currentProposalId != currentProposalId;
            
            // Phase 1: Send prepare to all acceptors
            foreach (a in acceptors())
                invariant forall new (e: event) :: e is ePrepare;
                invariant currentProposalId == proposalId(this);
                invariant forall (m: Proposer) :: m != this ==> m.currentProposalId != currentProposalId;
                invariant forall new (e: ePrepare) :: e.proposalId == currentProposalId && e.proposer == this;
                invariant forall new (e: event) :: forall (m: machine) :: e targets m ==> m in acceptors();
            {
                send a, ePrepare, (proposalId = currentProposalId, proposer = this);
            }
            goto Preparing;
        }
        ignore ePromise, eReject, eAccepted, eChosen;
    }
    
    state Preparing {
        on ePromise do (resp: tPromiseResp) {
            var a: machine;
            var valueToPropose: int;
            assume currentProposalId == proposalId(this);
            assume forall (m: Proposer) :: m != this ==> m.currentProposalId != currentProposalId;
            if (resp.proposalId == currentProposalId) {
                promiseSet += (resp.acceptor);
                
                // Track highest accepted proposal
                if (resp.acceptedId > highestAcceptedId) {
                    highestAcceptedId = resp.acceptedId;
                    highestAcceptedValue = resp.acceptedValue;
                }
                
                // If we have quorum promises, move to Phase 2
                if (isQuorum(promiseSet)) {
                    if (highestAcceptedId >= 0) {
                        valueToPropose = highestAcceptedValue;
                    } else {
                        valueToPropose = proposedValue;
                    }

                    proposedValue = valueToPropose;
                    
                    // Phase 2: Send accept to all acceptors
                    foreach (a in acceptors())
                        invariant forall new (e: event) :: e is eAccept;
                        invariant isQuorum(promiseSet);
                        invariant forall (m: Proposer) :: m != this ==> m.currentProposalId != currentProposalId;
                        invariant forall new (e1: eAccept) :: forall new (e2: eAccept) :: e1.proposalId == e2.proposalId && e1.value == e2.value && e1.proposer == e2.proposer;
                        invariant forall new (e: eAccept) :: e.proposalId == currentProposalId && e.value == valueToPropose && e.proposer == this;
                        invariant forall new (e: event) :: forall (m: machine) :: e targets m ==> m in acceptors();
                    {
                        send a, eAccept, (proposalId = currentProposalId, value = valueToPropose, proposer = this);
                    }
                    goto Proposing;
                }
            }
        }
        
        on eReject do (resp: (proposalId: int, acceptor: machine)) {
            goto Done;
        }
        
        ignore eAccepted, eChosen, ePropose;
    }
    
    state Proposing {
        on eAccepted do (resp: tAcceptedResp) {
            var l: machine;
            if (resp.proposalId == currentProposalId) {
                acceptSet += (resp.acceptor);
                
                // If quorum accepted, notify learners
                if (isQuorum(acceptSet)) {
                    foreach (l in learners())
                        invariant isQuorum(acceptSet);
                        invariant forall new (e: event) :: e is eChosen;
                        invariant forall new (e: eChosen) :: e.value == resp.value && e.proposalId == resp.proposalId && e.proposer == this;
                        invariant forall new (e: eChosen) :: exists (a: eAccepted) :: sent a && e.value == a.value && e.proposalId == a.proposalId;
                        invariant forall new (e: event) :: forall (m: machine) :: e targets m ==> m in learners();
                    {
                        send l, eChosen, (value=resp.value, proposalId=resp.proposalId, proposer=this);
                    }
                    goto Chosen;
                }
            }
        }
        
        ignore ePromise, eReject, ePropose;
    }
    
    state Chosen {
        ignore ePromise, eReject, eAccepted, eChosen, ePropose;
    }

    state Done {
        ignore ePromise, eReject, eAccepted, eChosen, ePropose;
    }
}

// ============================================================================
// ACCEPTOR MACHINE
// ============================================================================

machine Acceptor {
    var highestPrepare: int;
    var acceptedProposal: tProposal;
    
    start state Waiting {
        entry {
            highestPrepare = -1;
            acceptedProposal = (id = -1, value = -1);
        }

        on ePrepare do (req: tPrepareReq) {
            if (req.proposalId > highestPrepare) {
                highestPrepare = req.proposalId;
                send req.proposer, ePromise, (
                    proposalId = req.proposalId,
                    acceptedId = acceptedProposal.id,
                    acceptedValue = acceptedProposal.value,
                    acceptor = this
                );
            } else {
                send req.proposer, eReject, (proposalId = req.proposalId, acceptor = this);
            }
        }
        
        on eAccept do (req: tAcceptReq) {
            if (req.proposalId >= highestPrepare) {
                // pogo: without this, accepting a lower ballot after a higher one overwrote it, and a later prepare
                // learned the lower value: two values could be chosen (TLA+ Paxos's Phase2b sets maxBal too)
                highestPrepare = req.proposalId;
                acceptedProposal = (id = req.proposalId, value = req.value);
                send req.proposer, eAccepted, (
                    proposalId = req.proposalId,
                    value = req.value,
                    acceptor = this
                );
            }
        }
        
        ignore eChosen, ePropose;
    }
}

// ============================================================================
// LEARNER MACHINE
// ============================================================================

machine Learner {
    var chosenValue: int;
    
    start state Learning {
        entry {
            chosenValue = -1;
        }
        
        on eChosen do (payload: (value: int, proposalId: int, proposer: Proposer)) {
            if (chosenValue == -1) {
                chosenValue = payload.value;
                goto Learned;
            }
        }
        
        ignore ePrepare, ePromise, eReject, eAccept, eAccepted;
    }
    
    state Learned {
        ignore ePrepare, ePromise, eReject, eAccept, eAccepted, eChosen;
    }
}

// ============================================================================
// INITIALIZATION CONDITIONS
// ============================================================================

init-condition forall (m: machine) :: m in proposers() == m is Proposer;
init-condition forall (m: machine) :: m in acceptors() == m is Acceptor;
init-condition forall (m: machine) :: m in learners() == m is Learner;

// Quorum axioms - any two quorums must intersect
init-condition forall (q1: set[machine], q2: set[machine]) :: 
    isQuorum(q1) && isQuorum(q2) ==> exists (a: machine) :: a in q1 && a in q2;

// Quorum must be subset of acceptors
init-condition forall (q: set[machine]) :: 
    isQuorum(q) ==> forall (a: machine) :: a in q ==> a in acceptors();

// Non-empty acceptor set has at least one quorum
init-condition acceptors() != default(set[machine]) ==> 
    exists (q: set[machine]) :: isQuorum(q);

// Initialize acceptor state
init-condition forall (a: Acceptor) :: a.highestPrepare == -1;
init-condition forall (a: Acceptor) :: a.acceptedProposal.id == -1;

// Initialize proposer state
init-condition forall (p: Proposer) :: p.currentProposalId == proposalId(p);
// pogo: acceptors start promised to -1, so a ballot below 0 could never be promised
init-condition forall (p: Proposer) :: proposalId(p) >= 0;
invariant id_unchange: forall (p: Proposer) :: p.currentProposalId == proposalId(p);
init-condition forall (p: Proposer) :: p.promiseSet == default(set[machine]);
init-condition forall (p: Proposer) :: p.acceptSet == default(set[machine]);

// non-empty acceptor and proposer sets
init-condition exists (p: Proposer) :: p in proposers();
init-condition exists (a: Acceptor) :: a in acceptors();
// non-empty learner set
init-condition exists (l: Learner) :: l in learners();

// Initialize learner state
init-condition forall (l: Learner) :: l.chosenValue == -1;

// ============================================================================
// PROOF
// ============================================================================
// pogo: the upstream proof's routing invariants ranged over unsent labels and contradicted each other, and
// quorum_promise_implies_same_value is false for Paxos. This proof follows Paxos's: a value proposed at ballot b is
// the only one that can still be chosen at a ballot below b.

// Each proposer has its own ballot.
Lemma ballots {
    invariant proposedIdUnique:
        forall (m1: Proposer, m2: Proposer) :: (m1 == m2) == (proposalId(m1) == proposalId(m2));
    invariant id_unchange: forall (p: Proposer) :: p.currentProposalId == proposalId(p);
}

Lemma config {
    invariant proposer_set: forall (m: machine) :: m in proposers() == m is Proposer;
    invariant acceptor_set: forall (m: machine) :: m in acceptors() == m is Acceptor;
    invariant learner_set: forall (m: machine) :: m in learners() == m is Learner;
    invariant quorum_intersection: forall (q1: set[machine], q2: set[machine]) ::
        isQuorum(q1) && isQuorum(q2) ==> exists (a: machine) :: a in q1 && a in q2;
    invariant quorum_subset: forall (q: set[machine]) ::
        isQuorum(q) ==> forall (a: machine) :: a in q ==> a in acceptors();
    invariant ids_natural: forall (p: Proposer) :: proposalId(p) >= 0;
    invariant prepare_from_proposer: forall (e: ePrepare) :: sent e ==> e.proposer is Proposer;
    invariant accept_from_proposer: forall (e: eAccept) :: sent e ==> e.proposer is Proposer;
    invariant promise_from_acceptor: forall (e: ePromise) :: sent e ==> e.acceptor is Acceptor;
    invariant accepted_from_acceptor: forall (e: eAccepted) :: sent e ==> e.acceptor is Acceptor;
    invariant chosen_from_proposer: forall (e: eChosen) :: sent e ==> e.proposer is Proposer;

    invariant propose_to_proposers: forall (e: ePropose, m: machine) :: sent e && e targets m ==> m is Proposer;
    invariant prepare_to_acceptors: forall (e: ePrepare, m: machine) :: sent e && e targets m ==> m is Acceptor;
    invariant promise_to_proposers: forall (e: ePromise, m: machine) :: sent e && e targets m ==> m is Proposer;
    invariant reject_to_proposers: forall (e: eReject, m: machine) :: sent e && e targets m ==> m is Proposer;
    invariant accept_to_acceptors: forall (e: eAccept, m: machine) :: sent e && e targets m ==> m is Acceptor;
    invariant accepted_to_proposers: forall (e: eAccepted, m: machine) :: sent e && e targets m ==> m is Proposer;
    invariant chosen_to_learners: forall (e: eChosen, m: machine) :: sent e && e targets m ==> m is Learner;
}

// An acceptor sends only after its start entry, so one whose entry is pending has promised and accepted nothing: the
// entry's reset to -1 breaks no invariant below.
Lemma started {
    invariant promise_started: forall (e: ePromise) :: sent e ==> started e.acceptor;
    invariant accepted_started: forall (x: eAccepted) :: sent x ==> started x.acceptor;
    invariant promised_started: forall (p: Proposer, a: Acceptor) :: a in p.promiseSet ==> started a;
}

// An acceptor's accepted proposal is the highest it accepted, below what it promised; a promise reports it.
Lemma acceptors {
    invariant accepted_below_promised: forall (a: Acceptor) :: a.acceptedProposal.id <= a.highestPrepare;
    invariant accepted_is_highest:
        forall (x: eAccepted) :: sent x ==> x.proposalId <= x.acceptor.acceptedProposal.id;
    invariant accepted_was_proposed:
        forall (a: Acceptor) :: a.acceptedProposal.id >= 0 ==>
            exists (e: eAccept) :: sent e && e.proposalId == a.acceptedProposal.id && e.value == a.acceptedProposal.value;
    invariant accepted_msg_was_proposed:
        forall (x: eAccepted) :: sent x ==> exists (e: eAccept) :: sent e && e.proposalId == x.proposalId && e.value == x.value;
    invariant promised: forall (e: ePromise) :: sent e ==> e.acceptor.highestPrepare >= e.proposalId;
    invariant promise_reports_below: forall (e: ePromise) :: sent e ==> e.acceptedId < e.proposalId;
    invariant promise_reports_proposed:
        forall (e: ePromise) :: sent e && e.acceptedId >= 0 ==>
            exists (x: eAccept) :: sent x && x.proposalId == e.acceptedId && x.value == e.acceptedValue;
    invariant promise_reports_highest:
        forall (e: ePromise, x: eAccepted) :: sent e && sent x && x.acceptor == e.acceptor && x.proposalId < e.proposalId ==>
            x.proposalId <= e.acceptedId;
}

// A proposer proposes once: its ballot, and the value of the highest proposal its promise quorum reported.
Lemma proposals {
    invariant proposal_from_proposer:
        forall (e: eAccept) :: sent e ==> e.proposalId == proposalId(e.proposer) && e.value == e.proposer.proposedValue
            && (e.proposer is Proposing || e.proposer is Chosen);
    invariant unique_proposal:
        forall (e1: eAccept, e2: eAccept) :: sent e1 && sent e2 && e1.proposalId == e2.proposalId ==> e1.value == e2.value;
    invariant promises_received:
        forall (p: Proposer, a: Acceptor) :: a in p.promiseSet ==> a.highestPrepare >= proposalId(p) &&
            forall (x: eAccepted) :: sent x && x.acceptor == a && x.proposalId < proposalId(p) ==> x.proposalId <= p.highestAcceptedId;
    invariant highest_proposed:
        forall (p: Proposer) :: !(p is Idle) && p.highestAcceptedId >= 0 ==>
            exists (e: eAccept) :: sent e && e.proposalId == p.highestAcceptedId && e.value == p.highestAcceptedValue;
}

// The highest accepted ballot a proposer heard of is below its own, and some proposer in phase 2 proposed it.
Lemma highest {
    invariant highest_below:
        forall (p: Proposer) :: !(p is Idle) ==> p.highestAcceptedId < proposalId(p);
    invariant highest_proposer:
        forall (p: Proposer) :: !(p is Idle) && p.highestAcceptedId >= 0 ==>
            exists (r: Proposer) :: (r is Proposing || r is Chosen) && proposalId(r) == p.highestAcceptedId
                && r.proposedValue == p.highestAcceptedValue;
}

// Every ballot below a proposal's lies between the highest accepted ballot some proposer of the same value heard of
// and that proposer's own: its promise quorum voted nothing in between, so no other value can be chosen there.
Lemma choosable {
    invariant safe_at:
        forall (p: Proposer, p1: Proposer) :: (p is Proposing || p is Chosen) && proposalId(p1) < proposalId(p) ==>
            exists (r: Proposer) :: (r is Proposing || r is Chosen) && r.proposedValue == p.proposedValue
                && r.highestAcceptedId <= proposalId(p1) && proposalId(p1) < proposalId(r);
}

// What a proposer in phase 2 knows of its promise quorum.
Lemma quorums {
    invariant proposing_quorum: forall (p: Proposer) :: p is Proposing || p is Chosen ==> isQuorum(p.promiseSet);
    invariant proposing_highest:
        forall (p: Proposer) :: (p is Proposing || p is Chosen) && p.highestAcceptedId >= 0 ==> p.proposedValue == p.highestAcceptedValue;
}

Lemma chosen {
    invariant chosen_by_quorum:
        forall (e: eChosen) :: sent e ==> e.proposalId == proposalId(e.proposer) && e.value == e.proposer.proposedValue
            && e.proposer is Chosen && isQuorum(e.proposer.acceptSet);
    invariant accepts_received:
        forall (p: Proposer, a: machine) :: a in p.acceptSet ==>
            exists (x: eAccepted) :: sent x && x.acceptor == a && x.proposalId == proposalId(p) && x.value == p.proposedValue;
}

// A proposer in phase 2 heard of every ballot below its own that a quorum accepted: its promise quorum meets the
// accepting one.
Lemma seen {
    invariant votes_seen:
        forall (r: Proposer, p1: Proposer) :: (r is Proposing || r is Chosen) && isQuorum(p1.acceptSet)
            && proposalId(p1) < proposalId(r) ==> proposalId(p1) <= r.highestAcceptedId;
    invariant highest_value:
        forall (r: Proposer, p1: Proposer) :: (r is Proposing || r is Chosen) && r.highestAcceptedId == proposalId(p1) ==>
            r.proposedValue == p1.proposedValue;
}

// Once a quorum accepted a proposal, every proposal at a higher ballot has its value: the higher one is safe at the
// lower ballot, through a proposer whose promise quorum meets the accepting quorum.
Lemma agreement {
    invariant chosen_then_same:
        forall (p1: Proposer, p: Proposer) :: isQuorum(p1.acceptSet) && (p is Proposing || p is Chosen)
            && proposalId(p1) < proposalId(p) ==> p.proposedValue == p1.proposedValue;
}

Theorem unique_chosen_value {
    invariant unique_learned_value:
        forall (e1: eChosen, e2: eChosen) :: sent e1 && sent e2 ==> e1.value == e2.value;
}

Proof Config {
    prove ballots;
    prove config;
    prove default using config;
}
Proof Acceptors {
    prove started using config;
    prove acceptors using ballots, config, started;
}
Proof Proposals {
    prove proposals using ballots, config, acceptors, started;
}
Proof Safe {
    prove highest using ballots, config, acceptors, proposals;
    prove choosable using ballots, config_ids_natural, highest;
    prove quorums using ballots, config;
}
Proof Chosen {
    prove chosen using ballots, config, acceptors, proposals;
}
Proof Agreement {
    prove seen using config_quorum_intersection, config_quorum_subset, config_acceptor_set, config_ids_natural,
        ballots_proposedIdUnique, proposals_promises_received, highest_highest_proposer, quorums, chosen_accepts_received;
    prove agreement using config_ids_natural, choosable, seen;
}
Proof PaxosSafety {
    prove unique_chosen_value using ballots, config, chosen, agreement;
}
