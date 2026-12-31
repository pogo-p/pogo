package p

import (
	"fmt"
	"slices"
)

// The init conditions say what holds before anything runs. P then runs each spec's start entry, before any machine: the
// proof's base case and the searches' first state are the ones after it.

// starting are the specs whose start state has an entry.
func (v *verifier) starting() []*MachineDecl {
	return slices.DeleteFunc(v.s.specs(), func(sp *MachineDecl) bool { return sp.Start.Entry == nil })
}

// startSpecs is the state after the specs' start entries, run from g, where they fail, and query.ended's.
func (v *verifier) startSpecs(q *query, g *globals) (after *globals, fails []target, ends term) {
	st, in := &sstate{g: g.clone(), pc: smtTrue}, newInlining()
	for _, sp := range v.starting() {
		in.recursed = 0 // each spec has its own
		x := &exec{v: v, q: q, self: sp, state: sp.Start, in: in}
		var arg term // P passes null
		if a := v.s.entryArg(sp.Start); a != nil && nullable(a) {
			arg = v.s.zero(a, sp.Start.Pos)
		} else if a != nil {
			arg = q.fresh(v.s.of(a, sp.Start.Pos), "startArg")
			q.assume(v.typed(a, arg, true, sp.Start.Pos))
		}
		on := len(q.obs)
		st = x.specEnter(st, sp.Start, arg, sp.Start.Pos)
		for _, ob := range q.obs[on:] {
			if ob.program {
				fails = append(fails, target{what: ob.what, at: ob.at, viol: not(ob.term), spec: sp})
			}
		}
		if st == nil {
			break
		}
	}
	v.runDeeper(q) // before the assumption that they end
	ends = q.ended(st, in)
	if st == nil { // one never does: nothing follows
		return g, fails, ends
	}
	return st.g, fails, ends
}

// startSpecs runs the specs' start entries from the state loaded: the last one run, and how it fails or why it can't be run.
func (r *run) startSpecs() (mon *machine, bug *bugError, why string) {
	defer func() {
		if bug, why = thrown(recover()); why != "" {
			why = mon.decl.Name + "'s start entry: " + why
		}
	}()
	for _, mon = range r.monitors {
		mon.state = nil // entered, not left for itself: its exit doesn't run
		mon.enterStart()
	}
	return mon, nil, ""
}

// thrown is how the program fails, or why the interpreter can't run it, from what its run panics with.
func thrown(rec any) (bug *bugError, why string) {
	switch rec := rec.(type) {
	case nil:
		return nil, ""
	case replayStop, proofOnly:
		return nil, fmt.Sprint(rec)
	case *bugError:
		return rec, ""
	default:
		panic(rec)
	}
}

// startsBy is the step of a trace where spec sp enters its start state.
func startsBy(sp *MachineDecl) Step { return Step{Action: sp.Name + " enters " + sp.Start.Name} }
