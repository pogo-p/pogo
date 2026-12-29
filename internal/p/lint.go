package p

import (
	"fmt"
	"maps"
	"slices"
)

// lint warns of what is plainly wrong in a program P still compiles: a send no state of its target's machine can take,
// a state that is never entered, a handler for an event nothing names.
func (prog *Program) lint() {
	var funs []*FunDecl
	add := func(f *FunDecl) {
		if f != nil && f.Body != nil && !slices.Contains(funs, f) {
			funs = append(funs, f)
		}
	}
	for _, f := range byName(prog.Funs) {
		add(f)
	}
	for _, m := range prog.Machines {
		for _, f := range byName(m.Funs) {
			add(f)
		}
		for _, s := range m.States {
			add(s.Entry)
			add(s.Exit)
			for _, t := range s.transitions() {
				add(t.Fun)
			}
		}
	}
	funs = withReceives(funs)
	recv := map[string]bool{} // events a receive case takes
	var sends []*SendStmt
	for _, f := range funs {
		eachStmt(f.Body, func(s Stmt) {
			switch s := s.(type) {
			case *SendStmt:
				sends = append(sends, s)
			case *ReceiveStmt:
				for _, c := range s.Cases {
					for _, e := range c.Events {
						recv[e] = true
					}
				}
			}
		})
	}
	named := map[string]bool{haltEvent: true} // events code or a proof names: perhaps sent, through a variable too
	for e := range prog.tys {
		if id, ok := e.(*IdentExpr); ok && id.Kind == Constant {
			if ev, ok := id.Const.(EventV); ok {
				named[string(ev)] = true
			}
		}
	}
	warn := func(at Pos, hint, msg string, args ...any) {
		prog.Warnings = append(prog.Warnings, Warning{Pos: at, Msg: fmt.Sprintf(msg, args...), Hint: hint})
	}

	for _, s := range sends {
		id, ok := s.Event.(*IdentExpr)
		ev, isEv := EventV(""), false
		if ok && id.Kind == Constant {
			ev, isEv = id.Const.(EventV)
		}
		t := prog.tys[s.Target]
		m := (*MachineDecl)(nil)
		if t != nil && t.kind == kPerm {
			m = prog.MachineByID[t.name]
		}
		if !isEv || ev == haltEvent || m == nil || m.Spec || recv[string(ev)] ||
			slices.ContainsFunc(m.States, func(st *StateDecl) bool { return st.On[string(ev)] != nil }) {
			continue
		}
		warn(s.Pos, fmt.Sprintf("add `on %s do ...` (or `ignore %s;`) to the states of %s it may reach", ev, ev, m.Name),
			"no state of %s handles, defers or ignores %s: P fails the run when it arrives", m.Name, ev)
	}
	for _, m := range prog.Machines {
		entered := m.entered()
		for _, s := range m.States {
			if !entered[s] {
				warn(s.Pos, "go to it from a state that is entered, or remove it", "state %s.%s is never entered: no goto to it runs", m.Name, s.Name)
			}
			if m.Spec {
				continue
			}
			for _, e := range slices.Sorted(maps.Keys(s.On)) {
				if tr := s.On[e]; (tr.Kind == Do || tr.Kind == Goto) && !named[e] {
					warn(tr.Pos, "send or raise "+e+" where it should happen, or remove the handler",
						"%s.%s on %s: nothing sends or raises %s, so this handler never runs", m.Name, s.Name, e, e)
				}
			}
		}
	}
}

// entered is the states that d may enter: its start, and what the code that runs in an entered state may go to.
func (d *MachineDecl) entered() map[*StateDecl]bool {
	in, seen := map[*StateDecl]bool{}, map[*FunDecl]bool{}
	var enter func(*StateDecl)
	var run func(*FunDecl)
	run = func(f *FunDecl) {
		if f == nil || f.Body == nil || seen[f] {
			return
		}
		seen[f] = true
		for _, g := range withReceives([]*FunDecl{f}) {
			for _, c := range g.calls {
				run(c)
			}
			eachStmt(g.Body, func(s Stmt) {
				if s, ok := s.(*GotoStmt); ok {
					enter(s.Target)
				}
			})
		}
	}
	enter = func(s *StateDecl) {
		if s == nil || in[s] {
			return
		}
		in[s] = true
		run(s.Entry)
		for _, t := range s.transitions() {
			if run(t.Fun); t.Kind == Goto {
				enter(t.Target)
			}
		}
	}
	enter(d.Start)
	return in
}
