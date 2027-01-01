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
	var announced []Expr
	for _, f := range funs {
		eachStmt(f.Body, func(s Stmt) {
			switch s := s.(type) {
			case *SendStmt:
				sends = append(sends, s)
			case *AnnounceStmt:
				announced = append(announced, s.Event)
			case *ReceiveStmt:
				for _, c := range s.Cases {
					for _, e := range c.Events {
						recv[e] = true
					}
				}
			}
		})
	}
	uses := map[string]int{haltEvent: 1} // how often code or a proof names each event: perhaps to send it, through a variable too
	for e := range prog.tys {
		if ev := constEvent(e); ev != "" {
			uses[ev]++
		}
	}
	prog.specOnly = onlyAnnounced(announced, sends, uses)
	warn := func(at Pos, hint, msg string, args ...any) {
		prog.Warnings = append(prog.Warnings, Warning{Pos: at, Msg: fmt.Sprintf(msg, args...), Hint: hint})
	}

	prog.lintNeverSent(warn)
	for _, s := range sends {
		ev := constEvent(s.Event)
		t := prog.tys[s.Target]
		m := (*MachineDecl)(nil)
		if t != nil && t.kind == kPerm {
			m = prog.MachineByID[t.name]
		}
		if ev == "" || ev == haltEvent || m == nil || m.Spec || recv[ev] ||
			slices.ContainsFunc(m.States, func(st *StateDecl) bool { return st.On[ev] != nil }) {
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
				if tr := s.On[e]; (tr.Kind == Do || tr.Kind == Goto) && uses[e] == 0 {
					warn(tr.Pos, "send or raise "+e+" where it should happen, or remove the handler",
						"%s.%s on %s: nothing sends or raises %s, so this handler never runs", m.Name, s.Name, e, e)
				}
			}
		}
	}
}

// lintNeverSent warns where a rule asks whether an event was sent, or is on its way, that is only announced: it never is, so a
// rule about all those events holds whatever the program does.
func (prog *Program) lintNeverSent(warn func(at Pos, hint, msg string, args ...any)) {
	first := map[string]*FlyingExpr{} // by event
	for e := range prog.tys {
		if e, ok := e.(*FlyingExpr); ok {
			if ev := prog.tys[e.X].name; prog.specOnly[ev] && (first[ev] == nil || e.compare(first[ev].Pos) < 0) {
				first[ev] = e
			}
		}
	}
	for _, ev := range slices.Sorted(maps.Keys(first)) {
		e := first[ev]
		word := "inflight"
		if e.Sent {
			word = "sent"
		}
		warn(e.Pos, "keep what the rule needs in a variable of a spec that observes "+ev,
			"`%s %s` is never true: %s is only announced, and no machine is sent it", word, written(e.X), ev)
	}
}

// constEvent is the event that e names, or "".
func constEvent(e Expr) string {
	if id, ok := e.(*IdentExpr); ok && id.Kind == Constant {
		if ev, ok := id.Const.(EventV); ok {
			return string(ev)
		}
	}
	return ""
}

// onlyAnnounced is the events that are announced and that no machine is ever sent: nothing else uses them, such as a send, a
// raise or a value, and each send names its event, so none takes one from a parameter or a payload.
func onlyAnnounced(announced []Expr, sends []*SendStmt, uses map[string]int) map[string]bool {
	if slices.ContainsFunc(sends, func(s *SendStmt) bool { return constEvent(s.Event) == "" }) {
		return nil
	}
	n := map[string]int{}
	for _, e := range announced {
		n[constEvent(e)]++
	}
	only := map[string]bool{}
	for ev := range n {
		only[ev] = n[ev] == uses[ev]
	}
	return only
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
