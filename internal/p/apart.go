package p

import "slices"

// Steps apart. A step that sends, tells specs or creates needs no other machine's step explored either, where none can
// do something first that depends on it: send to the same machine, tell the same spec, create one too, or be the
// receiver and take the null event or send to itself. Then the others can't tell that it was taken, nor it that they
// were, and each is still there after it. A machine is sent to only by those who hold its name, and what each may do from
// here on is read off its code.
//
// Unlike local steps these can go round for ever, and put another machine off for good. So a machine's step counts only if,
// for some way through it, the state it leads to is new or finished, all that comes of it explored, and so for the local
// steps after it that are explored alone. Taking these ways, what comes of a state is finished before it is, in whatever
// order the workers go: they come to a state where every machine is tried.
//
// It isn't done with specs that have hot states: which cycles are fair depends on the machines put off.

// acts is what a machine may do from some place in its code on, whatever it is sent.
type acts struct {
	tells uint64 // the monitors that may see it send or announce, by bit
	sends bool   // it may send to another machine
	makes bool   // it may create one; what that may do is counted too
	null  bool   // it may take the null event
	self  bool   // it may send to itself, as this
	leaks bool   // it may give its own name away
}

func (a *acts) join(o acts) {
	a.tells, a.sends, a.makes = a.tells|o.tells, a.sends || o.sends, a.makes || o.makes
	a.null, a.self, a.leaks = a.null || o.null, a.self || o.self, a.leaks || o.leaks
}

// actsOf is every state's, by part: of a machine that waits there for an event, and of one that is in a step or starts.
type actsOf struct{ waits, runs []acts }

// of is what m may do from now on.
func (a *actsOf) of(m *machine) *acts {
	switch m.park {
	case unstarted:
		return &a.runs[m.decl.Start.part]
	case idle:
		return &a.waits[m.state.part]
	case preempted, turning, receiving, dead:
	}
	return &a.runs[m.state.part]
}

// findActs is what t's machines may do by state; nil where that isn't known.
func (prog *Program) findActs(t *TestDecl) *actsOf {
	f := &actsFinder{t: t, seenBy: map[string]uint64{}, code: map[*FunDecl]*does{}}
	for i, d := range slices.Concat(t.Specs, t.Scenarios) { // in the order of a run's monitors
		for _, e := range d.Observes {
			f.seenBy[e] |= bitOf(i)
		}
		f.all |= bitOf(i)
	}
	a := &actsOf{waits: make([]acts, prog.nparts), runs: make([]acts, prog.nparts)}
	for grew := true; grew; {
		grew = false
		for _, m := range prog.Machines {
			if m.Spec {
				continue
			}
			for _, s := range m.States {
				waits, runs := a.waits[s.part], a.runs[s.part]
				waits.null = waits.null || s.Null != nil
				for _, t := range s.transitions() {
					f.join(a, &waits, t.Fun)
					if t.Target != nil {
						waits.join(a.runs[t.Target.part])
					}
				}
				f.join(a, &waits, s.Exit)
				runs.join(waits)
				f.join(a, &runs, s.Entry)
				grew = grew || waits != a.waits[s.part] || runs != a.runs[s.part]
				a.waits[s.part], a.runs[s.part] = waits, runs
			}
		}
	}
	if f.foreign {
		return nil
	}
	return a
}

type actsFinder struct {
	t       *TestDecl
	seenBy  map[string]uint64 // event -> the monitors that observe it
	all     uint64
	code    map[*FunDecl]*does
	foreign bool // some code calls a foreign function, whose values may hide a machine's name
}

// does is what a function's code does itself, and where it leads.
type does struct {
	acts
	to   []*StateDecl
	made []*MachineDecl
}

// join adds to into what fun does, from what a knows of the states it leads to.
func (f *actsFinder) join(a *actsOf, into *acts, fun *FunDecl) {
	if fun == nil {
		return
	}
	d := f.code[fun]
	if d == nil {
		d = &does{}
		f.code[fun] = d
		f.walk(d, fun, map[*FunDecl]bool{})
	}
	into.join(d.acts)
	for _, s := range d.to {
		into.join(a.runs[s.part])
	}
	for _, m := range d.made {
		its := a.runs[m.Start.part]
		into.join(acts{sends: its.sends, tells: its.tells, makes: its.makes})
	}
}

// walk adds what fun and those it calls do to d.
func (f *actsFinder) walk(d *does, fun *FunDecl, seen map[*FunDecl]bool) {
	if fun == nil || seen[fun] {
		return
	}
	seen[fun] = true
	if fun.Body == nil {
		f.foreign = true
		return
	}
	for _, g := range fun.calls {
		f.walk(d, g, seen)
	}
	for _, e := range fun.news {
		d.makes = true
		if m := f.t.creates(e); m != nil {
			d.made = append(d.made, m)
		}
	}
	eachStmt(fun.Body, func(s Stmt) {
		_, ops := operands(s)
		switch s := s.(type) {
		case *SendStmt:
			d.tells |= f.seers(s.Event)
			if _, ok := s.Target.(*ThisExpr); ok {
				d.self, ops = true, ops[1:]
			} else {
				d.sends = true
			}
		case *AnnounceStmt: // no machine learns a name from a spec
			d.tells |= f.seers(s.Event)
			d.leaks, ops = d.leaks || passes(s.Event) || passes(s.Payload), nil
		case *PrintStmt: // nor from a text
			d.leaks, ops = d.leaks || passes(s.X), nil
		case *AssertStmt:
			d.leaks = d.leaks || passes(s.Msg)
		case *GotoStmt:
			if s.Target != nil {
				d.to = append(d.to, s.Target)
			}
		case *ReceiveStmt:
			for _, c := range s.Cases {
				f.walk(d, c.Fun, seen)
			}
		}
		for _, o := range ops {
			d.leaks = d.leaks || leaks(*o.e)
		}
	})
}

// seers is the monitors that observe event ev.
func (f *actsFinder) seers(ev Expr) uint64 {
	if id, ok := ev.(*IdentExpr); ok && id.Kind == Constant {
		return f.seenBy[id.Name]
	}
	return f.all
}

// leaks says e may give its machine's own name on: it has this other than compared.
func leaks(e Expr) bool {
	given := 0
	inspect(e, func(e Expr) {
		switch e := e.(type) {
		case *ThisExpr:
			given++
		case *BinaryExpr:
			if e.Op == "==" || e.Op == "!=" {
				for _, x := range []Expr{e.X, e.Y} {
					if _, ok := x.(*ThisExpr); ok {
						given--
					}
				}
			}
		}
	})
	return given > 0
}

// passes says a function that e calls, or a machine that it creates, may be given its machine's own name.
func passes(e Expr) (given bool) {
	inspect(e, func(e Expr) {
		switch e := e.(type) {
		case *CallExpr:
			given = given || e.Fun != nil && slices.ContainsFunc(e.Args, leaks)
		case *NewExpr:
			given = given || leaks(e.Payload)
		}
	})
	return given
}

// apart says none of the first n machines but m can do anything, now or later, that depends on a step of m that did this.
func (r *run) apart(m *machine, did told, n int) bool {
	all := r.dfs.acts
	if all == nil || did.more || r.only != nil || did.to > n { // a guess from a world with more machines may name one that isn't there
		return false
	}
	var to *machine
	if did.to > 0 && r.machines[did.to-1].park != dead { // else it takes nothing any more
		to = r.machines[did.to-1]
	}
	return !slices.ContainsFunc(r.machines[:n], func(o *machine) bool {
		if o == m || o.park == dead {
			return false
		}
		may := all.of(o)
		return may.tells&did.monitors != 0 || may.makes && did.makes || o == to && (may.null || may.self) ||
			// one that sends may send to it, or give its name to another that does
			to != nil && may.sends && (r.prog.tablesName || o == to && may.leaks || o.knows(to.id))
	})
}

// knows says m holds the name of machine id where its code may still read it, or an event for it does.
func (m *machine) knows(id int) bool {
	if !m.listed || m.r.dfs.saves < 0 {
		m.names, m.listed = 0, true
		ids := &m.r.dfs.alikes.ids
		note := func(v Value) {
			*ids = machinesIn((*ids)[:0], v)
			for _, id := range *ids {
				m.names |= bitOf(id)
			}
		}
		m.eachOwn(note)
		for _, e := range m.inbox {
			note(e.payload)
		}
	}
	return m.names&bitOf(id) != 0
}

// bitOf is i's bit in a set of machines or monitors; those from 63 on share one.
func bitOf(i int) uint64 { return 1 << min(i, 63) }
