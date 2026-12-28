package p

import (
	"maps"
	"slices"
	"strings"
	"sync/atomic"
)

// Activity is how many schedules exercised each part of a machine kind the test created (P's activity coverage).
type Activity struct {
	Machine  string            `json:"machine"`
	Spec     bool              `json:"spec,omitempty"`
	Created  int               `json:"created"` // schedules that created one (specs: every schedule); 0: only its code is there
	States   []StateActivity   `json:"states"`
	Receives []ReceiveActivity `json:"receives,omitempty"` // in its own code
}

// recvCase is one case of a receive statement.
type recvCase struct {
	at     Pos
	events []string
	fun    *FunDecl
}

// withReceives is fs, then the functions of the receive cases in their bodies.
func withReceives(fs []*FunDecl) []*FunDecl {
	out := slices.Clone(fs)
	for _, c := range receives(fs) {
		out = append(out, c.fun)
	}
	return out
}

// receives are the receive cases in fs' bodies, nested ones included, in order.
func receives(fs []*FunDecl) []recvCase {
	var out []recvCase
	var walk func(*FunDecl)
	seen := map[*FunDecl]bool{}
	walk = func(f *FunDecl) {
		if f == nil || f.Body == nil || seen[f] {
			return
		}
		seen[f] = true
		eachStmt(f.Body, func(s Stmt) {
			if r, ok := s.(*ReceiveStmt); ok {
				for _, c := range r.Cases {
					out = append(out, recvCase{r.Pos, c.Events, c.Fun})
					walk(c.Fun)
				}
			}
		})
	}
	for _, f := range fs {
		walk(f)
	}
	return out
}

// byName are fs' functions sorted by name.
func byName(fs map[string]*FunDecl) []*FunDecl {
	var out []*FunDecl
	for _, n := range slices.Sorted(maps.Keys(fs)) {
		out = append(out, fs[n])
	}
	return out
}

// code is every function of the program and its machines; nil where a state has no entry or a transition no function.
func (prog *Program) code() []*FunDecl {
	out := byName(prog.Funs)
	for _, d := range prog.Machines {
		out = append(out, d.code()...)
	}
	return out
}

// code is every function of d: named ones by name, then each state's entry, handlers and exit.
func (d *MachineDecl) code() []*FunDecl {
	out := byName(d.Funs)
	for _, s := range d.States {
		out = append(out, s.Entry)
		for _, t := range s.transitions() {
			out = append(out, t.Fun)
		}
		out = append(out, s.Exit)
	}
	return out
}

// ReceiveActivity is one case of a receive: Ran counts the schedules where a machine took it.
type ReceiveActivity struct {
	At     string   `json:"at"`
	Events []string `json:"events"`
	Ran    int      `json:"ran"`
}

type StateActivity struct {
	State    string            `json:"state"`
	Entered  int               `json:"entered"`
	Handlers []HandlerActivity `json:"handlers,omitempty"`
}

// HandlerActivity is one of a state's handlers: Ran counts the schedules where it ran or, for defer, held back an
// event.
type HandlerActivity struct {
	Events []string `json:"events"` // null for `on null`
	Does   string   `json:"does"`   // do, goto <state>, defer or ignore
	Ran    int      `json:"ran"`
}

// numberParts gives each machine, state, handler and receive case its index in a run's hit list.
func (prog *Program) numberParts() {
	n := 0
	for _, d := range prog.Machines {
		d.part, n = n, n+1
		for _, s := range d.States {
			s.part, n = n, n+1
			for _, t := range s.transitions() {
				t.part, n = n, n+1
			}
		}
		d.recvs = receives(d.code())
		for _, c := range d.recvs {
			c.fun.part, n = n, n+1
		}
	}
	prog.globalRecvs = receives(byName(prog.Funs))
	for _, c := range prog.globalRecvs {
		c.fun.part, n = n, n+1
	}
	prog.nparts = n
}

// partCounts are a search's totals per part, or nil when it doesn't count activity.
func (prog *Program) partCounts(o Options) []atomic.Int64 {
	if !o.Activity {
		return nil
	}
	return make([]atomic.Int64, prog.nparts)
}

// mark records that a run reached part i.
func (r *run) mark(i int) {
	if r.hit != nil {
		r.hit[i] = true
	}
}

// hits counts schedules per part for one worker, merged at the end; hit is the list its runs mark.
type hits struct {
	n   []int64
	hit []bool
}

func newHits(parts []atomic.Int64) hits {
	return hits{n: make([]int64, len(parts)), hit: make([]bool, len(parts))}
}

// attach makes r mark its parts, when the search counts them.
func (h hits) attach(r *run) {
	if len(h.hit) > 0 {
		r.hit = h.hit
	}
}

// count adds a finished run's parts and clears them for the next run.
func (h hits) count(r *run) {
	for i, reached := range r.hit {
		if reached {
			h.n[i]++
			r.hit[i] = false
		}
	}
}

func (h hits) into(total []atomic.Int64) { addInto(h.n, total) }

// kinds are the machine kinds from and those their code could create in test t.
func (prog *Program) kinds(t *TestDecl, from []*MachineDecl) map[*MachineDecl]bool {
	out, seen := map[*MachineDecl]bool{}, map[*FunDecl]bool{}
	var kind func(*MachineDecl)
	var fun func(*FunDecl)
	kind = func(d *MachineDecl) {
		if d == nil || out[d] {
			return
		}
		out[d] = true
		for _, f := range withReceives(d.code()) {
			fun(f)
		}
	}
	fun = func(f *FunDecl) {
		if f == nil || seen[f] {
			return
		}
		seen[f] = true
		for _, e := range f.news {
			kind(t.creates(e))
		}
		for _, g := range withReceives(f.calls) {
			fun(g)
		}
	}
	for _, d := range from {
		kind(d)
	}
	return out
}

// activity is the report from parts' totals: test t's machine kinds, in declaration order, and the receive cases of
// global functions, which any kind may run.
func (prog *Program) activity(t *TestDecl, total []atomic.Int64) ([]Activity, []ReceiveActivity) {
	if total == nil {
		return nil, nil
	}
	cases := func(cs []recvCase) []ReceiveActivity {
		var out []ReceiveActivity
		for _, c := range cs {
			out = append(out, ReceiveActivity{At: c.at.String(), Events: c.events, Ran: int(total[c.fun.part].Load())})
		}
		return out
	}
	var out []Activity
	var created []*MachineDecl
	for _, d := range prog.Machines {
		if total[d.part].Load() > 0 {
			created = append(created, d)
		}
	}
	kinds := prog.kinds(t, created)
	for _, d := range prog.Machines {
		if !kinds[d] {
			continue
		}
		a := Activity{Spec: d.Spec, Machine: d.Name, Created: int(total[d.part].Load()), Receives: cases(d.recvs)}
		for _, s := range d.States {
			sa := StateActivity{State: s.Name, Entered: int(total[s.part].Load())}
			for _, t := range s.transitions() {
				sa.Handlers = append(sa.Handlers, HandlerActivity{Events: s.events(t), Does: t.does(), Ran: int(total[t.part].Load())})
			}
			a.States = append(a.States, sa)
		}
		out = append(out, a)
	}
	return out, cases(prog.globalRecvs)
}

// events are the events s handles with t, sorted.
func (s *StateDecl) events(t *Trans) []string {
	if t == s.Null {
		return []string{nullEvent}
	}
	var out []string
	for e, u := range s.On {
		if u == t {
			out = append(out, e)
		}
	}
	slices.Sort(out)
	return out
}

func (t *Trans) does() string {
	switch t.Kind {
	case Goto:
		return "goto " + t.Goto
	case Defer:
		return "defer"
	case Ignore:
		return "ignore"
	default:
		return "do"
	}
}

// Unreached names the states no schedule entered and the handlers none ran, as Machine.State or Machine.State on e do.
func (a Activity) Unreached() []string {
	var out []string
	for _, s := range a.States {
		if s.Entered == 0 {
			out = append(out, a.Machine+"."+s.State)
		}
		for _, h := range s.Handlers {
			if h.Ran == 0 {
				out = append(out, a.Machine+"."+s.State+" "+h.String())
			}
		}
	}
	for _, r := range a.Receives {
		if r.Ran == 0 {
			out = append(out, a.Machine+" "+r.String())
		}
	}
	return out
}

// String is the case as "receive at <pos> case e1, e2".
func (r ReceiveActivity) String() string {
	return "receive at " + r.At + " case " + strings.Join(r.Events, ", ")
}

// String is the handler as P writes it: on e1, e2 goto S.
func (h HandlerActivity) String() string {
	return "on " + strings.Join(h.Events, ", ") + " " + h.Does
}
