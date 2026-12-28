package gen

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// Mutexes under which nothing happens that is in the model, and nobody waits, are left out of it: no goroutine ever finds
// one held, and what is done under it comes to the same whenever it is done. Under one that stays, a stretch with nothing
// in the model only waits for a goroutine that holds it, or, if none of those can hang meanwhile, for nothing.

type locks struct {
	ops    map[ssa.CallInstruction]lockOp
	groups                              // which are one
	vague  map[any]bool                 // which mutex it is, isn't known
	loud   map[any]bool                 // stays in the model
	all    bool                         // all do
	hung   map[any]bool                 // may be held for ever
	tried  map[any]bool                 // somebody only looks whether it is free
	ring   map[any]bool                 // taken under one that is taken under it
	hollow map[ssa.CallInstruction]bool // under one that stays: begins or ends a stretch with nothing in the model
	inside map[*ssa.Function]bool
	onces  map[ssa.CallInstruction]onceOp
	inOnce map[any][]*ssa.Function // what may run in each sync.Once, nil if that isn't known
}

// onceOp is a call of Do on the sync.Once key, which runs f, or who knows what if that is nil.
type onceOp struct {
	key any
	f   *ssa.Function
}

type lockOp struct {
	key        any
	take, read bool
}

func (n *needs) isMutex(t types.Type) bool {
	return slices.Contains([]string{"Mutex", "RWMutex"}, n.syncType(t))
}

// syncType is the name of t, or of what it points to, in package sync.
func (n *needs) syncType(t types.Type) string {
	nt, ok := types.Unalias(deref(t)).(*types.Named)
	if ok && nt.Obj().Pkg() != nil && (nt.Obj().Pkg().Path() == "sync" || nt.Obj().Pkg() == n.g.libs["sync"].Pkg) {
		return nt.Obj().Name()
	}
	return ""
}

func (n *needs) findLocks() {
	l := &locks{ops: map[ssa.CallInstruction]lockOp{}, groups: groups{}, vague: map[any]bool{}, loud: map[any]bool{}, inside: map[*ssa.Function]bool{}, hollow: map[ssa.CallInstruction]bool{}, hung: map[any]bool{}, tried: map[any]bool{}, ring: map[any]bool{}, onces: map[ssa.CallInstruction]onceOp{}, inOnce: map[any][]*ssa.Function{}}
	n.locks = l
	key := func(v ssa.Value) any {
		ks, ok := n.mutexes(v, map[ssa.Value]bool{})
		if !ok || len(ks) == 0 {
			l.vague[v] = true
			return v
		}
		for _, k := range ks[1:] {
			l.join(ks[0], k)
		}
		return ks[0]
	}
	for _, f := range n.c.all {
		if r := f.Signature.Recv(); r != nil && n.isMutex(r.Type()) {
			continue
		}
		for ins := range instrs(f) {
			switch i := ins.(type) {
			case *ssa.MakeInterface:
				if n.isMutex(i.X.Type()) {
					l.loud[key(i.X)] = true
				}
			case ssa.CallInstruction:
				s := n.g.callee(i.Common())
				if s != nil && s.Pkg == n.g.libs["sync"] && s.Name() == "Do" && n.syncType(s.Params[0].Type()) == "Once" {
					o := onceOp{key: key(i.Common().Args[0])}
					switch v := i.Common().Args[1].(type) {
					case *ssa.Function, *ssa.MakeClosure:
						o.f = n.c.funcs(v)[0]
					}
					l.onces[i] = o
				}
				if s == nil || s.Pkg != n.g.libs["sync"] || len(s.Params) == 0 || !n.isMutex(s.Params[0].Type()) || len(i.Common().Args) == 0 {
					continue
				}
				k := key(i.Common().Args[0])
				l.inside[f] = true
				switch s.Name() {
				case "Lock", "RLock":
					l.ops[i] = lockOp{k, true, s.Name() == "RLock"}
				case "Unlock", "RUnlock":
					l.ops[i] = lockOp{k, false, s.Name() == "RUnlock"}
				case "TryLock", "TryRLock":
					l.loud[k], l.tried[k] = true, true
				default:
					l.loud[k] = true
				}
			}
		}
	}
	var vague any
	for _, o := range l.onces {
		if l.vague[o.key] {
			vague = o.key
		}
	}
	if vague != nil { // it may be any of them
		for _, o := range l.onces {
			l.join(o.key, vague)
		}
	}
	for _, o := range l.onces {
		l.inOnce[l.root(o.key)] = union(l.inOnce[l.root(o.key)], o.f)
	}
	for more := true; more; {
		more = false
		for i := range n.c.to {
			if f := i.Parent(); !l.inside[f] && slices.ContainsFunc(n.mayRun(i), func(f *ssa.Function) bool { return l.inside[f] }) {
				l.inside[f], more = true, true
			}
		}
	}
	for k := range l.loud {
		l.all = l.all || l.vague[k]
	}
	tried, loose := map[any]bool{}, false // loose: which are tried isn't known
	for k := range l.tried {
		tried[l.root(k)] = true
		loose = loose || l.vague[l.root(k)]
	}
	for i, o := range l.ops {
		if k := l.root(o.key); loose || tried[k] || len(tried) > 0 && l.vague[k] {
			if l.tried[k] = true; !o.take {
				n.swapCall(i, n.g.variant(n.g.callee(i.Common()), "slow"))
			}
		}
	}
}

// swapCall makes i call f, or what it does by itself.
func (n *needs) swapCall(i ssa.CallInstruction, f *ssa.Function) {
	c := i.Common()
	if delete(n.g.instead, c); f != nil {
		n.g.instead[c] = f
	} else {
		f = n.g.callee(c)
	}
	n.c.to[i] = &callees{fns: []*ssa.Function{f}}
}

// mutexes are the places the mutex at v may be, false if there may be others.
func (n *needs) mutexes(v ssa.Value, seen map[ssa.Value]bool) ([]any, bool) {
	if seen[v] {
		return nil, true
	}
	seen[v] = true
	var out []any
	from := func(v ssa.Value) bool {
		ks, ok := n.mutexes(v, seen)
		out = append(out, ks...)
		return ok
	}
	switch x := v.(type) {
	case *ssa.Alloc, *ssa.Global:
		return []any{x}, true
	case *ssa.FieldAddr:
		return []any{fieldOf{n.id(under(deref(x.X.Type()))), x.Field}}, true
	case *ssa.Phi:
		for _, e := range x.Edges {
			if !from(e) {
				return nil, false
			}
		}
		return out, true
	case *ssa.FreeVar:
		f := x.Parent()
		if f.Parent() == nil {
			return nil, false
		}
		for ins := range instrs(f.Parent()) {
			if m, ok := ins.(*ssa.MakeClosure); ok && m.Fn == f && !from(m.Bindings[slices.Index(f.FreeVars, x)]) {
				return nil, false
			}
		}
		return out, true
	case *ssa.Parameter:
		f := x.Parent()
		if n.c.isIn[f] {
			return nil, false
		}
		for i, o := range n.c.to {
			if slices.Contains(o.handed, f) || slices.Contains(o.fns, f) && i.Common().IsInvoke() {
				return nil, false
			}
			if slices.Contains(o.fns, f) && !from(i.Common().Args[slices.Index(f.Params, x)]) {
				return nil, false
			}
		}
		return out, true
	}
	return nil, false
}

// silent: the call on a mutex is left out.
func (n *needs) silent(i ssa.CallInstruction) bool {
	o := n.locks.ops[i]
	k := n.locks.root(o.key)
	return !n.locks.all && !n.locks.vague[k] && !n.locks.loud[k] || !o.take && n.locks.hollow[i]
}

// idleOnce: i is a call of Do on a sync.Once whose functions all do nothing that others can tell, so which of them runs, and
// when, is the same to everyone. One that takes a lock in there, as another Once does, may wait for one who waits for this.
func (n *needs) idleOnce(i ssa.CallInstruction) bool {
	l := n.locks
	o, ok := l.onces[i]
	return ok && !slices.ContainsFunc(l.inOnce[l.root(o.key)], func(f *ssa.Function) bool { return f == nil || !n.idle(f) || l.inside[f] })
}

// held is a mutex taken or let go in a function.
type held struct {
	f *ssa.Function
	k any
}

// hear finds the mutexes that matter after all, and of those the stretches that don't.
func (n *needs) hear() {
	l := n.locks
	stretches, order := map[held][]stretch{}, []held{}
	for _, f := range n.c.all {
		if !l.inside[f] {
			continue
		}
		for i := range callsIn(f) {
			o, ok := l.ops[i]
			if h := (held{f, l.root(o.key)}); ok && stretches[h] == nil {
				stretches[h] = n.stretches(f, h.k)
				order = append(order, h)
			}
		}
	}
	for _, h := range order {
		if ss := stretches[h]; !l.loud[h.k] && slices.ContainsFunc(ss, func(s stretch) bool { return !s.quiet }) {
			l.loud[h.k], n.more = true, true
			l.all = l.all || l.vague[h.k]
		}
	}
	n.findRings(stretches, order)
	hangs := map[*ssa.Function]trouble{}
	for _, h := range order {
		if !l.hung[h.k] && slices.ContainsFunc(stretches[h], func(s stretch) bool { return n.sticks(s, hangs) }) {
			l.hung[h.k], n.more = true, true
		}
	}
	for _, h := range order {
		if !l.all && !l.vague[h.k] && !l.loud[h.k] {
			continue
		}
		for _, s := range stretches[h] {
			s.quiet = s.quiet && !l.tried[h.k] && !slices.ContainsFunc(s.ops, func(i ssa.CallInstruction) bool {
				return l.ops[i].take && n.g.variant(n.g.swap(i.Common().StaticCallee()), "await") == nil
			})
			for _, i := range s.ops {
				if quiet := n.passes(i, s.quiet); quiet != l.hollow[i] {
					l.hollow[i], n.more = quiet, true
				}
			}
		}
	}
}

// passes makes i, if it takes a mutex, one that only waits while it is held, or a full one again.
func (n *needs) passes(i ssa.CallInstruction, on bool) bool {
	if !n.locks.ops[i].take {
		return on
	}
	if n.swapCall(i, nil); on {
		l := n.locks
		k := l.root(l.ops[i].key)
		how := "slip"
		if l.all || l.ring[k] || l.vague[k] || l.hung[k] {
			how = "await"
		}
		n.swapCall(i, n.g.variant(n.g.callee(i.Common()), how))
	}
	return on
}

// variants are what lib/sync has beside the methods of its mutexes, for where more is known.
var variants = map[string]map[string]string{
	"Mutex.Lock":      {"slip": "slip", "await": "await"},
	"RWMutex.RLock":   {"slip": "rslip", "await": "rawait"},
	"Mutex.Unlock":    {"slow": "slowUnlock"},
	"RWMutex.Unlock":  {"slow": "slowUnlock"},
	"RWMutex.RUnlock": {"slow": "slowRUnlock"},
}

// variant is the one of f, or nil.
func (g *gen) variant(f *ssa.Function, how string) *ssa.Function {
	if f.Pkg != g.libs["sync"] || f.Signature.Recv() == nil {
		return nil
	}
	name := variants[deref(f.Signature.Recv().Type()).(*types.Named).Obj().Name()+"."+f.Name()][how]
	if name == "" {
		return nil
	}
	return g.prog.LookupMethod(f.Signature.Recv().Type(), f.Pkg.Pkg, name)
}

// findRings finds the mutexes that may be taken while they are held already, or one is that they are taken under: only then
// can two goroutines each hold what the other wants.
func (n *needs) findRings(stretches map[held][]stretch, order []held) {
	l := n.locks
	under := map[any]map[any]bool{}
	for _, h := range order {
		if !l.vague[h.k] && !l.loud[h.k] {
			continue
		}
		if under[h.k] == nil {
			under[h.k] = map[any]bool{}
		}
		in := map[*ssa.Function]bool{}
		var visit func(f *ssa.Function)
		add := func(ins ssa.Instruction) {
			if _, ok := ins.(*ssa.Go); ok {
				return
			}
			if i, ok := ins.(ssa.CallInstruction); ok {
				if o, ok := l.ops[i]; ok && o.take {
					under[h.k][l.root(o.key)] = true
				}
				for _, f := range n.mayRun(i) {
					visit(f)
				}
			}
		}
		visit = func(f *ssa.Function) {
			if in[f] || !l.inside[f] {
				return
			}
			in[f] = true
			for ins := range instrs(f) {
				add(ins)
			}
		}
		for _, s := range stretches[h] {
			for _, ins := range s.in {
				add(ins)
			}
			if s.lost { // held who knows how long
				for f := range l.inside {
					visit(f)
				}
			}
		}
	}
	for k := range under {
		been, todo := map[any]bool{}, []any{k}
		for len(todo) > 0 {
			for o := range under[todo[0]] {
				if !been[o] {
					been[o] = true
					todo = append(todo, o)
				}
			}
			todo = todo[1:]
		}
		if been[k] && !l.ring[k] {
			l.ring[k], n.more = true, true
		}
	}
}

// stretch is a mutex taken and let go in a function: the calls that do, and whether nothing in the model is between.
type stretch struct {
	ops   []ssa.CallInstruction
	quiet bool
	in    []ssa.Instruction // what is between
	lost  bool              // not even that is known
}

// trouble is what may keep a function from coming to its end.
type trouble struct{ hang, panic bool }

// sticks: the mutex may stay held for ever.
func (n *needs) sticks(s stretch, known map[*ssa.Function]trouble) bool {
	if s.lost {
		return true
	}
	deferred := slices.ContainsFunc(s.ops, func(i ssa.CallInstruction) bool { _, ok := i.(*ssa.Defer); return ok })
	for _, ins := range s.in {
		if t := n.trouble(ins, known); t.hang || t.panic && !deferred {
			return true
		}
	}
	return false
}

func (t trouble) or(u trouble) trouble { return trouble{t.hang || u.hang, t.panic || u.panic} }

// allTrouble finds out about f and all it calls.
func (n *needs) allTrouble(f *ssa.Function, known map[*ssa.Function]trouble) trouble {
	var fs []*ssa.Function
	var visit func(f *ssa.Function)
	visit = func(f *ssa.Function) {
		if _, ok := known[f]; ok {
			return
		}
		known[f] = trouble{}
		fs = append(fs, f)
		for i := range callsIn(f) {
			for _, g := range n.mayRun(i) {
				visit(g)
			}
		}
	}
	visit(f)
	for more := true; more; {
		more = false
		for _, f := range fs {
			t := known[f]
			for ins := range instrs(f) {
				t = t.or(n.trouble(ins, known))
			}
			if t != known[f] {
				known[f], more = t, true
			}
		}
	}
	return known[f]
}

func (n *needs) trouble(ins ssa.Instruction, known map[*ssa.Function]trouble) (t trouble) {
	if n.flow[ins.Parent()].spins[ins.Block().Index] {
		t.hang = true
	}
	switch i := ins.(type) {
	case *ssa.Panic:
		t.panic = true
	case *ssa.Send:
		t.hang = true
	case *ssa.Select:
		t.hang = t.hang || i.Blocking
	case *ssa.UnOp:
		t.hang = t.hang || i.Op == token.ARROW
	case *ssa.Call, *ssa.Defer:
		cc := i.(ssa.CallInstruction).Common()
		if name := builtin(cc); name != "" {
			t.panic = name == "close"
			return t
		}
		if name := n.g.coreCall(cc); name != "" {
			t.hang = t.hang || slices.Contains([]string{"Await", "Signal", "Other", "Answer"}, name) || name == "Work" && n.g.work
			t.panic = name == "Goexit"
			return t
		}
		o := n.c.of(i.(ssa.CallInstruction))
		if o.outside && n.kept(ins) {
			t.hang = true
		}
		for _, f := range n.mayRun(i.(ssa.CallInstruction)) {
			u, ok := known[f]
			if !ok {
				u = n.allTrouble(f, known)
			}
			t = t.or(u)
		}
	}
	return t
}

// stretches are those of the mutex k in f; one that isn't quiet, if they can't be told apart.
func (n *needs) stretches(f *ssa.Function, k any) []stretch {
	const write, read, later = 1, 2, 2 // later is added once the unlock is deferred
	type state struct {
		kind int
		by   int // the stretch
	}
	var out []stretch
	one := groups{} // those that go on in one another
	lost := []stretch{{lost: true}}
	for i := range callsIn(f) {
		if o, ok := n.locks.ops[i]; ok && n.locks.root(o.key) == k {
			lost[0].ops = append(lost[0].ops, i)
		}
	}
	in := map[*ssa.BasicBlock]state{f.Blocks[0]: {}}
	todo := []*ssa.BasicBlock{f.Blocks[0]}
	for len(todo) > 0 {
		b := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		at := in[b]
		for _, ins := range b.Instrs {
			if i, ok := ins.(ssa.CallInstruction); ok {
				if o, ok := n.locks.ops[i]; ok && n.locks.root(o.key) == k {
					kind := write
					if o.read {
						kind = read
					}
					_, call := i.(*ssa.Call)
					_, deferred := i.(*ssa.Defer)
					switch {
					case o.take && call && at.kind == 0:
						at = state{kind, len(out)}
						out = append(out, stretch{quiet: true})
					case !o.take && call && at.kind == kind:
						at.kind = 0
					case !o.take && deferred && at.kind == kind:
						at.kind = kind + later
					default:
						return lost
					}
					out[at.by].ops = append(out[at.by].ops, i)
					continue
				}
			}
			if at.kind == 0 {
				continue
			}
			switch ins.(type) {
			case *ssa.Return, *ssa.Panic:
				if at.kind <= later {
					return lost
				}
			}
			out[at.by].in = append(out[at.by].in, ins)
			if n.flow[f].spins[b.Index] || !n.still(ins) {
				out[at.by].quiet = false
			}
		}
		for _, s := range b.Succs {
			if was, ok := in[s]; !ok {
				in[s] = at
				todo = append(todo, s)
			} else if was.kind != at.kind {
				return lost
			} else if at.kind != 0 {
				one.join(at.by, was.by)
			}
		}
	}
	for i := range out {
		if r := one.root(i).(int); r != i {
			out[r].ops = append(out[r].ops, out[i].ops...)
			out[r].in = append(out[r].in, out[i].in...)
			out[r].quiet = out[r].quiet && out[i].quiet
			out[i] = stretch{quiet: true}
		}
	}
	return out
}

// still: ins does nothing another goroutine could tell, and reads nothing others may change, as far as the model goes.
func (n *needs) still(ins ssa.Instruction) bool {
	if i, ok := ins.(ssa.CallInstruction); ok {
		if _, ok := n.locks.ops[i]; ok || slices.ContainsFunc(n.mayRun(i), func(f *ssa.Function) bool { return n.locks.inside[f] }) {
			return false
		}
	}
	if _, branch := ins.(*ssa.If); !branch && n.kept(ins) {
		return false
	}
	v, ok := ins.(ssa.Value)
	if !ok || !n.vals[v] || n.gone(v, 0) > 0 {
		return true
	}
	switch i := v.(type) {
	case *ssa.UnOp:
		return i.Op != token.MUL
	case *ssa.Lookup, *ssa.Range, *ssa.Next, *ssa.Call:
		return false
	}
	return true
}
