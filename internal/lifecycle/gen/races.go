package gen

import (
	"go/token"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// Data that several goroutines come to, that changes after it is made, and that no mutex guards: another goroutine may
// change it between two steps that read or write it, so each of them is a wait where others may come first.

// access is an instruction that reads or writes a place of the program's own.
type access struct {
	ins   ssa.Instruction
	on    ssa.Value // the pointer or map
	write bool
}

// findRaces finds those accesses: for each, what others may change.
func (n *needs) findRaces() {
	n.racy = map[ssa.Instruction]ssa.Value{}
	by := map[any][]access{}
	add := func(k any, a access) {
		if k = n.root(k); n.places[k] {
			by[k] = append(by[k], a)
		}
	}
	for _, f := range n.c.all {
		if h := home(f); h == nil || !n.g.own[h.Pkg.Path()] || slices.Contains(asIs, h.Pkg.Path()) {
			continue
		}
		for ins := range instrs(f) {
			if s, ok := ins.(*ssa.Store); !ok || !n.wide(s.Val.Type()) && !n.makes(s) {
				n.writes(ins, func(k any, on ssa.Value) { add(k, access{ins, on, true}) })
			}
			switch i := ins.(type) {
			case *ssa.UnOp:
				if g, ok := i.X.(*ssa.Global); i.Op == token.MUL && !n.wide(i.Type()) && (!ok || n.g.own[g.Pkg.Pkg.Path()]) {
					add(n.pointsTo(i.X), access{i, i.X, false})
				}
			case *ssa.Lookup:
				if k := n.sames.dict(i.X); k != nil {
					add(k, access{i, i.X, false})
				}
			case *ssa.Call:
				if builtin(&i.Call) == "len" {
					if k := n.sames.dict(i.Call.Args[0]); k != nil {
						add(k, access{i, i.Call.Args[0], false})
					}
				}
			}
		}
	}
	guards := n.guards()
	for _, as := range by {
		some := func(is func(access) bool) bool { return slices.ContainsFunc(as, is) }
		if !some(func(a access) bool { return a.write }) || !some(func(a access) bool { return n.sames.others[a.ins.Parent()] }) {
			continue
		}
		var all map[any]bool // the mutexes held at each
		for i, a := range as {
			if held := guards(a); i == 0 {
				all = held
			} else {
				maps.DeleteFunc(all, func(k any, _ bool) bool { return !held[k] })
			}
		}
		if len(all) > 0 {
			continue
		}
		for _, a := range as {
			n.racy[a.ins] = a.on
		}
	}
}

// makes: s fills in what the function made just before, which nobody else has yet.
func (n *needs) makes(s *ssa.Store) bool {
	a := fresh(s.Addr)
	if a == nil || a.Block() != s.Block() {
		return false
	}
	is := a.Block().Instrs
	return !slices.ContainsFunc(is[slices.Index(is, ssa.Instruction(a)):slices.Index(is, ssa.Instruction(s))], func(i ssa.Instruction) bool {
		switch i := i.(type) {
		case *ssa.MakeClosure, *ssa.Send, *ssa.Go:
			return true
		case *ssa.Call:
			return slices.Contains(i.Call.Args, ssa.Value(a))
		case *ssa.Store:
			return i.Val == a
		}
		return false
	})
}

// guards finds the mutexes held at an access: taken in its function, or wherever that is called from.
func (n *needs) guards() func(access) map[any]bool {
	l := n.locks
	in := map[ssa.Instruction]map[any]bool{} // also for reading only: held{nil, k}
	for _, f := range n.c.all {
		if !l.inside[f] {
			continue
		}
		done := map[any]bool{}
		for i := range callsIn(f) {
			o, ok := l.ops[i]
			k := l.root(o.key)
			if !ok || done[k] || l.vague[k] {
				continue
			}
			done[k] = true
			for _, s := range n.stretches(f, k) {
				for _, ins := range s.in {
					if in[ins] == nil {
						in[ins] = map[any]bool{}
					}
					in[ins][held{k: k}] = true
					if !slices.ContainsFunc(s.ops, func(i ssa.CallInstruction) bool { return l.ops[i].read }) {
						in[ins][k] = true
					}
				}
			}
		}
	}
	calls, free := n.c.whoCalls() // free: starts with none held
	for _, f := range n.c.roots {
		free[f] = true
	}
	for f, is := range calls {
		free[f] = free[f] || slices.ContainsFunc(is, func(i ssa.CallInstruction) bool { _, starts := i.(*ssa.Go); return starts })
	}
	var entry func(f *ssa.Function, been map[*ssa.Function]bool) map[any]bool
	at := func(i ssa.Instruction, been map[*ssa.Function]bool) map[any]bool {
		out := entry(i.Parent(), been)
		maps.Copy(out, in[i])
		return out
	}
	entry = func(f *ssa.Function, been map[*ssa.Function]bool) map[any]bool {
		var all map[any]bool
		if free[f] || been[f] || len(calls[f]) == 0 {
			return map[any]bool{}
		}
		been[f] = true
		defer delete(been, f)
		for _, i := range calls[f] {
			h := at(i, been)
			if all == nil {
				all = h
				continue
			}
			maps.DeleteFunc(all, func(k any, _ bool) bool { return !h[k] })
		}
		return all
	}
	return func(a access) map[any]bool {
		out := map[any]bool{}
		for k := range at(a.ins, map[*ssa.Function]bool{}) {
			if h, reading := k.(held); reading && !a.write {
				out[h.k] = true
			} else if !reading {
				out[k] = true
			}
		}
		return out
	}
}
