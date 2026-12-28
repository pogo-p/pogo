package gen

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// An end is one side of some channels.
type end struct {
	kind int
	puts bool
}

// kinds numbers the channels that may be the same one alike, by the values and places that hold them; 0 may be any.
func (n *needs) kinds() {
	one, fed := groups{}, map[any]bool{}
	var order []any // of chanOf, for the same numbers each time
	isChan := func(t types.Type) bool { _, ok := under(t).(*types.Chan); return ok }
	ways := n.ways(isChan, func(ssa.CallInstruction) bool { return false })
	for _, w := range ways {
		if fed[w.to] = true; w.from == (at{0}) || w.to == (at{0}) {
			continue // nil, or in what lib's version leaves out
		}
		for _, k := range []any{w.to, w.from} {
			if _, ok := n.chanOf[k]; !ok {
				n.chanOf[k] = 0
				order = append(order, k)
			}
		}
		one.join(w.to, w.from)
	}
	strange := map[any]bool{}
	for _, k := range n.lend(ways) {
		strange[one.root(k)], n.chanOf[k] = true, 0
	}
	for _, k := range order {
		if !fed[k] && n.unmade(k) {
			strange[one.root(k)] = true
		}
	}
	nums := map[any]int{}
	for _, k := range order {
		r := one.root(k)
		if strange[r] {
			continue
		}
		if nums[r] == 0 {
			nums[r] = len(nums) + 1
		}
		n.chanOf[k] = nums[r]
	}
}

// unmade: k is a value that the program doesn't make a channel of.
func (n *needs) unmade(k any) bool {
	p, ok := k.(part)
	if v, value := k.(ssa.Value); value {
		p.v, ok = v, true
	}
	switch v := p.v.(type) {
	case *ssa.MakeChan:
		return false
	case *ssa.Call:
		return coreName(orNil(n.g.callee(&v.Call))) != "Under"
	}
	return ok
}

// chanKind is the number of the channels that v may be.
func (n *needs) chanKind(v ssa.Value) int {
	k := n.root(n.key(v))
	if _, ok := n.chanOf[k]; !ok { // goes nowhere
		n.chanOf[k] = len(n.chanOf) + 1_000_000
		if n.unmade(k) {
			n.chanOf[k] = 0
		}
	}
	return n.chanOf[k]
}

// runs are the functions that a goroutine started at s runs, or one it starts.
func (c *calls) runs(s site) []*ssa.Function {
	if out, ok := c.ran[s.i]; ok {
		return out
	}
	var out []*ssa.Function
	in := map[*ssa.Function]bool{}
	var reach func(*ssa.Function)
	reach = func(f *ssa.Function) {
		if in[f] {
			return
		}
		in[f] = true
		out = append(out, f)
		for i := range callsIn(f) {
			c.each(i, reach)
		}
	}
	c.each(s.i, reach)
	c.ran[s.i] = out
	return out
}

// globalsOf are the numbers of the global variables in the model that those functions name, and of what they may have the
// library call.
func (g *gen) globalsOf(s site) (out []int) {
	add := func(v ssa.Value) {
		if id := g.globs[v]; id > 0 {
			out = union(out, id)
		}
	}
	for _, f := range g.c.runs(s) {
		for ins := range instrs(f) {
			for _, o := range ins.Operands(nil) {
				if v, ok := (*o).(*ssa.Global); ok {
					add(g.ours(v))
				}
			}
			if i, ok := ins.(ssa.CallInstruction); ok {
				for _, h := range g.n.given(i) {
					add(h.from)
				}
			}
		}
	}
	slices.Sort(out)
	return out
}

// ends are the sides of channels that those functions may be at.
func (g *gen) ends(s site) (out []end) {
	add := func(ch ssa.Value, puts bool) { out = union(out, end{g.n.chanKind(ch), puts}) }
	for _, f := range g.c.runs(s) {
		for ins := range instrs(f) {
			switch i := ins.(type) {
			case *ssa.Send:
				add(i.Chan, true)
			case *ssa.UnOp:
				if i.Op == token.ARROW {
					add(i.X, false)
				}
			case *ssa.Select:
				for _, st := range i.States {
					add(st.Chan, st.Dir == types.SendOnly)
				}
			}
		}
	}
	return out
}

// each function i calls, or has called.
func (c *calls) each(i ssa.CallInstruction, do func(*ssa.Function)) {
	for _, f := range c.g.n.mayRun(i) {
		do(f)
	}
}
