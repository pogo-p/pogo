package gen

import (
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// Of an error or pointer that is only ever compared with nil, only that is in the model: whether it is.

type nils struct {
	n    *needs
	full map[ssa.Value]bool     // more than that is asked of it
	res  map[any]bool           // and of results
	free map[*ssa.Function]bool // called from outside too
}

func (n *needs) findNils() *nils {
	l := &nils{n: n, full: map[ssa.Value]bool{}, res: map[any]bool{}}
	_, l.free = n.c.whoCalls()
	for more := true; more; {
		more = false
		mark := func(v ssa.Value) {
			if v != nil && !l.full[v] {
				l.full[v], more = true, true
			}
		}
		for _, f := range n.c.all {
			for ins := range instrs(f) {
				l.uses(f, ins, mark)
				if i, ok := ins.(*ssa.Call); ok {
					for _, f := range n.c.of(i).fns {
						for j := range f.Signature.Results().Len() {
							if k := (result{f, j}); !l.res[k] && l.asked(i, j) {
								l.res[k], more = true, true
							}
						}
					}
				}
			}
		}
	}
	return l
}

// asked: result j of the call i is asked for more than nil.
func (l *nils) asked(i *ssa.Call, j int) bool {
	if _, several := i.Type().(*types.Tuple); !several {
		return l.full[i]
	}
	for _, r := range *i.Referrers() {
		if x, ok := r.(*ssa.Extract); !ok || x.Index == j && l.full[x] {
			return true
		}
	}
	return false
}

// uses marks what ins, in the model, asks more of than whether it is nil.
func (l *nils) uses(f *ssa.Function, ins ssa.Instruction, mark func(ssa.Value)) {
	n := l.n
	switch i := ins.(type) {
	case *ssa.DebugRef:
		return
	case *ssa.Return:
		for j, r := range i.Results {
			if n.returned(f, j) && (l.res[result{f, j}] || l.free[f]) {
				mark(r)
			}
		}
		return
	case *ssa.Extract:
		return
	case *ssa.Phi:
		if l.full[i] {
			for _, e := range i.Edges {
				mark(e)
			}
		}
		return
	case *ssa.ChangeInterface:
		if l.full[i] {
			mark(i.X)
		}
		return
	case *ssa.BinOp:
		if i.Op == token.EQL || i.Op == token.NEQ {
			if isNil(i.Y) || isNil(i.X) {
				return
			}
		}
	}
	if v, ok := ins.(ssa.Value); !n.kept(ins) && (!ok || !n.vals[v]) {
		if _, branch := ins.(*ssa.If); !branch {
			return
		}
	}
	for _, o := range ins.Operands(nil) {
		mark(*o)
	}
}

func isNil(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.Value == nil
}

func hasNil(t types.Type) bool {
	switch under(t).(type) {
	case *types.Interface, *types.Pointer, *types.Signature:
		return true
	}
	return false
}

// phi: only whether the variable is nil matters.
func (l *nils) phi(p *ssa.Phi) bool { return hasNil(p.Type()) && !l.full[p] }

// result: only whether result j of f is nil matters.
func (l *nils) result(f *ssa.Function, j int) bool {
	return hasNil(f.Signature.Results().At(j).Type()) && !l.res[result{f, j}] && !l.free[f]
}
