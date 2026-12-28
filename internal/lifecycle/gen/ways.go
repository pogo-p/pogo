package gen

import (
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// A way is one a value goes: from a value, a result or a place to another.
type way struct{ to, from any }

// ways are those of the values of the types that is picks. Calls that skip picks are left to who asks.
func (n *needs) ways(is func(types.Type) bool, skip func(ssa.CallInstruction) bool) []way {
	var out []way
	flow := func(t types.Type, to, from any) {
		if is(t) && to != nil && from != nil {
			out = append(out, way{n.root(to), n.root(from)})
		}
	}
	for _, f := range n.c.all {
		for ins := range instrs(f) {
			switch i := ins.(type) {
			case *ssa.Phi:
				for _, e := range i.Edges {
					flow(i.Type(), i, n.key(e))
				}
			case *ssa.ChangeType:
				flow(i.Type(), i, n.key(i.X))
			case *ssa.ChangeInterface:
				flow(i.Type(), i, n.key(i.X))
			case *ssa.UnOp:
				switch i.Op {
				case token.MUL:
					flow(i.Type(), i, n.pointsTo(i.X))
				case token.ARROW:
					t := under(i.X.Type()).(*types.Chan).Elem()
					flow(t, i, sentOn{n.id(t)})
					flow(t, part{i, 0}, sentOn{n.id(t)})
				default:
				}
			case *ssa.Field:
				if _, p := n.field(i.X.Type(), i.Field); p != nil {
					flow(i.Type(), i, p)
				}
			case *ssa.Index:
				flow(i.Type(), i, elemOf{n.id(i.Type())})
			case *ssa.Lookup:
				if m, ok := under(i.X.Type()).(*types.Map); ok {
					flow(m.Elem(), i, valOf{n.id(m)})
					flow(m.Elem(), part{i, 0}, valOf{n.id(m)})
				}
			case *ssa.Next:
				if r, ok := i.Iter.(*ssa.Range); ok && !i.IsString {
					m := under(r.X.Type()).(*types.Map)
					flow(m.Key(), part{i, 1}, keysOf{n.id(m)})
					flow(m.Elem(), part{i, 2}, valOf{n.id(m)})
				}
			case *ssa.TypeAssert:
				flow(i.AssertedType, i, inBox{n.id(i.AssertedType)})
				flow(i.AssertedType, part{i, 0}, inBox{n.id(i.AssertedType)})
				if types.IsInterface(i.AssertedType) {
					flow(i.AssertedType, i, n.key(i.X))
					flow(i.AssertedType, part{i, 0}, n.key(i.X))
				}
			case *ssa.Select:
				j := 2
				for _, s := range i.States {
					t := under(s.Chan.Type()).(*types.Chan).Elem()
					if s.Dir == types.SendOnly {
						flow(t, sentOn{n.id(t)}, n.key(s.Send))
						continue
					}
					flow(t, part{i, j}, sentOn{n.id(t)})
					j++
				}
			case *ssa.MakeInterface:
				flow(i.X.Type(), inBox{n.id(i.X.Type())}, n.key(i.X))
			case *ssa.Store:
				if n.listed(i.Addr) {
					continue
				}
				flow(i.Val.Type(), n.pointsTo(i.Addr), n.key(i.Val))
			case *ssa.Send:
				flow(i.X.Type(), sentOn{n.id(i.X.Type())}, n.key(i.X))
			case *ssa.MapUpdate:
				m := under(i.Map.Type()).(*types.Map)
				flow(m.Key(), keysOf{n.id(m)}, n.key(i.Key))
				flow(m.Elem(), valOf{n.id(m)}, n.key(i.Value))
			case *ssa.MakeClosure:
				for j, v := range i.Bindings {
					flow(v.Type(), i.Fn.(*ssa.Function).FreeVars[j], n.key(v))
				}
			case *ssa.Return:
				for j, r := range i.Results {
					flow(r.Type(), result{f, j}, n.key(r))
				}
			case ssa.CallInstruction:
				cc := i.Common()
				if skip(i) {
					continue
				}
				for _, f := range n.c.of(i).fns {
					ps := f.Params
					if cc.IsInvoke() && len(ps) > 0 {
						flow(ps[0].Type(), ps[0], inBox{n.id(ps[0].Type())})
						ps = ps[1:]
					}
					for j, p := range ps {
						if j < len(cc.Args) {
							flow(p.Type(), p, n.key(cc.Args[j]))
						}
					}
					v := i.Value()
					if v == nil {
						continue
					}
					for j := range f.Signature.Results().Len() {
						t := f.Signature.Results().At(j).Type()
						if _, ok := v.Type().(*types.Tuple); ok {
							flow(t, part{v, j}, result{f, j})
						} else {
							flow(t, v, result{f, 0})
						}
					}
				}
			}
		}
	}
	return out
}
