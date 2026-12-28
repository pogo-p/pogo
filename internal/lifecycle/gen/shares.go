package gen

import (
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// findShares finds the types whose elements change in lists that another list may share, so that it matters whether
// append writes into the old one's memory.
func (n *needs) findShares() {
	n.shares = map[int]bool{}
	mark := func(t types.Type) {
		if s, ok := under(t).(*types.Slice); ok {
			n.shares[n.id(s.Elem())] = true
		}
	}
	for _, f := range n.c.all {
		for ins := range instrs(f) {
			switch i := ins.(type) {
			case *ssa.Store:
				if at, ok := i.Addr.(*ssa.IndexAddr); ok {
					mark(at.X.Type())
				}
			case *ssa.Call:
				switch builtin(&i.Call) {
				case "copy":
					mark(i.Call.Args[0].Type())
				case "append":
					a := i.Call.Args[0]
					s, cut := a.(*ssa.Slice)
					if cut && s.High != nil || appends(a) > 1 {
						mark(a.Type())
					}
				}
			}
		}
	}
}

// appends counts those to v itself.
func appends(v ssa.Value) (n int) {
	if v.Referrers() == nil {
		return 0
	}
	for _, r := range *v.Referrers() {
		if c, ok := r.(*ssa.Call); ok && builtin(&c.Call) == "append" && c.Call.Args[0] == v {
			n++
		}
	}
	return n
}
