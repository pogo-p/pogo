package gen

import (
	"go/constant"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// limited: every http.Client in the program is made with a constant time limit and keeps one, and requests go
// through clients, so none hangs.
func (g *gen) limited(pkg *types.Package) bool {
	if pkg == nil {
		return false
	}
	t := pkg.Scope().Lookup("Client").Type()
	limit := 0
	for i := range under(t).(*types.Struct).NumFields() {
		if under(t).(*types.Struct).Field(i).Name() == "Timeout" {
			limit = i
		}
	}
	var in func(types.Type) bool // there is a client in a value of that type, not behind a pointer
	in = func(o types.Type) bool {
		if types.Identical(o, t) {
			return true
		}
		switch u := under(o).(type) {
		case *types.Struct:
			for f := range u.Fields() {
				if in(f.Type()) {
					return true
				}
			}
		case *types.Array:
			return in(u.Elem())
		case *types.Tuple:
			for v := range u.Variables() {
				if in(deref(v.Type())) {
					return true
				}
			}
		}
		return false
	}
	set := func(a *ssa.Alloc) bool {
		for _, r := range *a.Referrers() {
			if f, ok := r.(*ssa.FieldAddr); ok && f.Field == limit && f.Block() == a.Block() {
				for _, s := range *f.Referrers() {
					if s, ok := s.(*ssa.Store); ok && s.Addr == f && s.Block() == a.Block() {
						return true
					}
				}
			}
		}
		return false
	}
	fine := func(i ssa.Instruction) bool {
		for _, o := range i.Operands(nil) {
			switch v := (*o).(type) {
			case *ssa.Const:
				if v.Value == nil && in(v.Type()) {
					return false
				}
			case *ssa.Global:
				if d := deref(v.Type()); in(d) || !g.own[v.Pkg.Pkg.Path()] && in(deref(d)) {
					return false
				}
			case *ssa.Function:
				if v.Pkg != nil && v.Pkg.Pkg == pkg && v.Signature.Recv() == nil {
					switch v.Name() {
					case "Get", "Head", "Post", "PostForm":
						return false
					}
				}
			}
		}
		switch i := i.(type) {
		case *ssa.Alloc:
			return !in(deref(i.Type())) || types.Identical(deref(i.Type()), t) && set(i)
		case *ssa.MakeSlice:
			return !in(under(i.Type()).(*types.Slice).Elem())
		case *ssa.MakeMap:
			return !in(under(i.Type()).(*types.Map).Elem())
		case *ssa.MakeChan:
			return !in(under(i.Type()).(*types.Chan).Elem())
		case *ssa.FieldAddr:
			if i.Field != limit || !types.Identical(deref(i.X.Type()), t) {
				return true
			}
			for _, r := range *i.Referrers() {
				if s, ok := r.(*ssa.Store); ok && s.Addr == i {
					if c, ok := s.Val.(*ssa.Const); !ok || c.Value == nil || c.Value.Kind() != constant.Int || constant.Sign(c.Value) <= 0 {
						return false
					}
				} else if l, ok := r.(*ssa.UnOp); !ok || l.Op != token.MUL {
					return false
				}
			}
		case *ssa.Call:
			if pkg, name := called(&i.Call); name == "RoundTrip" && pkg == "net/http" && i.Parent().Name() != name {
				return false
			}
			f := i.Call.StaticCallee()
			return f != nil && len(f.Blocks) > 0 || builtin(&i.Call) != "" || !in(deref(i.Type()))
		case *ssa.TypeAssert:
			return !in(deref(i.AssertedType))
		}
		return true
	}
	for f := range ssautil.AllFunctions(g.prog) {
		if f.Pkg != nil && !g.own[f.Pkg.Pkg.Path()] {
			continue
		}
		for i := range instrs(f) {
			if !fine(i) {
				return false
			}
		}
	}
	return true
}
