package gen

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Plain data (numbers, strings, lists of them) starts out forgotten, in memory and as what functions return: whoever reads
// it finds anything, and a verdict that rests on it is a guess. What a bug's way there rested on is brought back, by name, and the model written again.

// kind is the type of what is in a place.
func (n *needs) kind(k any) types.Type {
	switch x := k.(type) {
	case fieldOf:
		return n.types[x.t-1].(*types.Struct).Field(x.i).Type()
	case elemOf:
		return n.types[x.t-1]
	case at:
		if x.t > 0 {
			return n.types[x.t-1]
		}
	case keysOf:
		return n.types[x.t-1]
	case valOf:
		return n.types[x.t-1]
	case sentOn:
		return n.types[x.t-1]
	case inBox:
		return n.types[x.t-1]
	case merged:
		return x.of.Type()
	case result:
		return x.f.Signature.Results().At(x.i).Type()
	case ssa.Value:
		return deref(x.Type())
	}
	return nil
}

// describe names a place the same way each time the model is written.
func (n *needs) describe(k any) string {
	name := func(t int) string { return types.TypeString(n.types[t-1], (*types.Package).Name) }
	switch x := k.(type) {
	case fieldOf:
		return "field " + n.types[x.t-1].(*types.Struct).Field(x.i).Name() + " of " + name(x.t)
	case elemOf:
		return "elements " + name(x.t)
	case at:
		if x.t == 0 {
			return "at nothing"
		}
		return "at " + name(x.t)
	case keysOf:
		return "keys " + name(x.t)
	case valOf:
		return "values " + name(x.t)
	case sentOn:
		return "sent " + name(x.t)
	case inBox:
		return "in box " + name(x.t)
	case countIn:
		return "how many are in the channel made at " + n.g.prog.Fset.Position(x.made.Pos()).String()
	case ends:
		return "when a context knows that the one it is under ended"
	case merged:
		return "variable " + x.of.Name() + " " + x.of.Comment + " in " + x.of.Parent().String()
	case rounds:
		return "how large " + x.of.Name() + " " + x.of.Comment + " in " + x.of.Parent().String() + " is"
	case result:
		return fmt.Sprintf("result %d of %s", x.i, x.f)
	case ssa.Value:
		in := ""
		if p := x.Parent(); p != nil {
			in = p.String()
		}
		return "variable " + x.Name() + " in " + in + " at " + n.g.prog.Fset.Position(x.Pos()).String()
	}
	return fmt.Sprintf("%T", k)
}

// plain: a value of the type says nothing by itself about who waits for what.
func (n *needs) plain(t types.Type, seen map[types.Type]bool) bool {
	if n.g.mapped(t) != t {
		return false
	}
	if nt, ok := types.Unalias(t).(*types.Named); ok && nt.Obj().Pkg() != nil && strings.HasPrefix(nt.Obj().Pkg().Path(), libPath) {
		return false
	}
	if seen[t] {
		return true
	}
	seen[t] = true
	if types.Identical(t, types.Universe.Lookup("error").Type()) {
		return true
	}
	switch u := under(t).(type) {
	case *types.Interface:
		return u.Empty()
	case *types.Basic:
		return u.Kind() != types.UnsafePointer
	case *types.Slice:
		return n.plain(u.Elem(), seen)
	case *types.Array:
		return n.plain(u.Elem(), seen)
	case *types.Pointer:
		return n.plain(u.Elem(), seen)
	case *types.Map:
		return n.plain(u.Key(), seen) && n.plain(u.Elem(), seen)
	case *types.Struct:
		for i := range u.NumFields() {
			if !n.plain(u.Field(i).Type(), seen) {
				return false
			}
		}
		return true
	}
	return false
}

// inLib: the place is a variable or field of a library's short version, all of which matters.
func (n *needs) inLib(k any) bool {
	var p *types.Package
	in := func(f *ssa.Function) {
		if h := home(f); h != nil {
			p = h.Pkg
		}
	}
	switch x := k.(type) {
	case fieldOf:
		p = n.types[x.t-1].(*types.Struct).Field(x.i).Pkg()
	case result:
		in(x.f)
	case merged:
		in(x.of.Parent())
	case *ssa.Parameter:
		return false
	case *ssa.Global:
		p = x.Pkg.Pkg
	case ssa.Value:
		if f := x.Parent(); f != nil {
			in(f)
		}
	}
	if p == nil {
		return false
	}
	name, ok := strings.CutPrefix(p.Path(), libPath)
	return ok && !slices.Contains([]string{"atomic", "slices", "maps"}, name) || slices.Contains(asIs, p.Path())
}

// forgettable: k, needed, is left out until it is asked for by name.
func (n *needs) forgettable(k any) bool {
	if r, ok := k.(result); ok { // all of a function's results, or none: they go together
		if n.runs[k] {
			return false
		}
		for v := range r.f.Signature.Results().Variables() {
			if !n.plain(v.Type(), map[types.Type]bool{}) {
				return false
			}
		}
	}
	if g, ok := k.(*ssa.Global); ok && n.g.theirVar(g) {
		return false
	}
	if m, ok := k.(merged); ok && (fewRounds(m.of) || n.picks(m.of)) {
		return false
	}
	t := n.kind(k)
	return t != nil && !n.fixed[k] && !n.inLib(k) && !jumps(k) && !n.g.keep[n.describe(k)] && n.plain(t, map[types.Type]bool{})
}

// jumps: k is where a loop over a function's values goes on. Without it each such loop may panic.
func jumps(k any) bool {
	name := ""
	switch x := k.(type) {
	case *ssa.Alloc:
		name = x.Comment
	case *ssa.FreeVar:
		name = x.Name()
	}
	return strings.HasPrefix(name, "jump$") // no name a program can have
}

// picks: p says which of a list's elements is meant, and those are more than plain data: without it, it would be any.
func (n *needs) picks(p *ssa.Phi) bool {
	uses := slices.Clone(*p.Referrers())
	for _, r := range *p.Referrers() {
		if b, ok := r.(*ssa.BinOp); ok && (b.Op == token.ADD || b.Op == token.SUB) {
			uses = append(uses, *b.Referrers()...)
		}
	}
	return slices.ContainsFunc(uses, func(r ssa.Instruction) bool {
		at, ok := r.(*ssa.IndexAddr)
		return ok && at.Index != nil && !n.plain(deref(at.Type()), map[types.Type]bool{})
	})
}

// forgot is the number a forgotten place goes by in the model, or 0.
func (n *needs) forgot(k any) int {
	if k = n.root(k); n.places[k] {
		return 0
	}
	return n.dims[k]
}

// recall takes a function's results out of the forgotten, now that it has to run anyway.
func (n *needs) recall(f *ssa.Function) {
	for j := range f.Signature.Results().Len() {
		k := n.root(result{f, j})
		n.runs[k] = true
		if n.dims[k] > 0 {
			delete(n.dims, k)
			n.res[k], n.more = true, true
		}
	}
}

// hold keeps a place whatever is in it.
func (n *needs) hold(k any) {
	k = n.root(k)
	n.fixed[k] = true
	if !n.places[k] {
		n.places[k], n.more = true, true
	}
}

// from is the place ins reads its value from, part j of it for one that is several.
func (n *needs) from(v ssa.Value, j int) any {
	switch i := v.(type) {
	case *ssa.BinOp:
		k, _ := n.vague(i)
		return k
	case *ssa.Phi:
		return n.scalar(merged{i})
	case *ssa.UnOp:
		if i.Op == token.MUL && !n.wide(i.Type()) {
			if g, ok := i.X.(*ssa.Global); ok && n.g.theirVar(g) {
				return nil
			}
			return n.pointsTo(i.X)
		}
		if i.Op == token.ARROW && j == 0 {
			return n.scalar(sentOn{n.id(under(i.X.Type()).(*types.Chan).Elem())})
		}
	case *ssa.Field:
		if t, p := n.field(i.X.Type(), i.Field); p != nil && !n.wide(t) {
			return p
		}
	case *ssa.Index:
		if _, str := under(i.X.Type()).(*types.Basic); !str {
			return n.scalar(elemOf{n.id(i.Type())})
		}
	case *ssa.Lookup:
		if m, ok := under(i.X.Type()).(*types.Map); ok {
			if n.missing(keysOf{n.id(m)}) {
				return keysOf{n.id(m)}
			}
			if j == 0 && !n.wide(m.Elem()) {
				return valOf{n.id(m)}
			}
		}
	case *ssa.Next:
		if r, ok := i.Iter.(*ssa.Range); ok && !i.IsString {
			m := under(r.X.Type()).(*types.Map)
			if n.missing(keysOf{n.id(m)}) {
				return keysOf{n.id(m)}
			}
			if j == 2 && !n.wide(m.Elem()) {
				return valOf{n.id(m)}
			}
		}
	case *ssa.TypeAssert:
		if j == 0 && !types.IsInterface(i.AssertedType) {
			return n.scalar(inBox{n.id(i.AssertedType)})
		}
	case *ssa.Select:
		if j >= 2 {
			for _, s := range i.States {
				if s.Dir == types.RecvOnly {
					if j--; j == 1 {
						return n.scalar(sentOn{n.id(under(s.Chan.Type()).(*types.Chan).Elem())})
					}
				}
			}
		}
	case *ssa.Call:
		if b := builtin(&i.Call); b == "len" || b == "cap" {
			if m, ok := under(i.Call.Args[0].Type()).(*types.Map); ok {
				return keysOf{n.id(m)}
			}
			return nil
		} else if b == "" && n.g.coreCall(&i.Call) == "" {
			for _, f := range n.c.of(i).fns {
				if k := (result{f, j}); n.missing(k) {
					return n.root(k)
				}
			}
		}
	}
	return nil
}

func (n *needs) scalar(k any) any {
	if n.wide(n.kind(k)) {
		return nil
	}
	return k
}

// missing: k is forgotten, or would be if it were needed.
func (n *needs) missing(k any) bool {
	if k == nil {
		return false
	}
	k = n.root(k)
	return !n.places[k] && !n.res[k] && n.forgettable(k)
}

// vague is the forgotten place v is computed from, or nil; named: comparing v tells more about it.
func (n *needs) vague(v ssa.Value) (k any, named bool) {
	either := func(a, b ssa.Value) (any, bool) {
		if k, _ := n.vague(a); k != nil {
			return k, false
		}
		k, _ := n.vague(b)
		return k, false
	}
	switch i := v.(type) {
	case *ssa.BinOp:
		if i.Op != token.EQL && i.Op != token.NEQ {
			return either(i.X, i.Y)
		}
		x, a := n.vague(i.X)
		y, b := n.vague(i.Y)
		if x != nil && (!a || y != nil) {
			return x, false
		} else if y != nil && !b {
			return y, false
		}
		return nil, false
	case *ssa.ChangeType:
		return n.vague(i.X)
	case *ssa.Convert:
		return n.vague(i.X)
	case *ssa.Slice:
		k, _ := n.vague(i.X)
		return k, k != nil
	case *ssa.Extract:
		if _, sel := i.Tuple.(*ssa.Select); sel {
			return nil, false
		}
		if k := n.from(i.Tuple, i.Index); n.missing(k) {
			return n.root(k), true
		}
		return nil, false
	case *ssa.Call:
		if b := builtin(&i.Call); (b == "len" || b == "cap") && n.from(i, 0) == nil {
			k, _ := n.vague(i.Call.Args[0])
			return k, k != nil
		}
	}
	if k := n.from(v, 0); n.missing(k) {
		return n.root(k), true
	}
	return nil, false
}

// gone is the number of the forgotten place part j of v is read from, or 0.
func (n *needs) gone(v ssa.Value, j int) int {
	if k := n.from(v, j); k != nil {
		return n.forgot(k)
	}
	return 0
}
