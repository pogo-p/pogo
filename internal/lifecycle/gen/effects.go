package gen

import (
	"fmt"
	"go/constant"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// What instructions write to. Code outside writes what it could know of: plain data behind pointers, in lists and in maps,
// of a struct what it exports, and all of its own.

// A target is what a call outside may write through.
type target struct {
	v   ssa.Value
	how int
}

const (
	guessed = iota // pogo doesn't know what it holds then
	given          // it is given to be written: from outside
	moved          // the elements of a list are in another order
)

// writing is whether a function outside may write through what it is given, and how.
func writing(cc *ssa.CallCommon) (how int, may bool) {
	pkg, name := called(cc)
	is := func(p string) bool { return strings.HasPrefix(name, p) }
	switch {
	case slices.ContainsFunc([]string{"Scan", "Sscan", "Fscan", "Decode", "Unmarshal", "Read", "Get", "Select"}, is), pkg == "flag", pkg == "errors" && name == "As":
		return given, true
	case readers[pkg], cc.IsInvoke() && slices.ContainsFunc([]string{"Write", "Error", "String", "Close", "Print", "Log"}, is), strings.HasPrefix(pkg, "encoding/") && is("Marshal"):
		return 0, false
	}
	return guessed, true
}

// called is what a call names: the package, and the function or method.
func called(cc *ssa.CallCommon) (pkg, name string) {
	if cc.IsInvoke() {
		if p := cc.Method.Pkg(); p != nil {
			pkg = p.Path()
		}
		return pkg, cc.Method.Name()
	}
	if f := cc.StaticCallee(); f != nil && home(f) != nil {
		return home(f).Pkg.Path(), coreName(f)
	}
	return "", ""
}

// readers are packages whose functions only read what they are given, but for those writing knows by name.
var readers = map[string]bool{
	"fmt": true, "log": true, "log/slog": true, "strings": true, "bytes": true, "strconv": true, "errors": true, "time": true, "context": true, "os": true,
	"path": true, "path/filepath": true, "math": true, "unicode": true, "unicode/utf8": true, "html": true, "net/url": true, "regexp": true, "slices": true, "maps": true,
	"text/template": true, "html/template": true,
}

// targets are those of i.
func (n *needs) targets(i ssa.CallInstruction) (out []target) {
	cc := i.Common()
	how, may := writing(cc)
	if name := n.g.coreCall(cc); name != "" {
		switch name {
		case "Fill":
			if constant.BoolVal(cc.Args[1].(*ssa.Const).Value) {
				how = given
			}
		case "Swap":
			how = moved
		default:
			return nil
		}
		return []target{{unboxed(cc.Args[0]), how}}
	}
	if !may || !n.c.of(i).outside {
		return nil
	}
	var add func(v ssa.Value)
	add = func(v ssa.Value) {
		v = unboxed(v)
		for _, v := range elems(v) {
			add(v)
		}
		if s, ok := v.(*ssa.Slice); ok {
			if a, ok := s.X.(*ssa.Alloc); ok && a.Comment == "varargs" {
				return
			}
		}
		out = append(out, target{v, how})
	}
	for _, a := range cc.Args {
		add(a)
	}
	return out
}

// written are those with something in the model.
func (n *needs) written(i ssa.CallInstruction) []target {
	return slices.DeleteFunc(n.targets(i), func(t target) bool {
		in, ok := n.holed[t]
		if !ok {
			n.holes(t.v.Type(), t.how, n.key(t.v), func(k any) { in = append(in, k) })
			n.holed[t] = in
		}
		return !slices.ContainsFunc(in, n.has)
	})
}

// hits: some of the holes in what a t points to are in the model.
func (n *needs) hits(t types.Type, how int) (some bool) {
	n.holes(t, how, nil, func(k any) { some = some || n.has(k) })
	return some
}

// reach makes what the way to those places goes through needed.
func (n *needs) reach(t target) {
	n.val(t.v)
	k := n.key(t.v)
	if s, ok := under(t.v.Type()).(*types.Slice); ok && isAny(s.Elem()) {
		k = elemOf{n.id(s.Elem())}
		n.place(k)
	} else if !isAny(t.v.Type()) {
		return
	}
	for _, b := range n.held(k) {
		if n.hits(b, t.how) {
			n.hold(inBox{n.id(b)})
		}
	}
}

// held are the types of what may be in the interface at k. Of what is from outside nothing is the program's.
func (n *needs) held(k any) []types.Type {
	if n.into == nil {
		n.into, n.heldAt = map[any][]any{}, map[any][]types.Type{}
		for _, w := range n.ways(types.IsInterface, func(ssa.CallInstruction) bool { return false }) {
			n.into[w.to] = append(n.into[w.to], w.from)
		}
	}
	k = n.root(k)
	if ts, ok := n.heldAt[k]; ok {
		return ts
	}
	seen, todo, ts := map[any]bool{k: true}, []any{k}, []types.Type(nil)
	for ; len(todo) > 0; todo = todo[1:] {
		if m, ok := todo[0].(*ssa.MakeInterface); ok && !slices.ContainsFunc(ts, func(t types.Type) bool { return types.Identical(t, m.X.Type()) }) {
			ts = append(ts, m.X.Type())
		}
		for _, f := range n.into[todo[0]] {
			if !seen[f] {
				seen[f], todo = true, append(todo, f)
			}
		}
	}
	n.heldAt[k] = ts
	return ts
}

func unboxed(v ssa.Value) ssa.Value {
	if m, ok := v.(*ssa.MakeInterface); ok {
		return m.X
	}
	return v
}

// holes are the places code outside may write at through a value of type t at k.
func (n *needs) holes(t types.Type, how int, k any, do func(any)) {
	n.holesIn(t, how, k, do, map[int]bool{})
}

func (n *needs) holesIn(t types.Type, how int, k any, do func(any), seen map[int]bool) {
	id := n.id(t)
	if seen[id] {
		return
	}
	seen[id] = true
	in := func(t types.Type, k any) {
		if n.wide(t) {
			n.open(t, nil, func(k any, _ int) { do(k) })
		} else if how == given || n.isPlain(t) {
			do(k)
		}
	}
	if how == moved {
		switch u := under(t).(type) {
		case *types.Interface:
			for _, b := range n.held(k) {
				n.holesIn(b, how, nil, do, seen)
			}
		case *types.Slice:
			for k := range n.placesOf(u.Elem(), elemOf{n.id(u.Elem())}) {
				do(k)
			}
		}
		return
	}
	if n.lib(t) {
		return
	}
	switch u := under(t).(type) {
	case *types.Pointer:
		in(u.Elem(), at{n.id(u.Elem())})
	case *types.Slice:
		if isAny(u.Elem()) {
			n.holesIn(u.Elem(), how, elemOf{n.id(u.Elem())}, do, seen)
		} else {
			in(u.Elem(), elemOf{n.id(u.Elem())})
		}
	case *types.Map:
		if n.isPlain(u.Key()) {
			do(keysOf{n.id(u)})
			in(u.Elem(), valOf{n.id(u)})
		}
	case *types.Interface:
		if !u.Empty() {
			return // it can only call its methods
		}
		for _, b := range n.held(k) {
			n.holesIn(b, how, nil, do, seen)
		}
	}
}

func isAny(t types.Type) bool { i, ok := under(t).(*types.Interface); return ok && i.Empty() }

// lib: t is a type of a short version, or stands for one, or points to one.
func (n *needs) lib(t types.Type) bool {
	nt, ok := types.Unalias(deref(t)).(*types.Named)
	return n.g.mapped(t) != t || ok && nt.Obj().Pkg() != nil && strings.HasPrefix(nt.Obj().Pkg().Path(), libPath)
}

func (n *needs) isPlain(t types.Type) bool { return n.plain(t, map[types.Type]bool{}) }

// open goes over the holes in a struct or array of type t, and where in it they are, if size is there to tell.
func (n *needs) open(t types.Type, size func(types.Type) int, do func(k any, at int)) {
	at := 0
	var in func(t types.Type, do func(any, int))
	in = func(t types.Type, do func(any, int)) {
		part := func(t types.Type, k any, do func(any, int)) {
			if n.wide(t) {
				in(t, do)
			} else if do(k, at); n.has(k) {
				at++
			}
		}
		if n.lib(t) {
			if size != nil {
				at += size(t)
			}
			return
		}
		nt, _ := types.Unalias(t).(*types.Named)
		theirs := nt != nil && nt.Obj().Pkg() != nil && !n.g.own[nt.Obj().Pkg().Path()]
		switch u := under(t).(type) {
		case *types.Struct:
			for i := range u.NumFields() {
				f, do := u.Field(i), do
				if !f.Exported() && !f.Embedded() || !theirs && !n.wide(f.Type()) && !n.isPlain(f.Type()) {
					do = func(any, int) {}
				}
				part(f.Type(), fieldOf{n.id(u), i}, do)
			}
		case *types.Array:
			if !n.wide(u.Elem()) && !n.isPlain(u.Elem()) {
				do = func(any, int) {}
			}
			l := u.Len()
			if size == nil {
				l = min(l, 1)
			}
			for range min(l, longest) {
				part(u.Elem(), elemOf{n.id(u.Elem())}, do)
			}
		}
	}
	in(t, do)
}

// shape says what is written through a value of type t: how it is reached (1: a pointer, 2: a list, 3: a map, 4: a list of
// interfaces, 5: too long an array), how large each is, and which parts of it.
func (g *gen) shape(t types.Type) (how, n int, at []int) {
	of := types.Type(nil)
	switch u := under(t).(type) {
	case *types.Pointer:
		how, of = 1, u.Elem()
	case *types.Slice:
		if isAny(u.Elem()) {
			return 4, g.elemSize(u.Elem()), nil
		}
		if !g.n.hits(t, given) {
			return 2, g.elemSize(u.Elem()), nil
		}
		how, of = 2, u.Elem()
	case *types.Map:
		how = 3
	}
	if how == 0 || !g.n.hits(t, given) {
		return 0, 0, nil
	}
	if how == 3 {
		return how, 0, nil
	}
	if !g.n.wide(of) {
		return how, 1, []int{0}
	}
	if a, ok := under(of).(*types.Array); ok && a.Len() > longest {
		return 5, 0, nil
	}
	g.n.open(of, g.size, func(k any, i int) {
		if g.n.has(k) {
			at = append(at, i)
		}
	})
	return how, g.size(of), at
}

const longest = 64 // of the arrays whose parts are told one by one

// shapes is the function of the model that says it.
func (g *gen) shapes(p func(string, ...any)) {
	p("  fun shape(t: int): tShape {\n    var s: tShape;")
	for i, t := range g.types {
		if how, n, at := g.shape(t); how > 0 {
			var parts strings.Builder
			for j, o := range at {
				fmt.Fprintf(&parts, " s.at += (%d, %d);", j, o)
			}
			p("    if (t == %d) { s.how = %d; s.n = %d; s.plain = %v;%s }", i+1, how, n, how > 2 || g.n.hits(t, guessed), parts.String())
		}
	}
	p("    return s;\n  }")
}

// writes are the places ins writes to, and through what.
func (n *needs) writes(ins ssa.Instruction, do func(k any, on ssa.Value)) {
	all := func(t types.Type, k any, on ssa.Value) {
		for k := range n.placesOf(t, k) {
			do(k, on)
		}
	}
	switch i := ins.(type) {
	case *ssa.Store:
		all(i.Val.Type(), n.pointsTo(i.Addr), i.Addr)
	case *ssa.MapUpdate:
		do(n.sames.dict(i.Map), i.Map)
	case ssa.CallInstruction:
		a := i.Common().Args
		switch builtin(i.Common()) {
		case "delete", "clear", "copy":
			if s, ok := under(a[0].Type()).(*types.Slice); ok {
				all(s.Elem(), elemOf{n.id(s.Elem())}, a[0])
			} else if k := n.sames.dict(a[0]); k != nil {
				do(k, a[0])
			}
		case "":
			for _, t := range n.targets(i) {
				n.holes(t.v.Type(), t.how, n.key(t.v), func(k any) { do(k, t.v) })
			}
		}
	}
}
