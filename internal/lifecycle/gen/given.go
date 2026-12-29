package gen

import (
	"cmp"
	"go/types"
	"iter"
	"maps"
	"math/bits"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// What the library is given to call, a function or an object with methods, may reach it inside its own things: an option,
// a list, a logger. It may call that any time from then on, and each later call of what holds it may call it and wait.

// A gift is a function the library may call, by the closure, the interface or the plain function it was given.
type gift struct {
	f    *ssa.Function
	from ssa.Value
}

type gifts struct {
	new set // in what the call is given, unseen by the library
	old set // the library has them
}

// set is a set of gifts, by their numbers in needs.all.
type set []uint64

func (s *set) put(i int) {
	for len(*s) <= i/64 {
		*s = append(*s, 0)
	}
	(*s)[i/64] |= 1 << (i % 64)
}

func (s *set) add(more set) (grew bool) {
	for len(*s) < len(more) {
		*s = append(*s, 0)
	}
	for i, w := range more {
		grew = grew || w&^(*s)[i] != 0
		(*s)[i] |= w
	}
	return grew
}

// but is s without what is in others.
func (s set) but(others ...set) set {
	out := slices.Clone(s)
	for _, o := range others {
		for i := range min(len(out), len(o)) {
			out[i] &^= o[i]
		}
	}
	return out
}

// and is what s has of o.
func (s set) and(o set) set {
	out := slices.Clone(s[:min(len(s), len(o))])
	for i := range out {
		out[i] &= o[i]
	}
	return out
}

func (s set) empty() bool { return !slices.ContainsFunc(s, func(w uint64) bool { return w != 0 }) }

// meets: they have one in common.
func (s set) meets(o set) bool {
	for i := range min(len(s), len(o)) {
		if s[i]&o[i] != 0 {
			return true
		}
	}
	return false
}

// each are the gifts in s, by name.
func (n *needs) each(s set) iter.Seq[gift] {
	return func(yield func(gift) bool) {
		for i, w := range s {
			for ; w != 0; w &= w - 1 {
				if !yield(n.all[i*64+bits.TrailingZeros64(w)]) {
					return
				}
			}
		}
	}
}

// found is what findGifts finds, the same for every model of the program.
type found struct {
	gifts map[ssa.CallInstruction]*gifts
	made  map[ssa.Value][]gift  // what is given of a value
	all   []gift                // by number
	of    map[*ssa.Function]set // those of each function
}

// passing is a call outside: what the library has in from, and what the call gives it, it may have in to from then on.
type passing struct {
	i         ssa.CallInstruction
	from, to  []any
	looks     int    // of from: what it is given, the rest only the library knows
	stays     []gift // given as what they are
	new       []gift
	gives     set // stays and new
	not       set // handed by the call itself
	scheduled bool
}

// findGifts finds them for each call outside. False if some are functions that nothing else calls: they are to be reached too.
func (n *needs) findGifts() bool {
	one := groups{}
	root := func(k any) any { return one.root(n.root(k)) }
	same := func(a, b any) {
		if a, b = root(a), root(b); a != (at{0}) && b != (at{0}) {
			one.join(a, b)
		}
	}
	ways := n.ways(n.holds1, func(ssa.CallInstruction) bool { return false })
	for _, w := range ways {
		same(w.to, w.from)
	}
	made := map[ssa.Value][]gift{}
	var calls []ssa.CallInstruction
	var boxes []*ssa.MakeInterface   // with something of the library in them
	var stores []*ssa.Store          // to its variables
	theirs := map[any]*ssa.Package{} // the library's functions and variables named here
	for _, f := range n.c.all {
		for ins := range instrs(f) {
			switch i := ins.(type) {
			case *ssa.MakeInterface:
				for _, h := range n.c.callable(i) {
					made[i] = append(made[i], gift{h, i})
				}
				if n.holds1(i.X.Type()) {
					same(i, n.key(i.X))
					boxes = append(boxes, i)
				}
			case *ssa.ChangeInterface:
				if n.holds1(i.X.Type()) {
					same(i, n.key(i.X))
				}
			case *ssa.FieldAddr: // what is in a library's object may have what that has
				if n.theirs(deref(i.X.Type())) && n.holds1(i.Type()) {
					same(i, n.key(i.X))
					same(n.pointsTo(i), n.key(i.X))
				}
			case *ssa.Field:
				if n.theirs(i.X.Type()) && n.holds1(i.Type()) {
					same(i, n.key(i.X))
				}
			case *ssa.Store:
				if g, ok := i.Addr.(*ssa.Global); ok && n.g.theirVar(g) {
					stores = append(stores, i)
				}
			case *ssa.MakeClosure:
				if h := i.Fn.(*ssa.Function); n.g.hasBody(h) {
					made[i] = []gift{{h, i}}
				}
			case ssa.CallInstruction:
				if n.c.of(i).outside && !makes(i.Common()) {
					calls = append(calls, i)
				}
			}
			for _, o := range ins.Operands(nil) {
				switch v := (*o).(type) {
				case *ssa.Function:
					if s := n.g.swap(v); n.g.hasBody(s) {
						made[v] = []gift{{s, v}}
					} else if home(v) != nil {
						theirs[v] = home(v)
					}
				case *ssa.Global:
					if n.g.theirVar(v) {
						theirs[v] = v.Pkg
					}
				}
			}
		}
	}
	homes := map[any][]*ssa.Package{} // whose functions a value may be
	for k, p := range theirs {
		homes[root(k)] = union(homes[root(k)], p)
	}
	var ps []*passing
	number := map[gift]int{}
	count := func(gs []gift) {
		for _, g := range gs {
			number[g] = 0
		}
	}
	for _, i := range calls {
		ps = append(ps, n.passing(i, root, made, homes))
		count(ps[len(ps)-1].stays)
	}
	for _, gs := range made {
		count(gs)
	}
	n.all = slices.SortedFunc(maps.Keys(number), byName)
	n.of, n.gifts, n.made = map[*ssa.Function]set{}, map[ssa.CallInstruction]*gifts{}, map[ssa.Value][]gift{}
	for i, g := range n.all {
		number[g] = i
		s := n.of[g.f]
		s.put(i)
		n.of[g.f] = s
	}
	setOf := func(gs []gift) (s set) {
		for _, g := range gs {
			s.put(number[g])
		}
		return s
	}
	put := func(in map[any]set, k any, s set) bool {
		h := in[k]
		grew := h.add(s)
		in[k] = h
		return grew
	}
	holds := map[any]set{}
	for v, gs := range made {
		put(holds, root(v), setOf(gs))
	}
	n.fewer(root, holds, ways)
	ps = slices.DeleteFunc(ps, func(p *passing) bool { return !n.c.of(p.i).outside })
	had := map[any]set{} // what the library has seen
	for _, b := range boxes {
		n.within(b.X.Type(), 0, func(k any) { put(had, root(b), holds[root(k)]) })
	}
	for _, s := range stores {
		put(had, s.Addr.(*ssa.Global).Pkg, setOf(made[s.Val]))
		put(had, s.Addr.(*ssa.Global).Pkg, holds[root(n.key(s.Val))])
	}
	reads := map[any][]*passing{}
	for _, p := range ps {
		for _, f := range n.c.of(p.i).handed {
			p.not.add(n.of[f])
		}
		x := &gifts{new: setOf(p.new)}
		for j, k := range p.from {
			if j < p.looks {
				x.new.add(holds[k].but(p.not))
			}
			reads[k] = append(reads[k], p)
		}
		n.gifts[p.i] = x
		p.gives, p.scheduled = setOf(p.stays), true
		p.gives.add(x.new)
	}
	for todo := ps; len(todo) > 0; {
		p := todo[0]
		todo, p.scheduled = todo[1:], false
		x := n.gifts[p.i]
		for _, k := range p.from {
			x.old.add(had[k].but(p.not, x.new))
		}
		has := slices.Clone(p.gives)
		has.add(x.old)
		if has.empty() {
			continue
		}
		for _, k := range p.to {
			if !put(had, k, has) {
				continue
			}
			for _, r := range reads[k] {
				if !r.scheduled {
					r.scheduled = true
					todo = append(todo, r)
				}
			}
		}
	}
	var used set
	for _, p := range ps {
		o, x := n.c.of(p.i), n.gifts[p.i]
		for g := range n.each(x.new.but(p.not)) {
			if i := len(o.handed); i == 0 || o.handed[i-1] != g.f { // those of one function follow each other
				o.handed = append(o.handed, g.f)
			}
		}
		used.add(x.new)
		used.add(x.old)
	}
	known := true
	for g := range n.each(used) {
		if !n.c.in[g.f] {
			n.g.extra[g.f], known = true, false
		}
		n.made[g.from] = append(n.made[g.from], g)
	}
	return known
}

// passing is what the call outside i gives, and where the library may have it from and keep it.
func (n *needs) passing(i ssa.CallInstruction, root func(any) any, made map[ssa.Value][]gift, homes map[any][]*ssa.Package) *passing {
	p, cc := &passing{i: i}, i.Common()
	look := func(k any) { p.from = union(p.from, root(k)) }
	holds := func(a ssa.Value) bool { // nil doesn't, and all of them have one key
		_, none := a.(*ssa.Const)
		return !none && n.holds1(a.Type())
	}
	for j, a := range cc.Args {
		for _, v := range elems(a) {
			p.new = append(p.new, made[v]...)
		}
		if holds(a) {
			look(n.key(a))
			n.within(a.Type(), 0, look)
		}
		if j < len(cc.Args)-1 || !printed(a.Type()) || !cc.Signature().Variadic() {
			for _, h := range n.c.callable(a) {
				p.stays = append(p.stays, gift{h, a})
			}
		}
	}
	p.looks = len(p.from)
	results := cc.Signature().Results()
	if v := i.Value(); v != nil {
		for j := range results.Len() {
			if n.holds1(results.At(j).Type()) {
				if k := any(part{v, j}); results.Len() > 1 {
					p.to = append(p.to, root(k))
				} else {
					p.to = append(p.to, root(v))
				}
			}
		}
	}
	f, returned := cc.StaticCallee(), len(p.to) > 0
	for _, a := range cc.Args {
		if _, list := a.(*ssa.Slice); !list && len(made[a]) == 0 && holds(a) {
			p.to = append(p.to, root(n.key(a)))
		}
	}
	if f == nil && n.holds1(cc.Value.Type()) {
		p.from = append(p.from, root(n.key(cc.Value)))
	}
	var pkgs []*ssa.Package // whose functions it calls, or whose variables it is given
	for _, k := range p.from {
		pkgs = union(pkgs, homes[k]...)
	}
	if f != nil && f.Signature.Recv() == nil && home(f) != nil {
		pkgs = union(pkgs, home(f))
	}
	for _, q := range pkgs {
		p.from = append(p.from, q)
		if !returned { // and else that is where it goes
			p.to = append(p.to, q)
		}
	}
	return p
}

// printed: a list of anything at all is only looked at, it doesn't stay with who is given it.
func printed(t types.Type) bool {
	s, ok := t.(*types.Slice)
	if !ok {
		return false
	}
	i, ok := s.Elem().Underlying().(*types.Interface)
	return ok && i.Empty()
}

// fewer finds which calls of a value may be of a library's function, or of an object's method that isn't translated. Of the others it
// keeps only the functions that come to them.
func (n *needs) fewer(root func(any) any, held map[any]set, ways []way) {
	strange := map[any]bool{} // may hold what a library made
	outside := func(k any, t types.Type) {
		if n.holds1(t) {
			strange[root(k)] = true
			n.within(t, 0, func(k any) { strange[root(k)] = true })
		}
	}
	params := func(fs []*ssa.Function) {
		for _, f := range fs {
			for _, p := range f.Params {
				outside(p, p.Type())
			}
		}
	}
	params(n.c.roots)
	n.shared(func(_ types.Type, k any, t types.Type) { outside(k, t) })
	fed := map[any]bool{}
	for _, w := range ways {
		fed[w.to] = true
	}
	seen := map[any]bool{}
	var unfed func(k any)
	unfed = func(k any) { // nobody knows where it comes from
		if fed[k] || seen[k] {
			return
		}
		seen[k] = true
		if c, ok := k.(*ssa.Call); ok && builtin(&c.Call) == "append" {
			for _, a := range c.Call.Args {
				unfed(n.root(n.key(a)))
			}
			return
		}
		switch v := k.(type) {
		case *ssa.Const, *ssa.Function, *ssa.MakeClosure, *ssa.MakeInterface, *ssa.MakeSlice, *ssa.MakeMap, *ssa.Alloc:
		case *ssa.Slice:
			unfed(n.root(n.key(v.X)))
		case part, at:
			strange[root(k)] = true
		case ssa.Value:
			strange[root(k)] = true
			outside(k, v.Type())
		}
	}
	for _, w := range ways {
		unfed(w.from)
	}
	for _, f := range n.c.all {
		for ins := range instrs(f) {
			if i, ok := ins.(*ssa.MakeInterface); ok {
				if x := n.g.mapped(i.X.Type()); n.theirs(x) || n.theirs(deref(x)) {
					strange[root(i)] = true
				}
			}
			for _, o := range ins.Operands(nil) {
				if f, ok := (*o).(*ssa.Function); ok && !n.g.hasBody(n.g.swap(f)) {
					strange[root(f)] = true
				}
			}
		}
	}
	left := map[ssa.CallInstruction]*callees{} // of a value, and as far as is known of none of a library's
	brings := func(i ssa.CallInstruction, o *callees) {
		params(o.handed)
		if v := i.Value(); v != nil {
			outside(v, v.Type())
			for j := range i.Common().Signature().Results().Len() {
				outside(part{v, j}, i.Common().Signature().Results().At(j).Type())
			}
		}
	}
	for i, o := range n.c.to {
		switch cc := i.Common(); {
		case builtin(cc) != "" || !o.outside:
		case cc.StaticCallee() != nil:
			brings(i, o)
		default:
			unfed(n.root(n.key(cc.Value)))
			left[i] = o
		}
	}
	for more := true; more; {
		more = false
		for i, o := range left {
			if cc := i.Common(); strange[root(n.key(cc.Value))] && (!cc.IsInvoke() || cc.Method.Exported()) {
				brings(i, o)
				delete(left, i)
				more = true
			}
		}
	}
	for i, o := range left {
		if o.outside, o.handed = false, nil; !i.Common().IsInvoke() {
			o.fns = slices.DeleteFunc(o.fns, func(f *ssa.Function) bool { return !held[root(n.key(i.Common().Value))].meets(n.of[f]) })
		}
	}
}

// shared are the places that a library may write too: the fields of its structs, of type of, and its variables.
func (n *needs) shared(do func(of types.Type, k any, t types.Type)) {
	theirs := func(p *types.Package) bool { return p != nil && !n.g.translated(p) }
	field := func(of types.Type, i int) {
		if nt, ok := types.Unalias(of).(*types.Named); ok && theirs(nt.Obj().Pkg()) {
			if t, k := n.field(of, i); k != nil {
				do(of, k, t)
			}
		}
	}
	for _, f := range n.c.all {
		for ins := range instrs(f) {
			switch i := ins.(type) {
			case *ssa.FieldAddr:
				field(deref(i.X.Type()), i.Field)
			case *ssa.Field:
				field(i.X.Type(), i.Field)
			}
			for _, o := range ins.Operands(nil) {
				if g, ok := (*o).(*ssa.Global); ok && theirs(g.Pkg.Pkg) {
					do(nil, n.pointsTo(g), deref(g.Type()))
				}
			}
		}
	}
}

func byName(a, b gift) int {
	in := func(v ssa.Value) string {
		if f := v.Parent(); f != nil {
			return f.String()
		}
		return ""
	}
	return cmp.Or(strings.Compare(a.f.String(), b.f.String()), int(a.from.Pos()-b.from.Pos()), strings.Compare(a.from.Name(), b.from.Name()), strings.Compare(in(a.from), in(b.from)))
}

// within are the places in what is of the library's type t.
func (n *needs) within(t types.Type, deep int, do func(any)) {
	if deep > 4 || !n.holds1(t) {
		return
	}
	t = n.g.mapped(t)
	switch u := under(t).(type) {
	case *types.Pointer:
		n.within(u.Elem(), deep+1, do)
	case *types.Struct:
		for i := range u.NumFields() {
			if ft, k := n.field(t, i); k != nil && n.holds1(ft) {
				do(k)
				n.within(ft, deep+1, do)
			}
		}
	case *types.Slice:
		do(elemOf{n.id(u.Elem())})
		n.within(u.Elem(), deep+1, do)
	case *types.Array:
		do(elemOf{n.id(u.Elem())})
		n.within(u.Elem(), deep+1, do)
	case *types.Map:
		do(valOf{n.id(u)})
		n.within(u.Elem(), deep+1, do)
	}
}

// holds1: what is of type t may hold something the library can call without reflection.
func (n *needs) holds1(t types.Type) bool {
	if b, ok := n.holding.At(t).(bool); ok {
		return b
	}
	n.holding.Set(t, false) // one that holds itself
	b := n.holdsAny(t)
	n.holding.Set(t, b)
	return b
}

func (n *needs) holdsAny(t types.Type) bool {
	if _, fn := types.Unalias(t).Underlying().(*types.Signature); fn {
		return true
	}
	if isContext(t) || types.Identical(t, types.Universe.Lookup("error").Type()) {
		return false
	}
	t = n.g.mapped(t)
	short := false // what isn't exported is for its own methods
	nt, named := types.Unalias(t).(*types.Named)
	if named && !types.IsInterface(t) {
		p := nt.Obj().Pkg()
		if p == nil || n.g.own[p.Path()] {
			return false
		}
		short = strings.HasPrefix(p.Path(), libPath)
	}
	switch u := under(t).(type) {
	case *types.Interface:
		return true
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	case interface{ Elem() types.Type }: // a pointer, list, array, channel or map
		return n.holds1(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if named && (!short || f.Exported()) && n.holds1(f.Type()) {
				return true
			}
		}
	}
	return false
}

// given are the functions a call outside may call now, by what they are.
func (n *needs) given(i ssa.CallInstruction) []gift { return n.givenIn(i, n.awake) }

// givenAs are those of f.
func (n *needs) givenAs(i ssa.CallInstruction, f *ssa.Function) []gift {
	return n.givenIn(i, n.awake.and(n.of[f]))
}

func (n *needs) givenIn(i ssa.CallInstruction, s set) (gs []gift) {
	if x := n.gifts[i]; x != nil {
		gs = slices.AppendSeq(gs, n.each(x.new.and(s)))
		gs = slices.AppendSeq(gs, n.each(x.old.and(s)))
	}
	return gs
}

// mayRun are the functions of the program that i may call before it returns.
func (n *needs) mayRun(i ssa.CallInstruction) []*ssa.Function {
	return slices.Concat(n.c.of(i).fns, n.canCall(i))
}

// canCall are those that the library called has then: given there, or before.
func (n *needs) canCall(i ssa.CallInstruction) []*ssa.Function {
	fs := slices.Clone(n.c.of(i).handed)
	if x := n.gifts[i]; x != nil {
		for g := range n.each(x.old) {
			fs = append(fs, g.f)
		}
	}
	return fs
}

// givenOf are those that ins makes what the library is given of.
func (n *needs) givenOf(ins ssa.Instruction) (gs []gift) {
	if v, ok := ins.(ssa.Value); ok {
		for _, g := range n.made[v] {
			if n.alive[g.f] {
				gs = append(gs, g)
			}
		}
	}
	return gs
}

// elems are what is in the list a, made for one call.
func elems(a ssa.Value) (vs []ssa.Value) {
	s, ok := a.(*ssa.Slice)
	if !ok {
		return nil
	}
	list, ok := s.X.(*ssa.Alloc)
	if !ok {
		return nil
	}
	for _, r := range *list.Referrers() {
		if at, ok := r.(*ssa.IndexAddr); ok {
			for _, r := range *at.Referrers() {
				if st, ok := r.(*ssa.Store); ok && st.Addr == at {
					vs = append(vs, st.Val)
				}
			}
		}
	}
	return vs
}

// listed: a is in a list made only for the call of a function outside.
func (n *needs) listed(a ssa.Value) (given bool) {
	at, ok := a.(*ssa.IndexAddr)
	if !ok {
		return false
	}
	list, ok := at.X.(*ssa.Alloc)
	if !ok {
		return false
	}
	for _, r := range *list.Referrers() {
		switch r := r.(type) {
		case *ssa.IndexAddr, *ssa.DebugRef:
		case *ssa.Slice:
			given = true
			for _, u := range *r.Referrers() {
				if i, ok := u.(ssa.CallInstruction); !ok || builtin(i.Common()) != "" || len(n.c.of(i).fns) > 0 {
					return false
				}
			}
		default:
			return false
		}
	}
	return given
}

// groups are keys that are the same thing.
type groups map[any]any

func (g groups) root(k any) any {
	if u, ok := g[k]; ok {
		g[k] = g.root(u)
		return g[k]
	}
	return k
}

func (g groups) join(a, b any) {
	if a, b = g.root(a), g.root(b); a != b {
		g[a] = b
	}
}
