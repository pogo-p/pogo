package gen

import (
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

// calls is who calls whom. More callees than there are make a bigger model, not another verdict.
type calls struct {
	g      *gen
	roots  []*ssa.Function
	all    []*ssa.Function
	in     map[*ssa.Function]bool
	taken  []*ssa.Function // those whose value is used
	isIn   map[*ssa.Function]bool
	boxed  []types.Type // the types of values in interfaces
	turns  typeutil.Map // the interface types that a type's values become ones of
	edges  int          // how many of those
	isBox  typeutil.Map
	to     map[ssa.CallInstruction]*callees
	called map[ask]bool
	asked  []ask // called, in order

	callers map[*ssa.Function][]ssa.CallInstruction // see many
	any     map[*ssa.Function]bool                  // runs any number of times
	ran     map[ssa.CallInstruction][]*ssa.Function // see runs
}

// ask is a method called on a value of the interface type of, which may have it from one embedded there.
type ask struct {
	m  *types.Func
	of types.Type
}

// callees are the functions a call may reach that are translated, and whether it may reach others.
type callees struct {
	fns     []*ssa.Function
	outside bool            // it may be one of a library's: any that isn't said by name, until fewer knows better
	handed  []*ssa.Function // what it gives a function outside to call
}

func (g *gen) findCalls(roots []*ssa.Function) *calls {
	c := &calls{g: g, roots: roots, in: map[*ssa.Function]bool{}, isIn: map[*ssa.Function]bool{}, to: map[ssa.CallInstruction]*callees{}, called: map[ask]bool{}}
	for _, f := range slices.Concat(roots, slices.SortedFunc(maps.Keys(g.extra), func(a, b *ssa.Function) int { return strings.Compare(a.String(), b.String()) })) {
		c.add(f)
	}
	done := 0
	for more := true; more; {
		for boxes, methods, edges := -1, -1, -1; done < len(c.all) || boxes != len(c.boxed) || methods != len(c.asked) || edges != c.edges; {
			for ; done < len(c.all); done++ {
				c.scan(c.all[done])
			}
			boxes, methods, edges = len(c.boxed), len(c.asked), c.edges
			for _, a := range c.asked {
				for _, f := range c.methods(a.m, a.of) {
					c.add(f)
				}
			}
		}
		clear(c.to)
		for _, f := range c.all {
			for i := range callsIn(f) {
				for _, to := range c.of(i).fns { // one left out here would count as doing nothing
					c.add(to)
				}
			}
		}
		more = done < len(c.all)
	}
	slices.SortStableFunc(c.boxed, func(a, b types.Type) int { return strings.Compare(a.String(), b.String()) })
	return c
}

// near are the sites main and the goroutines joined come to.
func (c *calls) near() map[site]bool { return c.sites(c.roots, c.g.isJoined) }

// sites are those the functions come to, and what is started at those that into is true for.
func (c *calls) sites(from []*ssa.Function, into func(site) bool) map[site]bool {
	out, in := map[site]bool{}, map[*ssa.Function]bool{}
	var visit func(f *ssa.Function)
	visit = func(f *ssa.Function) {
		if in[f] {
			return
		}
		in[f] = true
		for i := range callsIn(f) {
			if _, ok := i.(*ssa.Go); ok {
				out[site{i, nil}] = true
				if !into(site{i, nil}) {
					continue
				}
			}
			for _, h := range c.of(i).handed {
				out[site{i, h}] = true
				visit(h)
			}
			for _, f := range c.of(i).fns {
				visit(f)
			}
		}
	}
	for _, f := range from {
		visit(f)
	}
	return out
}

// once: main comes to s only once, if at all. past are the blocks on its way there, back to the last go statement: s isn't
// come to any more after those.
func (c *calls) once(s site) (past []*ssa.BasicBlock, ok bool) {
	started := false
	callers, handed := c.whoCalls()
	i := s.i
	for range len(c.all) {
		if s.f != nil || leadsTo(i.Block())[i.Block()] {
			return nil, false
		}
		if !started {
			past = append(past, i.Block())
		}
		f := i.Parent()
		if handed[f] {
			return nil, false
		}
		if slices.Contains(c.roots, f) && len(callers[f]) == 0 {
			return past, true
		}
		if len(callers[f]) != 1 {
			return nil, false
		}
		i = callers[f][0]
		if _, ok := i.(*ssa.Go); ok {
			started = true
		}
	}
	return nil, false
}

// whoCalls are the calls that may reach each function, and those handed to one outside.
func (c *calls) whoCalls() (callers map[*ssa.Function][]ssa.CallInstruction, handed map[*ssa.Function]bool) {
	callers, handed = map[*ssa.Function][]ssa.CallInstruction{}, map[*ssa.Function]bool{}
	for i, o := range c.to {
		for _, f := range o.fns {
			callers[f] = append(callers[f], i)
		}
		for _, f := range o.handed {
			handed[f] = true
		}
	}
	return callers, handed
}

// leadsTo are the blocks b comes after.
func leadsTo(b *ssa.BasicBlock) map[*ssa.BasicBlock]bool {
	in, todo := map[*ssa.BasicBlock]bool{}, slices.Clone(b.Preds)
	for len(todo) > 0 {
		s := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		if !in[s] {
			in[s] = true
			todo = append(todo, s.Preds...)
		}
	}
	return in
}

// isJoined: signal's goroutines are the system's, which all others can tell.
func (g *gen) isJoined(s site) bool { return g.joined[s] || s.i.Parent().Pkg == g.libs["signal"] }

func (c *calls) add(f *ssa.Function) {
	f = c.g.swap(f)
	if f != nil && !c.in[f] && c.g.hasBody(f) {
		c.in[f] = true
		c.all = append(c.all, f)
		for _, how := range []string{"slip", "await", "slow"} {
			c.add(c.g.variant(f, how))
		}
	}
}

func (c *calls) take(f *ssa.Function) {
	c.add(f)
	if f = c.g.swap(f); !c.isIn[f] {
		c.isIn[f] = true
		c.taken = append(c.taken, f)
	}
}

func (c *calls) scan(f *ssa.Function) {
	for ins := range instrs(f) {
		var static ssa.Value
		switch i := ins.(type) {
		case ssa.CallInstruction:
			if cc := i.Common(); cc.IsInvoke() {
				a := ask{cc.Method, cc.Value.Type()}
				if !c.called[a] {
					c.called[a] = true
					c.asked = append(c.asked, a)
				}
			} else {
				static = cc.Value
				if s := c.g.callee(cc); s != nil {
					c.add(s)
				}
			}
		case *ssa.MakeClosure:
			if direct(i) {
				static = i.Fn
			}
		case *ssa.MakeInterface:
			if t := i.X.Type(); c.isBox.At(t) == nil {
				c.isBox.Set(t, true)
				c.boxed = append(c.boxed, t)
			}
			c.become(i.X.Type(), i.Type())
		case *ssa.ChangeInterface:
			c.become(i.X.Type(), i.Type())
		case *ssa.TypeAssert:
			if types.IsInterface(i.AssertedType) {
				c.become(i.X.Type(), i.AssertedType)
			}
		}
		for _, o := range ins.Operands(nil) {
			if fn, ok := (*o).(*ssa.Function); ok && *o != static {
				c.take(fn)
			}
		}
	}
}

// become: values of type from are made ones of the interface type to.
func (c *calls) become(from, to types.Type) {
	ts, _ := c.turns.At(from).([]types.Type)
	if !types.Identical(from, to) && !slices.ContainsFunc(ts, func(t types.Type) bool { return types.Identical(t, to) }) {
		c.turns.Set(from, append(ts, to))
		c.edges++
	}
}

// reaches: a value of type t may come to be in a variable of the interface type to. The library may turn what is the
// program's into any other, but not what is its own.
func (c *calls) reaches(t, to types.Type) bool {
	var been typeutil.Map
	todo := []types.Type{t}
	for len(todo) > 0 {
		t := todo[0]
		if todo = todo[1:]; types.Identical(t, to) {
			return true
		}
		if been.Set(t, true) == nil {
			ts, _ := c.turns.At(t).([]types.Type)
			todo = append(todo, ts...)
		}
	}
	return false
}

// fromLib: t is a type of the library that lib has a version of, or a pointer to one.
func (g *gen) fromLib(t types.Type) bool {
	if p, ok := types.Unalias(t).(*types.Pointer); ok {
		t = p.Elem()
	}
	nt, ok := types.Unalias(t).(*types.Named)
	return ok && nt.Obj().Pkg() != nil && (strings.HasPrefix(nt.Obj().Pkg().Path(), libPath) || g.mapped(t) != t)
}

// meets: the program listens for connections and makes some.
func (c *calls) meets() bool {
	has := func(what string) bool {
		return slices.ContainsFunc(c.all, func(f *ssa.Function) bool {
			return home(f) != nil && home(f) == c.g.libs["net"] && strings.HasPrefix(f.Name(), what)
		})
	}
	return has("Listen") && has("Dial")
}

// methods are those that a call of m on a value of type of may reach.
func (c *calls) methods(m *types.Func, of types.Type) []*ssa.Function {
	it, ok := under(of).(*types.Interface)
	if !ok {
		return nil
	}
	var out []*ssa.Function
	for _, t := range c.boxed {
		if f := c.g.method(t, it, m); c.g.hasBody(f) && !slices.Contains(out, f) && (!c.g.fromLib(t) || c.reaches(t, of)) {
			out = append(out, f)
		}
	}
	return out
}

// method is t's m, if t has the methods of it.
func (g *gen) method(t types.Type, it *types.Interface, m *types.Func) *ssa.Function {
	t = g.mapped(t)
	if types.IsInterface(t) || !types.Implements(t, it) {
		return nil
	}
	return g.swap(g.prog.LookupMethod(t, m.Pkg(), m.Name()))
}

// direct: the closure is only called right where it is made.
func direct(m *ssa.MakeClosure) bool {
	return !slices.ContainsFunc(*m.Referrers(), func(r ssa.Instruction) bool {
		i, ok := r.(ssa.CallInstruction)
		return !ok || i.Common().Value != m || slices.Contains(i.Common().Args, ssa.Value(m))
	})
}

// funcs are the functions v may be.
func (c *calls) funcs(v ssa.Value) []*ssa.Function {
	switch x := v.(type) {
	case *ssa.Function:
		return []*ssa.Function{c.g.swap(x)}
	case *ssa.MakeClosure:
		return []*ssa.Function{x.Fn.(*ssa.Function)}
	case *ssa.ChangeType:
		return c.funcs(x.X)
	case *ssa.Const, *ssa.Builtin:
		return nil
	}
	sig, ok := v.Type().Underlying().(*types.Signature)
	if !ok {
		return nil
	}
	var out []*ssa.Function
	for _, f := range c.taken {
		s := f.Signature
		if s.Recv() != nil {
			s = types.NewSignatureType(nil, nil, nil, types.NewTuple(append([]*types.Var{s.Recv()}, slices.Collect(s.Params().Variables())...)...), s.Results(), s.Variadic())
		}
		if c.g.alike(s, sig) {
			out = append(out, f)
		}
	}
	return out
}

// alike: a value of one type may be one of the other: lib's own types stand for the library's, and its functions for those
// of any type.
func (g *gen) alike(a, b types.Type) bool {
	if a, b = g.mapped(types.Unalias(a)), g.mapped(types.Unalias(b)); types.Identical(a, b) || isParam(a) || isParam(b) {
		return true
	}
	switch x := a.(type) {
	case *types.Named:
		y, ok := b.(*types.Named)
		if !ok || x.Obj() != y.Obj() || x.TypeArgs().Len() != y.TypeArgs().Len() {
			return false
		}
		for i := range x.TypeArgs().Len() {
			if !g.alike(x.TypeArgs().At(i), y.TypeArgs().At(i)) {
				return false
			}
		}
		return true
	case *types.Signature:
		y, ok := b.(*types.Signature)
		return ok && x.Variadic() == y.Variadic() && g.alike(x.Params(), y.Params()) && g.alike(x.Results(), y.Results())
	case *types.Tuple:
		y, ok := b.(*types.Tuple)
		if !ok || x.Len() != y.Len() {
			return false
		}
		for i := range x.Len() {
			if !g.alike(x.At(i).Type(), y.At(i).Type()) {
				return false
			}
		}
		return true
	case *types.Pointer:
		y, ok := b.(*types.Pointer)
		return ok && g.alike(x.Elem(), y.Elem())
	case *types.Slice:
		y, ok := b.(*types.Slice)
		return ok && g.alike(x.Elem(), y.Elem())
	case *types.Array:
		y, ok := b.(*types.Array)
		return ok && x.Len() == y.Len() && g.alike(x.Elem(), y.Elem())
	case *types.Chan:
		y, ok := b.(*types.Chan)
		return ok && x.Dir() == y.Dir() && g.alike(x.Elem(), y.Elem())
	case *types.Map:
		y, ok := b.(*types.Map)
		return ok && g.alike(x.Key(), y.Key()) && g.alike(x.Elem(), y.Elem())
	}
	return false
}

func isParam(t types.Type) bool { _, ok := t.(*types.TypeParam); return ok }

func (c *calls) of(i ssa.CallInstruction) *callees {
	if o := c.to[i]; o != nil {
		return o
	}
	o := &callees{}
	c.to[i] = o
	cc := i.Common()
	switch s := c.g.callee(cc); {
	case cc.IsInvoke():
		o.fns, o.outside = c.methods(cc.Method, cc.Value.Type()), true
	case s != nil && isCore(s):
	case s != nil && c.g.hasBody(s):
		o.fns = []*ssa.Function{s}
	case s != nil:
		o.outside = true
	default:
		if _, ok := cc.Value.(*ssa.Builtin); !ok {
			o.outside = true
			for _, f := range c.funcs(cc.Value) {
				if c.g.hasBody(f) {
					o.fns = append(o.fns, f)
				}
			}
		}
	}
	if o.outside {
		for _, a := range cc.Args {
			o.handed = append(o.handed, c.handed(a)...)
		}
	}
	return o
}

// handed are the functions one outside can call that is given v.
func (c *calls) handed(v ssa.Value) []*ssa.Function {
	out := c.callable(v)
	for _, f := range out {
		c.add(f)
	}
	return out
}

// ownIn: a parameter or result of s is of a type the program declares, so no interface of the library has it.
func (g *gen) ownIn(s *types.Signature) bool {
	own := func(vs *types.Tuple) bool {
		for v := range vs.Variables() {
			t := types.Unalias(v.Type())
			if p, ok := t.(*types.Pointer); ok {
				t = types.Unalias(p.Elem())
			}
			if nt, ok := t.(*types.Named); ok && nt.Obj().Pkg() != nil && g.own[nt.Obj().Pkg().Path()] {
				return true
			}
		}
		return false
	}
	return own(s.Params()) || own(s.Results())
}

func (c *calls) callable(v ssa.Value) []*ssa.Function {
	var out []*ssa.Function
	switch x := v.(type) {
	case *ssa.ChangeInterface:
		return c.callable(x.X)
	case *ssa.MakeInterface:
		t := x.X.Type()
		if _, ok := t.Underlying().(*types.Signature); ok {
			out = c.funcs(x.X)
		}
		ms := c.g.prog.MethodSets.MethodSet(c.g.mapped(t))
		asks := x.Type().Underlying().(*types.Interface)
		for i := range ms.Len() {
			// of a type of its own it calls what it asks for; one of the program's may have more that it knows of
			m := ms.At(i).Obj()
			if at, _, _ := types.LookupFieldOrMethod(asks, false, m.Pkg(), m.Name()); m.Exported() && (at != nil || c.g.mapped(t) == t) && !c.g.ownIn(m.Type().(*types.Signature)) {
				out = append(out, c.g.swap(c.g.prog.MethodValue(ms.At(i))))
			}
		}
		out = union(out, c.g.enters[x]...)
	case *ssa.Slice:
		for _, v := range elems(x) {
			out = append(out, c.callable(v)...)
		}
	default:
		if _, ok := v.Type().Underlying().(*types.Signature); ok {
			out = c.funcs(v)
		}
	}
	return slices.DeleteFunc(out, func(f *ssa.Function) bool { return !c.g.hasBody(f) })
}
