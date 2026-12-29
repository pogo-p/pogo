package gen

import (
	"go/token"
	"go/types"
	"iter"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// What a branch asks may be the same each time round: then it goes the same way for ever. sames marks such branches; what may
// change is taken to go either way in the end.
type sames struct {
	n      *needs
	writes map[any][]ssa.Instruction // to a place, by its root
	others map[*ssa.Function]bool    // run beside main
}

// here is where a value is asked for again and again: a loop, or all of a function if in is nil.
type here struct {
	f    *ssa.Function
	in   map[*ssa.BasicBlock]bool
	runs map[*ssa.Function]bool    // called from there
	news func(*ssa.Parameter) bool // whether it is given something else each round; nil: none is
}

// anywhere: what is written at all may change.
func (h *here) anywhere() bool { return h.in == nil }

func (n *needs) findSames() {
	s := &sames{n: n, writes: map[any][]ssa.Instruction{}, others: map[*ssa.Function]bool{}}
	n.sames = s
	for _, f := range n.c.all {
		for ins := range instrs(f) {
			n.writes(ins, func(k any, _ ssa.Value) {
				k = n.root(k)
				s.writes[k] = append(s.writes[k], ins)
			})
			for k := range n.stirs(ins) {
				s.writes[k] = append(s.writes[k], ins)
			}
			if i, ok := ins.(ssa.CallInstruction); ok {
				o := n.c.of(i)
				fs := o.handed
				if _, ok := i.(*ssa.Go); ok {
					fs = slices.Concat(fs, o.fns)
				}
				for _, f := range fs {
					s.reach(f, s.others)
				}
			}
		}
	}
	for _, f := range n.c.all {
		fl := n.flow[f]
		for _, b := range f.Blocks {
			if len(b.Succs) != 2 || fl.still[b.Index] {
				continue
			}
			var in map[*ssa.BasicBlock]bool
			for _, r := range fl.rounds {
				if r.in[b] && (in == nil || len(r.in) < len(in)) {
					in = r.in
				}
			}
			v, h := cond(b), s.here(f, in)
			is, ok := s.inTheEnd(v, h)
			if ok && in[b.Succs[0]] != in[b.Succs[1]] && is == in[b.Succs[0]] || s.same(v, h, map[ssa.Value]bool{}) {
				s.steady(b, map[ssa.Instruction]bool{})
			}
		}
		s.findSpins(f)
	}
}

// steady marks what the end of b, that goes the same way each time, is computed from, also in the program's functions called
// for it.
func (s *sames) steady(b *ssa.BasicBlock, seen map[ssa.Instruction]bool) {
	fl := s.n.flow[b.Parent()]
	fl.still[b.Index] = len(b.Succs) == 2
	var mark func(i ssa.Instruction)
	mark = func(i ssa.Instruction) {
		if seen[i] {
			return
		}
		seen[i] = true
		if v, ok := i.(ssa.Value); ok {
			fl.steady[v] = true
		}
		if c, ok := i.(*ssa.Call); ok {
			for _, f := range s.n.c.of(c).fns {
				if !isLib(f) { // those are called for much else
					for _, b := range f.Blocks {
						s.steady(b, seen)
					}
				}
			}
		}
		for _, o := range i.Operands(nil) {
			if x, ok := (*o).(ssa.Instruction); ok {
				mark(x)
			}
		}
	}
	mark(b.Instrs[len(b.Instrs)-1])
}

func (s *sames) here(f *ssa.Function, in map[*ssa.BasicBlock]bool) *here {
	h := &here{f: f, in: in, runs: map[*ssa.Function]bool{}}
	for b := range in {
		for _, ins := range b.Instrs {
			if i, ok := ins.(ssa.CallInstruction); ok {
				for _, f := range s.n.c.of(i).fns {
					s.reach(f, h.runs)
				}
			}
		}
	}
	return h
}

func (s *sames) reach(f *ssa.Function, to map[*ssa.Function]bool) {
	if to[f] {
		return
	}
	to[f] = true
	for i := range callsIn(f) {
		for _, g := range s.n.c.of(i).fns {
			s.reach(g, to)
		}
	}
}

// writtenBy names the places that what i calls writes to.
func (s *sames) writtenBy(i ssa.CallInstruction) []string {
	in := map[*ssa.Function]bool{}
	s.n.c.each(i, func(f *ssa.Function) { s.reach(f, in) })
	var out []string
	for k, ws := range s.writes {
		if slices.ContainsFunc(ws, func(w ssa.Instruction) bool { return in[w.Parent()] }) {
			out = append(out, s.n.describe(k))
		}
	}
	slices.Sort(out)
	return out
}

// dict is the map at v, told apart from others only if nothing else than what stands here has it.
func (s *sames) dict(v ssa.Value) any {
	if m, ok := v.(*ssa.MakeMap); ok && !slices.ContainsFunc(*m.Referrers(), func(r ssa.Instruction) bool {
		switch r := r.(type) {
		case *ssa.MapUpdate:
			return r.Key == v || r.Value == v
		case *ssa.Lookup, *ssa.Range, *ssa.DebugRef:
			return false
		case ssa.CallInstruction:
			return builtin(r.Common()) == ""
		}
		return true
	}) {
		return m
	}
	if m, ok := under(v.Type()).(*types.Map); ok {
		return keysOf{s.n.id(m)}
	}
	return nil // a list that is cleared
}

// written: the program sets v.
func (s *sames) written(v *ssa.Global) bool { return len(s.writes[s.n.root(s.n.pointsTo(v))]) > 0 }

// changes: what is in k may be another each time.
func (s *sames) changes(k any, h *here) bool {
	if k == nil {
		return true
	}
	return slices.ContainsFunc(s.writes[s.n.root(k)], func(w ssa.Instruction) bool {
		f := w.Parent()
		return h.anywhere() && f.Name() != "init" || h.in[w.Block()] || h.runs[f] || s.beside(f, h.f)
	})
}

// beside: another goroutine may run f while one runs g; main may be either.
func (s *sames) beside(f, g *ssa.Function) bool { return s.others[f] || s.others[g] && f != g }

// changed: something in the value of type t at k changes.
func (s *sames) changed(t types.Type, k any, h *here) bool {
	for k := range s.n.placesOf(t, k) {
		if s.changes(k, h) {
			return true
		}
	}
	return false
}

// same: v is the same each time it is asked for in h.
func (s *sames) same(v ssa.Value, h *here, seen map[ssa.Value]bool) bool {
	i, ok := v.(ssa.Instruction)
	if !ok {
		p, param := v.(*ssa.Parameter)
		return !param || !h.anywhere() && (h.news == nil || !h.news(p))
	}
	if !h.anywhere() && i.Parent() == h.f && !h.in[i.Block()] {
		return true
	}
	if seen[v] {
		return false
	}
	seen[v] = true
	defer delete(seen, v)
	all := func() bool {
		return !slices.ContainsFunc(i.Operands(nil), func(o *ssa.Value) bool { return *o != nil && !s.same(*o, h, seen) })
	}
	switch x := v.(type) {
	case *ssa.BinOp, *ssa.Convert, *ssa.ChangeType, *ssa.ChangeInterface, *ssa.MakeInterface, *ssa.TypeAssert, *ssa.Extract, *ssa.FieldAddr, *ssa.Field, *ssa.IndexAddr, *ssa.Index, *ssa.Slice:
		return all()
	case *ssa.UnOp:
		if g, ok := x.X.(*ssa.Global); ok && x.Op == token.MUL && g.Pkg.Pkg.Path() == "os" {
			return true
		}
		return x.Op != token.ARROW && all() && (x.Op != token.MUL || !s.changed(x.Type(), s.n.pointsTo(x.X), h))
	case *ssa.Lookup:
		m, ok := under(x.X.Type()).(*types.Map)
		return all() && (!ok || !s.changes(s.dict(x.X), h) && !s.changes(keysOf{s.n.id(m)}, h))
	case *ssa.Call:
		if b := builtin(&x.Call); b == "len" || b == "cap" {
			_, m := under(x.Call.Args[0].Type()).(*types.Map)
			return all() && (!m || !s.changes(s.dict(x.Call.Args[0]), h))
		} else if b != "" {
			return false
		}
		if f := x.Call.StaticCallee(); f != nil && s.deaf(f) {
			return all() && !slices.ContainsFunc(x.Call.Args, func(a ssa.Value) bool { return s.within(a.Type(), h, map[int]bool{}) })
		}
		if f := x.Call.StaticCallee(); f != nil && sameAgain(f) {
			return all() && !slices.ContainsFunc(x.Call.Args, func(a ssa.Value) bool {
				l, ok := under(a.Type()).(*types.Slice)
				return ok && s.changed(l.Elem(), elemOf{s.n.id(l.Elem())}, h)
			})
		}
		fs := s.n.c.of(x).fns
		return len(fs) > 0 && all() && !slices.ContainsFunc(fs, func(f *ssa.Function) bool { return !s.answers(f, h, seen) })
	case *ssa.Phi:
		if slices.ContainsFunc(x.Block().Preds, func(p *ssa.BasicBlock) bool { return x.Block().Dominates(p) }) {
			return false
		}
		return all() && !slices.ContainsFunc(x.Block().Preds, func(p *ssa.BasicBlock) bool { return !s.decided(p, h, seen) })
	}
	return false
}

// decided: whether b runs is the same each time.
func (s *sames) decided(b *ssa.BasicBlock, h *here, seen map[ssa.Value]bool) bool {
	return !slices.ContainsFunc(s.n.flow[b.Parent()].deps[b.Index], func(d *ssa.BasicBlock) bool {
		return d != b && (h.in == nil || b.Parent() != h.f || h.in[d]) && !s.same(cond(d), h, seen)
	})
}

// answers: called again with the same, f returns the same.
func (s *sames) answers(f *ssa.Function, h *here, seen map[ssa.Value]bool) bool {
	if len(f.Blocks) == 0 || len(s.n.flow[f].rounds) > 0 {
		return false
	}
	if h.news != nil { // that is of the calls the loop comes by, not of this one
		again := *h
		again.news = nil
		h = &again
	}
	for _, b := range f.Blocks {
		r, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return)
		if ok && (!s.decided(b, h, seen) || slices.ContainsFunc(r.Results, func(v ssa.Value) bool { return !s.same(v, h, seen) })) {
			return false
		}
	}
	return true
}

// inside is what an object of a library's type holds.
type inside struct{ t int }

// within: something a value of type t leads to changes.
func (s *sames) within(t types.Type, h *here, seen map[int]bool) bool {
	n := s.n
	id := n.id(t)
	if seen[id] {
		return false
	}
	seen[id] = true
	switch u := under(t).(type) {
	case *types.Basic:
		return false
	case *types.Pointer:
		if n.theirs(u.Elem()) {
			return s.changes(inside{n.id(u.Elem())}, h)
		}
		return s.changed(u.Elem(), at{n.id(u.Elem())}, h) || s.within(u.Elem(), h, seen)
	case *types.Slice:
		return s.changed(u.Elem(), elemOf{n.id(u.Elem())}, h) || s.within(u.Elem(), h, seen)
	case *types.Array:
		return s.within(u.Elem(), h, seen)
	case *types.Map:
		return s.changes(keysOf{id}, h) || s.within(u.Key(), h, seen) || s.within(u.Elem(), h, seen)
	case *types.Struct:
		if n.theirs(t) {
			return false // time.Time and the like: values
		}
		for f := range u.Fields() {
			if s.within(f.Type(), h, seen) {
				return true
			}
		}
		return false
	}
	return true
}

// theirs: t is a library's type that isn't translated.
func (n *needs) theirs(t types.Type) bool {
	nt, ok := types.Unalias(t).(*types.Named)
	return ok && nt.Obj().Pkg() != nil && !n.g.own[nt.Obj().Pkg().Path()] && !n.lib(t)
}

// stirs are the insides that a call outside may change.
func (n *needs) stirs(ins ssa.Instruction) iter.Seq[any] {
	return func(yield func(any) bool) {
		i, ok := ins.(ssa.CallInstruction)
		if !ok || !n.c.of(i).outside {
			return
		}
		cc := i.Common()
		if _, name := called(cc); slices.Contains([]string{"Len", "Cap", "Size", "String", "Available", "Buffered"}, name) {
			return
		}
		to := cc.Args
		if cc.IsInvoke() {
			to = append(slices.Clone(to), cc.Value)
		}
		for _, a := range to {
			ts := []types.Type{unboxed(a).Type()}
			if types.IsInterface(ts[0]) {
				ts = n.held(n.key(a))
			}
			for _, t := range ts {
				if p, ok := under(t).(*types.Pointer); ok && n.theirs(p.Elem()) && !yield(inside{n.id(p.Elem())}) {
					return
				}
			}
		}
	}
}

// deaf: f is one of Go's own functions that ask nothing outside the program: what it says follows from what it is given.
func (s *sames) deaf(f *ssa.Function) bool {
	p := home(f)
	if p == nil || !s.n.g.std[p.Pkg.Path()] {
		return false
	}
	path := p.Pkg.Path()
	first, _, _ := strings.Cut(path, "/")
	return !slices.Contains([]string{"os", "net", "syscall", "io", "bufio", "database", "runtime", "log", "flag", "testing", "expvar", "plugin", "crypto", "embed"}, first) &&
		!strings.HasPrefix(path, "math/rand") && path != "path/filepath" &&
		(path != "time" || !slices.Contains([]string{"Now", "Since", "Until"}, f.Name()))
}
