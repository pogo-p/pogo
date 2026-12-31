package p

import (
	"maps"
	"slices"
)

// P lets a K variable hold another kind of machine, by `as` or from a machine type that may receive the same events. Proofs
// take it to hold a K, so what may be another machine has to be shown to be one.

// recast says a value of type from (nil: any at all), taken as type to, may hold machines of other kinds than to says.
func (v *verifier) recast(from, to *ty) bool {
	switch {
	case from == to || from != nil && from.kind == kNull:
		return false
	case from != nil && single(to) != nil && single(from) == nil: // P wraps and unwraps a payload in a one-element tuple
		return v.recast(from, single(to))
	case from != nil && single(from) != nil && single(to) == nil:
		return v.recast(single(from), to)
	}
	if from != nil && (from.kind != to.kind || len(from.elems) != len(to.elems)) {
		from = nil
	}
	part := func(of func(*ty) *ty) bool {
		if from == nil {
			return v.recast(nil, of(to))
		}
		return v.recast(of(from), of(to))
	}
	switch to.kind {
	case kPerm:
		m := v.prog.MachineByID[to.name]
		return m != nil && !m.Spec && (from == nil || from.name != to.name)
	case kSeq, kSet:
		return part(func(t *ty) *ty { return t.elem })
	case kMap:
		return part(func(t *ty) *ty { return t.key }) || part(func(t *ty) *ty { return t.elem })
	case kTuple, kNamed:
		for i := range to.elems {
			if part(func(t *ty) *ty { return t.elems[i] }) {
				return true
			}
		}
	default: // no machine in it
	}
	return false
}

// single is the type in a one-element tuple type, else nil.
func single(t *ty) *ty {
	if (t.kind == kTuple || t.kind == kNamed) && len(t.elems) == 1 {
		return t.elems[0]
	}
	return nil
}

// recasts says the value of pure function d may hold machines of other kinds than its type says.
func (v *verifier) recasts(d *PureDecl) bool {
	if known, ok := v.s.recasts[d]; ok {
		return known
	}
	if v.s.recasts == nil {
		v.s.recasts = map[*PureDecl]bool{}
	}
	tys := v.prog.tys
	found := v.recast(tys[d.Body], v.s.ty(d.Ret))
	inspectPure(d.Body, func(e Expr) {
		switch e := e.(type) {
		case *CastExpr:
			found = found || v.recast(tys[e.X], tys[e])
		case *CallExpr:
			if e.Fun != nil { // its statements may
				found = found || v.recast(nil, tys[e])
			}
			if e.Pure == nil {
				return
			}
			for i, a := range e.Args {
				found = found || v.recast(tys[a], v.s.ty(e.Pure.Params[i].Type))
			}
			if e.Pure.Body != nil {
				found = found || v.recast(tys[e.Pure.Body], v.s.ty(e.Pure.Ret))
			}
		}
	})
	v.s.recasts[d] = found
	return found
}

// made are the machines that e may create: through an interface, those bound to it.
func (v *verifier) made(e *NewExpr) []*MachineDecl {
	if e.M != nil {
		return []*MachineDecl{e.M}
	}
	var out []*MachineDecl
	add := func(binds []Bind) {
		for _, b := range binds {
			if m := v.prog.MachineByID[b.Name]; m != nil && b.Iface == e.Machine && !slices.Contains(out, m) {
				out = append(out, m)
			}
		}
	}
	for _, name := range slices.Sorted(maps.Keys(v.prog.Modules)) {
		add(v.prog.Modules[name].Binds)
	}
	for _, t := range v.prog.Tests {
		add(t.Binds)
	}
	return out
}

// startsKindly obliges args, the values of exprs, to be what the start entry of each machine that e may create takes.
func (x *exec) startsKindly(st *sstate, e *NewExpr, exprs []Expr, args []term) {
	for _, m := range x.v.made(e) {
		t := x.v.s.entryArg(m.Start)
		if t == nil {
			continue
		}
		for i, a := range exprs {
			if a == nil {
				continue
			}
			want := t
			if len(exprs) > 1 { // one argument for each of a tuple's fields
				want = t.elems[i]
			}
			if from := x.v.prog.tys[a]; x.v.recast(from, want) {
				x.convert(st, args[i], from, want, a.pos())
			}
		}
	}
}

// ofKinds says every machine in val, of type t, is null or of the kind that t says.
func (v *verifier) ofKinds(t *ty, val term, pos Pos) term {
	each := func(elem string, body func(y term) term) term {
		y := boundVar("y")
		if b := body(y); b != smtTrue {
			return forall(y, elem, b)
		}
		return smtTrue
	}
	switch t.kind {
	case kPerm:
		return v.s.typed(t, val, true, pos)
	case kSeq:
		return each(sortInt, func(i term) term {
			return implies(inRange(i, v.s.seqLen(t, val, pos)), v.ofKinds(t.elem, v.s.seqAt(t, val, i, pos), pos))
		})
	case kSet, kMap:
		return each(v.s.keySort(keyOf(t), pos), func(y term) term {
			is := v.ofKinds(keyOf(t), v.s.fromKey(keyOf(t), y, pos), pos)
			if t.kind == kMap {
				is = and(is, v.ofKinds(t.elem, optVal(v.s.of(t.elem, pos), sel(val, y), v.s), pos))
			}
			return implies(v.s.has(val, t, y, pos), is)
		})
	case kTuple, kNamed:
		out := make([]term, len(t.elems))
		for i, e := range t.elems {
			out[i] = v.ofKinds(e, v.s.field(t, i, val, pos), pos)
		}
		return and(out...)
	default: // no machine in it
	}
	return smtTrue
}

// kindly obliges val, of type from (nil: any at all) and now of type to, to hold machines of the kinds that to says.
func (x *exec) kindly(st *sstate, val term, from, to *ty, pos Pos) {
	if !x.v.recast(from, to) {
		return
	}
	x.q.recast = true
	if x.q.binders > 0 || x.q.seeking { // P runs on: a search has no failure to look for
		return
	}
	if is := x.v.ofKinds(to, val, pos); is != smtTrue {
		x.q.oblige(implies(st.pc, is), whatKind(to), pos, nil)
	}
}

func whatKind(to *ty) string {
	if to.kind == kPerm {
		return "the machine taken as " + to.String() + " is one (P doesn't check it)"
	}
	return "the machines in what is taken as " + to.String() + " are of those kinds (P doesn't check it)"
}
