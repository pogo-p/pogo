package p

import (
	"slices"
	"strings"
)

// Symbol is a declaration, for an editor's outline and for what it says of a name.
type Symbol struct {
	Pos              // of its name
	NameEnd, End Pos // End: after all of it
	Kind         Kind
	Name         string
	Children     []*Symbol

	typ Type         // a variable's, field's or event's; nil: none
	of  *MachineDecl // a machine, or the one a state is in
	fun *FunDecl     // a function
}

// Kind is what a symbol is.
type Kind int

const (
	KindEvent Kind = iota
	KindType
	KindEnum
	KindElement
	KindFunction
	KindPure
	KindMachine
	KindSpec
	KindState
	KindHandler
	KindVariable
	KindParameter
	KindParam
	KindField
	KindInterface
	KindModule
	KindTest
	KindInvariant
	KindLemma
	KindProof
	KindKeyword
)

// declared is what a program declares and where.
type declared struct {
	prog   *Program
	top    []*Symbol          // the declarations outside a machine, by place
	sites  map[Pos]*Symbol    // every declaration, by where its name is
	bound  map[Pos]*Symbol    // quantified variables and pure functions' parameters, by where they are used
	funs   []*FunDecl         // with a body or a contract, a receive's cases too
	fields map[Pos]*FieldExpr // by where the dot is
	inits  map[Pos]Pos        // the field a named value is for, by where its name is
	tests  map[Pos]*TestExpr  // by where its `is` is
}

// indexer fills in declared.
type indexer struct {
	declared
	seen map[*FunDecl]bool
}

func index(prog *Program) declared {
	x := &indexer{declared: declared{prog: prog, sites: map[Pos]*Symbol{}, bound: map[Pos]*Symbol{}, fields: map[Pos]*FieldExpr{},
		inits: map[Pos]Pos{}, tests: map[Pos]*TestExpr{}}, seen: map[*FunDecl]bool{}}
	for name, t := range prog.Types {
		x.root(KindType, name, prog.typeAt[name], t)
	}
	for name, e := range prog.Enums {
		s := x.root(KindEnum, name, e.Pos, nil)
		for i, n := range e.Elems {
			s.Children = append(s.Children, x.add(KindElement, n, e.At[i], nil))
		}
	}
	for name, e := range prog.Events {
		if e.Line > 0 { // not halt
			x.root(KindEvent, name, e.Pos, e.Payload)
		}
	}
	for name, d := range prog.Interfaces {
		x.root(KindInterface, name, d.Pos, d.Payload)
	}
	for name, d := range prog.Params {
		x.root(KindParam, name, d.Pos, d.Type)
	}
	for name, d := range prog.Modules {
		x.root(KindModule, name, d.Pos, nil)
	}
	for _, t := range prog.Tests {
		x.root(KindTest, t.Name, t.Pos, nil)
		if t.Param != nil {
			x.expr(t.Param.Assume)
		}
	}
	for _, f := range prog.Funs {
		x.top = append(x.top, x.function(f))
	}
	for _, m := range prog.Machines {
		x.top = append(x.top, x.machine(m))
	}
	x.proofs()
	byPlace(x.top)
	return x.declared
}

func byPlace(ss []*Symbol) {
	slices.SortFunc(ss, func(a, b *Symbol) int { return a.compare(b.Pos) })
}

func (x *indexer) add(k Kind, name string, at Pos, t Type) *Symbol {
	end := at
	end.Col += len(name)
	s := &Symbol{Pos: at, NameEnd: end, End: end, Kind: k, Name: name, typ: t}
	x.sites[at] = s
	x.typ(t)
	return s
}

func (x *indexer) root(k Kind, name string, at Pos, t Type) *Symbol {
	s := x.add(k, name, at, t)
	x.top = append(x.top, s)
	return s
}

// typ notes the fields written in t.
func (x *indexer) typ(t Type) {
	switch t := t.(type) {
	case *SeqType:
		x.typ(t.Elem)
	case *SetType:
		x.typ(t.Elem)
	case *MapType:
		x.typ(t.Key)
		x.typ(t.Val)
	case *TupleType:
		for i, e := range t.Elems {
			if t.Names == nil {
				x.typ(e)
			} else {
				x.add(KindField, t.Names[i], t.At[i], e)
			}
		}
	}
}

func (x *indexer) machine(m *MachineDecl) *Symbol {
	kind := KindMachine
	if m.Spec {
		kind = KindSpec
	}
	s := x.add(kind, m.Name, m.Pos, nil)
	s.End, s.of = m.End, m
	for _, v := range m.Vars {
		s.Children = append(s.Children, x.vars(v)...)
	}
	for _, f := range m.Funs {
		s.Children = append(s.Children, x.function(f))
	}
	for _, st := range m.States {
		c := x.add(KindState, st.Name, st.Pos, nil)
		c.End, c.of = st.End, m
		s.Children = append(s.Children, c)
		handler := func(name string, at Pos, f *FunDecl) {
			if f == nil {
				return
			}
			h := &Symbol{Pos: at, NameEnd: at, End: at, Kind: KindHandler, Name: name}
			h.NameEnd.Col++
			h.End = h.NameEnd
			if f.Name == "" {
				x.body(f)
				h.End = f.End
			}
			c.Children = append(c.Children, h)
		}
		if st.Entry != nil {
			handler("entry", st.Entry.Pos, st.Entry)
		}
		if st.Exit != nil {
			handler("exit", st.Exit.Pos, st.Exit)
		}
		for _, t := range st.transitions() {
			handler("on "+strings.Join(st.events(t), ", "), t.Pos, t.Fun)
		}
		byPlace(c.Children)
	}
	byPlace(s.Children)
	return s
}

func (x *indexer) vars(v *VarStmt) (out []*Symbol) {
	for i, n := range v.Names {
		out = append(out, x.add(KindVariable, n, v.At[i], v.Type))
	}
	return out
}

func (x *indexer) function(f *FunDecl) *Symbol {
	s := x.add(KindFunction, f.Name, f.Pos, nil)
	s.End, s.fun = f.End, f
	x.body(f)
	return s
}

func (x *indexer) body(f *FunDecl) {
	if x.seen[f] {
		return
	}
	x.seen[f] = true
	x.funs = append(x.funs, f)
	x.params(f.Params)
	x.typ(f.Ret)
	if f.RetName != "" {
		x.add(KindVariable, f.RetName, f.RetAt, f.Ret)
	}
	for _, e := range slices.Concat(f.Requires, f.Ensures) {
		x.expr(e)
	}
	if f.Body != nil {
		eachStmt(f.Body, x.stmt)
	}
}

func (x *indexer) params(ps []Param) {
	for _, p := range ps {
		x.add(KindParameter, p.Name, p.At, p.Type)
	}
}

func (x *indexer) stmt(s Stmt) {
	_, ops := operands(s)
	for _, op := range ops {
		x.expr(*op.e)
	}
	switch s := s.(type) {
	case *VarStmt:
		x.vars(s)
	case *ForeachStmt:
		for _, e := range s.Invariants {
			x.expr(e)
		}
	case *AssertStmt:
		x.expr(s.Msg)
	case *AssumeStmt:
		x.expr(s.Msg)
	case *ReceiveStmt:
		for _, c := range s.Cases {
			x.body(c.Fun)
		}
	}
}

// expr notes the names in e whose meaning its place decides.
func (x *indexer) expr(e Expr) {
	inspect(e, func(e Expr) {
		switch e := e.(type) {
		case *FieldExpr:
			x.fields[e.Pos] = e
		case *TupleExpr:
			if e.As == nil {
				return
			}
			for i, n := range e.Names {
				if j := slices.Index(e.As.Names, n); j >= 0 {
					x.inits[e.At[i]] = e.As.At[j]
				}
			}
		case *TestExpr:
			x.tests[e.Pos] = e
		case *DefaultExpr:
			x.typ(e.T)
		case *CastExpr:
			x.typ(e.T)
		case *QuantExpr: // outer ones come first, so an inner variable of the same name wins
			x.binds(e.Bound, e.Body)
		}
	})
}

// binds notes where body uses params.
func (x *indexer) binds(params []Param, body Expr) {
	x.params(params)
	inspect(body, func(e Expr) {
		if id, ok := e.(*IdentExpr); ok {
			for _, p := range params {
				if p.Name == id.Name {
					x.bound[id.Pos] = x.sites[p.At]
				}
			}
		}
	})
}

func (x *indexer) proofs() {
	pr := &x.prog.Proofs
	for name, d := range pr.Pures {
		x.root(KindPure, name, d.Pos, d.Ret)
		x.binds(d.Params, d.Body)
		x.expr(d.Body)
	}
	grouped := map[*Invariant]bool{}
	for name, g := range pr.Groups {
		s := x.root(KindLemma, name, g.Pos, nil)
		for _, inv := range g.Invs {
			grouped[inv] = true
			c := x.add(KindInvariant, strings.TrimPrefix(inv.Name, name+"_"), inv.Pos, nil)
			s.Children = append(s.Children, c)
		}
	}
	for _, inv := range pr.Invariants {
		if !grouped[inv] {
			x.root(KindInvariant, inv.Name, inv.Pos, nil)
		}
		for _, e := range inv.reads() {
			x.expr(e)
		}
	}
	for _, e := range slices.Concat(pr.Axioms, pr.Inits) {
		x.expr(e)
	}
	for _, b := range pr.Blocks {
		name := b.Name
		if name == "" {
			name = "Proof"
		}
		at := b.Pos
		if b.Name != "" {
			at = b.NameAt
		}
		x.root(KindProof, name, at, nil).End = b.End
		for _, c := range b.Cmds {
			for _, e := range slices.Concat(c.Targets, c.Using, c.Except) {
				x.expr(e)
			}
		}
	}
}
