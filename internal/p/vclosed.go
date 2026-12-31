package p

import (
	"fmt"
	"maps"
	"sync"
)

// closedProof is a closed entry's distinct ends, from the interpreter's runs of it; why says why an entry isn't one.
type closedProof struct {
	ends []closedEnd
	runs int
	why  string
}

// closedEnd is one end of a closed entry: the variables it wrote, as literals, and its goto, if any.
type closedEnd struct {
	fields map[string]term
	to     *StateDecl
	arg    term // the goto's payload, if its target's entry takes one
}

type closedCache struct {
	mu sync.Mutex
	m  map[*StateDecl]*closedProof
}

// whatRan is a closed entry's one obligation: its runs passed every other.
const whatRan = "it runs without failing: the interpreter ran it with every choice and foreach order (%d runs)"

// closedEntry is state s's entry run by the interpreter: nil unless it is closed, no run fails, and the encoding has a
// literal for every value it ends with.
func (v *verifier) closedEntry(m *MachineDecl, s *StateDecl) *closedProof {
	if v.closed == nil || m.Spec || s.Entry == nil || s.Entry.Body == nil || v.s.entryArg(s) != nil {
		return nil
	}
	v.closed.mu.Lock()
	defer v.closed.mu.Unlock()
	p, ok := v.closed.m[s]
	if !ok {
		p = v.runClosed(m, s)
		v.closed.m[s] = p
	}
	if p.why != "" {
		return nil
	}
	return p
}

func (v *verifier) runClosed(m *MachineDecl, s *StateDecl) *closedProof {
	outs, runs, why := v.prog.closedEntry(m, s)
	p := &closedProof{runs: runs, why: why}
	for _, o := range outs {
		e := closedEnd{fields: map[string]term{}}
		for i, val := range o.vars {
			f := m.fields[i]
			if _, unknown := val.(unknownV); unknown {
				continue
			}
			t, ok := v.s.valueTerm(v.varTy(m, f), val, s.Pos)
			if !ok {
				p.why = fmt.Sprintf("%s ends as %s, which the encoding has no literal for", f, val)
				return p
			}
			e.fields[f] = t
		}
		if o.to != nil {
			e.to = o.to
			if a := v.s.entryArg(e.to); a != nil {
				var ok bool
				if e.arg, ok = v.s.valueTerm(a, o.val, s.Pos); !ok {
					p.why = fmt.Sprintf("its goto's payload %s has no literal in the encoding", o.val)
					return p
				}
			}
		}
		p.ends = append(p.ends, e)
	}
	return p
}

// closedEnds is the state after a closed entry from st: one of its ends, each on a path of its own. Its runs passed
// every obligation inside it.
func (x *exec) closedEnds(st *sstate, p *closedProof, pos Pos) *sstate {
	x.q.oblige(smtTrue, fmt.Sprintf(whatRan, p.runs), pos, nil)
	var end term // which end, when there are several
	if len(p.ends) > 1 {
		end = x.q.fresh(sortInt, "end")
	}
	var falls []*sstate
	for i, e := range p.ends {
		pc := st.pc
		if end != nil {
			pc = and(pc, eq(end, intLit(int64(i))))
		}
		b := st.clone(pc)
		maps.Copy(b.mfields, e.fields)
		if e.to == nil {
			falls = append(falls, b)
		} else if b = x.transfer(b, &move{target: e.to, arg: e.arg}, pos); b != nil {
			x.leaves = append(x.leaves, b)
		}
	}
	return x.merge(falls)
}

// valueTerm is value v, of type t, as a literal; false if the encoding has none for it.
func (s *sorts) valueTerm(t *ty, v Value, pos Pos) (term, bool) {
	switch t.kind {
	case kInt:
		if i, ok := v.(IntV); ok {
			return intLit(int64(i)), true
		}
	case kBool:
		if b, ok := v.(BoolV); ok {
			if b {
				return smtTrue, true
			}
			return smtFalse, true
		}
	case kString:
		if str, ok := v.(StrV); ok {
			return strLit(string(str), pos), true
		}
	case kFloat:
		if f, ok := v.(FloatV); ok {
			return floatLit(float64(f)), true
		}
	case kEnum:
		if e, ok := v.(EnumV); ok && e.Enum == t.enum {
			return con("e", t.enum.Name, t.enum.Elems[e.I]), true
		}
	case kMachine, kPerm:
		if v == Null {
			return nullM, true
		}
	case kEvent:
		if v == Null {
			return s.zero(t, pos), true
		}
		if ev, ok := v.(EventV); ok {
			return s.eventVal(string(ev), pos), true
		}
	case kForeign:
		if v == Null {
			return s.zero(t, pos), true
		}
		if text, ok := v.(StrV); ok { // a model's value, which only its own solver knows
			return app(sym("val", "F", t.name), atom(string(text))), true
		}
	case kTuple, kNamed:
		if tv, ok := v.(*TupleV); ok && len(tv.Elems) == len(t.elems) {
			elems := make([]term, len(t.elems))
			for i, e := range tv.Elems {
				if elems[i], ok = s.valueTerm(t.elems[i], e, pos); !ok {
					return nil, false
				}
			}
			return s.mkTuple(t, elems, pos), true
		}
	case kSet:
		if sv, ok := v.(*SetV); ok {
			arr := s.zero(t, pos)
			for _, e := range sv.Elems() {
				k, ok := s.valueTerm(t.elem, e, pos)
				if !ok {
					return nil, false
				}
				arr = store(arr, s.toKey(t.elem, k, pos), smtTrue)
			}
			return arr, true
		}
	case kMap:
		if mv, ok := v.(*MapV); ok {
			arr, vs, vals := s.zero(t, pos), s.of(t.elem, pos), mv.Vals()
			for i, k := range mv.Keys() {
				kt, ok := s.valueTerm(t.key, k, pos)
				if !ok {
					return nil, false
				}
				vt, ok := s.valueTerm(t.elem, vals[i], pos)
				if !ok {
					return nil, false
				}
				arr = store(arr, s.toKey(t.key, kt, pos), some(vs, vt, s))
			}
			return arr, true
		}
	case kSeq:
		if qv, ok := v.(*SeqV); ok {
			arr := s.emptyArr(t.elem, pos)
			for i, e := range qv.Elems {
				et, ok := s.valueTerm(t.elem, e, pos)
				if !ok {
					return nil, false
				}
				arr = store(arr, intLit(int64(i)), et)
			}
			return s.mkSeq(t, intLit(int64(len(qv.Elems))), arr, pos), true
		}
	default:
	}
	return nil, false
}
