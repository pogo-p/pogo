package p

import (
	"maps"
	"slices"
	"strconv"
	"strings"
	"sync/atomic"
)

// Value is a P value. P has value semantics: Copy before storing or sending a collection, and mutate a collection
// only once it is owned (unshared).
type Value interface {
	String() string
	value()
}

type (
	IntV     int64
	BoolV    bool
	FloatV   float64
	StrV     string
	NullV    struct{}
	EventV   string // an event name; "halt" is declared by every program
	MachineV struct {
		ID   int
		Name string
	}
	EnumV struct {
		Enum *EnumDecl
		I    int // index into Enum.Elems
	}
	TupleV struct {
		Names  []string // nil for an unnamed tuple
		Elems  []Value
		shared atomic.Bool
	}
	SeqV struct {
		Elems  []Value
		shared atomic.Bool
	}
	// SetV and MapV keep insertion order, so a seed replays exactly. Their zero values are empty and usable.
	SetV struct{ ordered }
	MapV struct {
		ordered
		vals []Value
	}
)

var Null Value = NullV{}

func (IntV) value()     {}
func (BoolV) value()    {}
func (FloatV) value()   {}
func (StrV) value()     {}
func (NullV) value()    {}
func (EventV) value()   {}
func (MachineV) value() {}
func (EnumV) value()    {}
func (*TupleV) value()  {}
func (*SeqV) value()    {}
func (*SetV) value()    {}
func (*MapV) value()    {}

func (v IntV) String() string     { return strconv.FormatInt(int64(v), 10) }
func (v BoolV) String() string    { return strconv.FormatBool(bool(v)) }
func (v FloatV) String() string   { return strconv.FormatFloat(float64(v), 'g', -1, 64) }
func (v StrV) String() string     { return string(v) }
func (NullV) String() string      { return "null" }
func (v EventV) String() string   { return string(v) }
func (v MachineV) String() string { return render(v) }
func (v EnumV) String() string    { return v.Enum.Elems[v.I] }

func (v *TupleV) String() string { return render(v) }
func (v *SeqV) String() string   { return render(v) }
func (s *SetV) String() string   { return render(s) }
func (m *MapV) String() string   { return render(m) }

func render(v Value) string {
	var b strings.Builder
	write(&b, v, false)
	return b.String()
}

func quoted(v Value) string {
	if s, ok := v.(StrV); ok {
		return strconv.Quote(string(s))
	}
	return v.String()
}

// write renders v into one builder, so a collection costs one string, not one per element.
func write(b *strings.Builder, v Value, quote bool) {
	switch v := v.(type) {
	case StrV:
		if quote {
			b.WriteString(strconv.Quote(string(v)))
		} else {
			b.WriteString(string(v))
		}
	case IntV:
		b.WriteString(strconv.FormatInt(int64(v), 10))
	case MachineV:
		b.WriteString(v.Name)
		b.WriteByte('(')
		b.WriteString(strconv.Itoa(v.ID))
		b.WriteByte(')')
	case *TupleV:
		b.WriteByte('<')
		for i, e := range v.Elems {
			if i > 0 {
				b.WriteString(", ")
			}
			if v.Names != nil {
				b.WriteString(v.Names[i])
				b.WriteString(": ")
			}
			write(b, e, true)
		}
		b.WriteByte('>')
	case *SeqV:
		writeAll(b, "[", v.Elems, "]")
	case *SetV:
		writeAll(b, "{", v.keys, "}")
	case *MapV:
		b.WriteByte('{')
		for i := range v.keys {
			if i > 0 {
				b.WriteString(", ")
			}
			write(b, v.keys[i], true)
			b.WriteString(": ")
			write(b, v.vals[i], true)
		}
		b.WriteByte('}')
	default:
		b.WriteString(v.String())
	}
}

func writeAll(b *strings.Builder, open string, vs []Value, end string) {
	b.WriteString(open)
	for i, v := range vs {
		if i > 0 {
			b.WriteString(", ")
		}
		write(b, v, true)
	}
	b.WriteString(end)
}

// Equal is structural equality; sets and maps compare regardless of insertion order.
func Equal(a, b Value) bool {
	switch a := a.(type) {
	case *TupleV:
		b, ok := b.(*TupleV)
		return ok && slices.Equal(a.Names, b.Names) && slices.EqualFunc(a.Elems, b.Elems, Equal)
	case *SeqV:
		b, ok := b.(*SeqV)
		return ok && slices.EqualFunc(a.Elems, b.Elems, Equal)
	case *SetV:
		b, ok := b.(*SetV)
		if !ok || a.Len() != b.Len() {
			return false
		}
		for _, e := range a.keys {
			if !b.Has(e) {
				return false
			}
		}
		return true
	case *MapV:
		b, ok := b.(*MapV)
		if !ok || a.Len() != b.Len() {
			return false
		}
		for i, k := range a.keys {
			v, ok := b.Get(k)
			if !ok || !Equal(a.vals[i], v) {
				return false
			}
		}
		return true
	case EnumV:
		b, ok := b.(EnumV)
		return ok && a.Enum == b.Enum && a.I == b.I
	case MachineV:
		b, ok := b.(MachineV)
		return ok && a.ID == b.ID
	case ForeignV:
		b, ok := b.(ForeignV)
		return ok && a.Type == b.Type && a.X.Equal(b.X)
	case labelV:
		b, ok := b.(labelV)
		return ok && a.msg.is(b.msg)
	}
	return a == b // remaining scalars are comparable
}

// Copy gives v another holder. Collections are shared, not copied: a holder that mutates one clones it first (mutable).
func Copy(v Value) Value {
	if f := flag(v); f != nil && !f.Load() { // test params are shared by every worker: write only once
		f.Store(true)
	}
	return v
}

// newTuple is a tuple with room for n elements: a small one is one allocation.
func newTuple(names []string, n int) *TupleV {
	switch n {
	case 1:
		t := &struct {
			TupleV
			room [1]Value
		}{}
		t.Names, t.Elems = names, t.room[:]
		return &t.TupleV
	case 2:
		t := &struct {
			TupleV
			room [2]Value
		}{}
		t.Names, t.Elems = names, t.room[:]
		return &t.TupleV
	case 3:
		t := &struct {
			TupleV
			room [3]Value
		}{}
		t.Names, t.Elems = names, t.room[:]
		return &t.TupleV
	}
	return &TupleV{Names: names, Elems: make([]Value, n)}
}

// flag is a collection's shared bit, nil for scalars.
func flag(v Value) *atomic.Bool {
	switch v := v.(type) {
	case *TupleV:
		return &v.shared
	case *SeqV:
		return &v.shared
	case *SetV:
		return &v.shared
	case *MapV:
		return &v.shared
	}
	return nil
}

// mutable returns v if its holder is its only one, else a shallow clone whose elements gain the clone as a holder.
func mutable(v Value) Value {
	if f := flag(v); f == nil || !f.Load() {
		return v
	}
	switch v := v.(type) {
	case *TupleV:
		t := newTuple(v.Names, len(v.Elems))
		for i, e := range v.Elems {
			t.Elems[i] = Copy(e)
		}
		return t
	case *SeqV:
		return &SeqV{Elems: shareClone(v.Elems)}
	case *SetV:
		return &SetV{ordered: v.clone(shareClone)}
	case *MapV:
		return &MapV{ordered: v.clone(shareClone), vals: shareClone(v.vals)}
	}
	return v
}

// shareClone copies vs, its elements gaining the copy as a holder.
func shareClone(vs []Value) []Value {
	out := slices.Clone(vs)
	for _, v := range out {
		Copy(v)
	}
	return out
}

// deepCopy copies every collection and foreign value, for code that mutates in place without knowing about sharing.
func deepCopy(v Value) Value {
	switch v := v.(type) {
	case *TupleV:
		return &TupleV{Names: v.Names, Elems: deepCopyAll(v.Elems)}
	case *SeqV:
		return &SeqV{Elems: deepCopyAll(v.Elems)}
	case *SetV:
		return &SetV{ordered: v.clone(deepCopyAll)}
	case *MapV:
		return &MapV{ordered: v.clone(deepCopyAll), vals: deepCopyAll(v.vals)}
	case ForeignV:
		return ForeignV{v.Type, v.X.Clone()}
	}
	return v
}

func deepCopyAll(vs []Value) []Value {
	out := make([]Value, len(vs))
	for i, v := range vs {
		out[i] = deepCopy(v)
	}
	return out
}

// ordered is an insertion-ordered list of distinct values, shared by SetV (its elements) and MapV (its keys).
type ordered struct {
	idx    map[any]int // mapKey(value) -> position in keys; nil, at any size: find looks at each
	keys   []Value
	shared atomic.Bool
}

// fewKeys is how many keys do without an index: looking at each is as fast, and there is less to copy.
const fewKeys = 8

// mapKey is v itself for comparable scalars (no allocation) and the canonical key string otherwise.
func mapKey(v Value) any {
	switch v := v.(type) {
	case IntV, BoolV, StrV, EventV, NullV:
		return v
	case MachineV:
		return v.ID
	case EnumV:
		return v // pointer and index: comparable
	}
	var b strings.Builder
	keyTo(&b, v)
	return b.String()
}

// sameKey says a and b have the same mapKey.
func sameKey(a, b Value) bool {
	switch a := a.(type) {
	case IntV:
		b, ok := b.(IntV)
		return ok && a == b
	case BoolV, StrV, EventV, NullV, EnumV:
		return a == b
	case MachineV:
		b, ok := b.(MachineV)
		return ok && a.ID == b.ID
	case *TupleV:
		b, ok := b.(*TupleV)
		return ok && (a == b || slices.Equal(a.Names, b.Names) && slices.EqualFunc(a.Elems, b.Elems, sameKey))
	case *SeqV:
		b, ok := b.(*SeqV)
		return ok && (a == b || slices.EqualFunc(a.Elems, b.Elems, sameKey))
	case *SetV:
		b, ok := b.(*SetV)
		return ok && a.Len() == b.Len() && !slices.ContainsFunc(a.keys, func(k Value) bool { return !b.Has(k) })
	}
	return mapKey(a) == mapKey(b) // floats too: -0 isn't 0, and NaN is NaN
}

func (o *ordered) Len() int { return len(o.keys) }

func (o *ordered) find(v Value) (int, bool) {
	if o.idx != nil {
		i, ok := o.idx[mapKey(v)]
		return i, ok
	}
	for i, k := range o.keys {
		if sameKey(k, v) {
			return i, true
		}
	}
	return 0, false
}

// add returns v's position and whether it was new.
func (o *ordered) add(v Value) (int, bool) {
	n := len(o.keys)
	if o.idx != nil {
		k := mapKey(v)
		if i, ok := o.idx[k]; ok {
			return i, false
		}
		o.idx[k] = n
	} else if i, ok := o.find(v); ok {
		return i, false
	}
	o.keys = append(o.keys, v)
	if o.idx == nil && len(o.keys) > fewKeys {
		o.idx = make(map[any]int, len(o.keys))
		for i, k := range o.keys {
			o.idx[mapKey(k)] = i
		}
	}
	return n, true
}

// reserve makes room in o, still empty, for n keys.
func (o *ordered) reserve(n int) {
	o.keys = make([]Value, 0, n)
	if n > fewKeys {
		o.idx = make(map[any]int, n)
	}
}

func (o *ordered) removeAt(i int) {
	if o.idx != nil {
		delete(o.idx, mapKey(o.keys[i]))
		for k, j := range o.idx {
			if j > i {
				o.idx[k] = j - 1
			}
		}
	}
	o.keys = slices.Delete(o.keys, i, i+1)
}

// clone copies the values with copyAll; their keys are unchanged, so an index still needed is copied too.
func (o *ordered) clone(copyAll func([]Value) []Value) ordered {
	var idx map[any]int
	if len(o.keys) > fewKeys {
		idx = maps.Clone(o.idx)
	}
	return ordered{idx: idx, keys: copyAll(o.keys)}
}

// Add, Put and Remove mutate in place: the caller must hold the only reference (see mutable).
func (s *SetV) Elems() []Value   { return s.keys }
func (s *SetV) Has(v Value) bool { _, ok := s.find(v); return ok }
func (s *SetV) Add(v Value)      { s.add(v) }
func (s *SetV) Remove(v Value) {
	if i, ok := s.find(v); ok {
		s.removeAt(i)
	}
}

func (m *MapV) Keys() []Value { return m.keys }

// keySeq is P's keys(m) without a copy: a seq over m's keys, both shared, so a write to either clones it first.
func (m *MapV) keySeq() *SeqV {
	Copy(m)
	return Copy(&SeqV{Elems: m.keys}).(*SeqV)
}
func (m *MapV) Vals() []Value { return m.vals }
func (m *MapV) Get(k Value) (Value, bool) {
	if i, ok := m.find(k); ok {
		return m.vals[i], true
	}
	return nil, false
}
func (m *MapV) Put(k, v Value) {
	if i, isNew := m.add(k); isNew {
		m.vals = append(m.vals, v)
	} else {
		m.vals[i] = v
	}
}
func (m *MapV) Remove(k Value) {
	if i, ok := m.find(k); ok {
		m.removeAt(i)
		m.vals = slices.Delete(m.vals, i, i+1)
	}
}

// keyTo writes a canonical encoding of v: equal values write equal keys.
func keyTo(b *strings.Builder, v Value) {
	switch v := v.(type) {
	case StrV:
		b.WriteByte('s')
		b.WriteString(strconv.Quote(string(v)))
	case IntV:
		b.WriteByte('i')
		b.WriteString(v.String())
	case FloatV:
		b.WriteByte('f')
		b.WriteString(v.String())
	case BoolV:
		b.WriteByte('b')
		b.WriteString(v.String())
	case EventV:
		b.WriteByte('e')
		b.WriteString(string(v))
	case MachineV:
		b.WriteByte('m')
		b.WriteString(strconv.Itoa(v.ID))
	case ForeignV:
		b.WriteString("F" + strconv.Quote(v.Type) + strconv.Quote(v.X.Key()))
	case EnumV:
		b.WriteByte('n')
		b.WriteString(v.Enum.Name)
		b.WriteByte('.')
		b.WriteString(strconv.Itoa(v.I))
	case NullV:
		b.WriteString("0")
	case unknownV:
		b.WriteByte('?')
	case *TupleV:
		b.WriteString("t(")
		for i, e := range v.Elems {
			if v.Names != nil {
				b.WriteString(v.Names[i])
				b.WriteByte('=')
			}
			keyTo(b, e)
			b.WriteByte(',')
		}
		b.WriteByte(')')
	case *SeqV:
		b.WriteString("q[")
		for _, e := range v.Elems {
			keyTo(b, e)
			b.WriteByte(',')
		}
		b.WriteByte(']')
	case *SetV:
		b.WriteString("S{")
		writeJoined(b, sortedKeys(v.keys, nil))
	case *MapV:
		b.WriteString("M{")
		writeJoined(b, sortedKeys(v.keys, v.vals))
	}
}

// writeJoined writes keys comma separated, then }.
func writeJoined(b *strings.Builder, keys []string) {
	for i, k := range keys {
		if i > 0 {
			b.WriteByte(',')
		}
		b.WriteString(k)
	}
	b.WriteByte('}')
}

// sortedKeys encodes each element (with its value, for maps) and sorts them: sets and maps ignore insertion order.
func sortedKeys(keys, vals []Value) []string {
	out := make([]string, len(keys))
	for i, k := range keys {
		var b strings.Builder
		keyTo(&b, k)
		if vals != nil {
			b.WriteByte(':')
			keyTo(&b, vals[i])
		}
		out[i] = b.String()
	}
	slices.Sort(out)
	return out
}

// Default is P's default(T) for a resolved type: zero values, empty collections, tuples of defaults, and null for
// machines, events, any and data.
func Default(t Type) Value {
	switch t := underlying(t).(type) {
	case *NamedType:
		if t.Enum != nil { // P's default is the element with the lowest value
			return EnumV{Enum: t.Enum, I: t.Enum.Default()}
		}
		switch t.Name {
		case typeInt:
			return IntV(0)
		case typeBool:
			return BoolV(false)
		case typeFloat:
			return FloatV(0)
		case typeString:
			return StrV("")
		}
	case *SeqType:
		return &SeqV{}
	case *SetType:
		return &SetV{}
	case *MapType:
		return &MapV{}
	case *TupleType:
		v := newTuple(t.Names, len(t.Elems))
		for i, e := range t.Elems {
			v.Elems[i] = Default(e)
		}
		return v
	}
	return Null
}

// underlying follows type aliases to the type they name.
func underlying(t Type) Type {
	for {
		nt, ok := t.(*NamedType)
		if !ok || nt.Alias == nil {
			return t
		}
		t = nt.Alias
	}
}

// elemsOf returns a collection's elements (a map's keys) in order.
func elemsOf(v Value) ([]Value, bool) {
	switch c := v.(type) {
	case *SeqV:
		return c.Elems, true
	case *SetV:
		return c.Elems(), true
	case *MapV:
		return c.Keys(), true
	}
	return nil, false
}

// Conforms reports whether v is a value of resolved type t, as P's `as` cast checks at run time.
func Conforms(v Value, t Type) bool {
	switch t := underlying(t).(type) {
	case *ForeignType:
		f, ok := v.(ForeignV)
		return v == Null || ok && f.Type == t.Name
	case *NamedType:
		if t.Enum != nil {
			e, ok := v.(EnumV)
			return ok && e.Enum == t.Enum
		}
		switch t.Name {
		case "any", "data":
			return true
		case typeInt:
			_, ok := v.(IntV)
			return ok
		case typeBool:
			_, ok := v.(BoolV)
			return ok
		case typeFloat:
			_, ok := v.(FloatV)
			return ok
		case typeString:
			_, ok := v.(StrV)
			return ok
		case typeEvent:
			_, ok := v.(EventV)
			return ok || v == Null
		}
		// machine, interface or machine name: a test may bind any machine to either, and P's `as` never checks
		_, ok := v.(MachineV)
		return v == Null || ok
	case *SeqType:
		s, ok := v.(*SeqV)
		return ok && all(s.Elems, t.Elem)
	case *SetType:
		s, ok := v.(*SetV)
		return ok && all(s.Elems(), t.Elem)
	case *MapType:
		m, ok := v.(*MapV)
		return ok && all(m.Keys(), t.Key) && all(m.Vals(), t.Val)
	case *TupleType:
		tv, ok := v.(*TupleV)
		return ok && slices.EqualFunc(tv.Elems, t.Elems, Conforms)
	}
	return true
}

func all(vs []Value, t Type) bool {
	for _, v := range vs {
		if !Conforms(v, t) {
			return false
		}
	}
	return true
}
