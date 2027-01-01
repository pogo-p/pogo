package p

import (
	"cmp"
	"encoding/binary"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"sync"
)

// blockSize is the bytes of states a worker gathers before they go to the level's file; what is left stays in memory.
const blockSize = 256 << 10

// level is the states of one BFS level: workers put blocks of them; sealed, they take them back one at a time.
type level struct {
	mu     sync.Mutex
	blocks []block
	n      int      // states put
	f      *os.File // the full blocks; nil: none yet
	off    int64    // f's end
	err    error    // why f can't be written: blocks stay in memory
	// reading
	at   int    // the next block
	data []byte // what is left of the block being read
	node int    // of its next state
}

// block is n encoded states a worker found in a row: in data, or size bytes at off in the level's file.
type block struct {
	worker, n int
	first     int // its first state: among the worker's, then, sealed, its node
	data      []byte
	off       int64
	size      int
}

// put adds b; spare is its buffer, if the level doesn't keep it. One that can't be written stays in memory: the
// search's budget bounds it.
func (l *level) put(b block) (spare []byte) {
	if b.n == 0 {
		return b.data
	}
	if len(b.data) >= blockSize {
		if off, err := l.write(b.data); err == nil {
			spare, b.off, b.size, b.data = b.data[:0], off, len(b.data), nil
		}
	}
	l.mu.Lock()
	defer l.mu.Unlock()
	l.blocks = append(l.blocks, b)
	l.n += b.n
	return spare
}

// write puts data in the file, at off; the lock covers only the choice of where.
func (l *level) write(data []byte) (off int64, err error) {
	l.mu.Lock()
	if l.f == nil && l.err == nil {
		l.f, l.err = spillFile()
	}
	f, off, err := l.f, l.off, l.err
	l.off += int64(len(data))
	l.mu.Unlock()
	if err != nil {
		return 0, err
	}
	if _, err = f.WriteAt(data, off); err != nil {
		l.mu.Lock()
		l.err = cmp.Or(l.err, err)
		l.mu.Unlock()
	}
	return off, err
}

// unwritten says why states stayed in memory, to follow a stop for memory; "" if none had to.
func (l *level) unwritten() string {
	l.mu.Lock()
	defer l.mu.Unlock()
	if l.err == nil {
		return ""
	}
	return "; they can't go to disk: " + l.err.Error()
}

// spillFile is in the cache directory, as the temporary one is often in memory; unlinked, so a killed run leaves none.
func spillFile() (*os.File, error) {
	dir, err := os.UserCacheDir()
	if err != nil {
		return nil, err
	}
	dir = filepath.Join(dir, "pogo")
	if err := os.MkdirAll(dir, 0o700); err != nil { // as the solver's unpacking makes it
		return nil, err
	}
	f, err := os.CreateTemp(dir, "frontier-*")
	if err != nil {
		return nil, err
	}
	if runtime.GOOS == "windows" { // which removes no open file: close does
		return f, nil
	}
	if err := os.Remove(f.Name()); err != nil {
		_ = f.Close()
		return nil, err
	}
	return f, nil
}

// seal orders the states by node, worker k's numbered from bases[k]; take can then run.
func (l *level) seal(bases []int) {
	for i := range l.blocks {
		l.blocks[i].first += bases[l.blocks[i].worker]
	}
	slices.SortFunc(l.blocks, func(a, b block) int { return cmp.Compare(a.first, b.first) })
}

// take is the next state, encoded, and its node; ok is false when none is left.
func (l *level) take() (node int, enc []byte, ok bool, err error) {
	l.mu.Lock()
	defer l.mu.Unlock()
	if len(l.data) == 0 {
		if l.at == len(l.blocks) {
			return 0, nil, false, nil
		}
		b := &l.blocks[l.at]
		l.at++
		l.data, l.node = b.data, b.first
		b.data = nil // freed with its last state
		if l.data == nil {
			l.data = make([]byte, b.size)
			if _, err := l.f.ReadAt(l.data, b.off); err != nil {
				return 0, nil, false, fmt.Errorf("reading the search's states back: %w", err)
			}
		}
	}
	size := int(binary.LittleEndian.Uint32(l.data))
	node, enc, l.data = l.node, l.data[4:4+size], l.data[4+size:]
	l.node++
	return node, enc, true, nil
}

func (l *level) close() {
	if l.f != nil {
		_ = l.f.Close()
		if runtime.GOOS == "windows" {
			_ = os.Remove(l.f.Name())
		}
	}
}

// stateRefs is what states refer to by number, shared by a world's workers: state declarations, tuples' field names,
// machine references, enums, foreign values, code. It only grows, by the distinct ones.
type stateRefs struct {
	mu   sync.Mutex
	ids  map[any]uint64
	vals []any
}

// names and foreign are the interned keys of a []string and of a ForeignV, neither of which is comparable.
type (
	names   string
	foreign struct{ typ, key string }
)

// stateCodec is a worker's encoder and decoder of states: what it read of the interned is its own, without the lock.
type stateCodec struct {
	all           *stateRefs
	ids           map[any]uint64
	events, lists map[string]uint64 // ids of event names and of []string, looked up without allocating a key
	vals          []any
	buf           []byte   // namesID's scratch
	ordered       []string // arrivals.events, if states have the order of their messages
}

func newStateCodec(all *stateRefs) *stateCodec {
	return &stateCodec{all: all, ids: map[any]uint64{}, events: map[string]uint64{}, lists: map[string]uint64{}}
}

// id is the number of v, its own key.
func (c *stateCodec) id(v any) uint64 { return c.intern(v, v) }

func (c *stateCodec) intern(key, v any) uint64 {
	if n, ok := c.ids[key]; ok {
		return n
	}
	c.all.mu.Lock()
	defer c.all.mu.Unlock()
	n, ok := c.all.ids[key]
	if !ok {
		n = uint64(len(c.all.vals))
		c.all.ids[key], c.all.vals = n, append(c.all.vals, v)
	}
	c.ids[key] = n
	return n
}

func (c *stateCodec) val(n uint64) any {
	if n >= uint64(len(c.vals)) {
		c.all.mu.Lock()
		c.vals = c.all.vals // grows past len only: what is below never changes
		c.all.mu.Unlock()
	}
	return c.vals[n]
}

func (c *stateCodec) namesID(ss []string) uint64 {
	c.buf = c.buf[:0]
	for _, s := range ss {
		c.buf = appendString(c.buf, s)
	}
	n, ok := c.lists[string(c.buf)]
	if !ok {
		n = c.intern(names(c.buf), ss)
		c.lists[string(c.buf)] = n
	}
	return n
}

func (c *stateCodec) eventID(name string) uint64 {
	n, ok := c.events[name]
	if !ok {
		n = c.id(name)
		c.events[name] = n
	}
	return n
}

// append adds st to b, its size first.
func (c *stateCodec) append(b []byte, st *xstate) []byte {
	start := len(b)
	b = append(b, 0, 0, 0, 0)
	for i := range st.ms {
		m := &st.ms[i]
		at := c.id(m.state) << 1
		if m.wait.in() {
			at |= 1
		}
		b = binary.AppendUvarint(b, at)
		b = binary.AppendUvarint(b, uint64(len(m.vals)))
		for j, v := range m.vals {
			if b = c.value(b, v); flag(v) != nil { // add reuses only a collection's hash
				b = binary.LittleEndian.AppendUint64(b, m.hs[j])
			}
		}
		if m.wait.in() {
			b = c.waiting(b, &m.wait)
		}
	}
	b = c.messages(b, st.flying)
	if c.ordered != nil {
		b = counts(counts(counts(b, st.order.before), st.order.known), st.order.since)
	}
	b = binary.AppendUvarint(b, uint64(len(st.flown))) // the sent ones in flight, by index
	for _, i := range st.flown {
		b = binary.AppendUvarint(b, uint64(i)) //nolint:gosec // an index
	}
	b = c.messages(b, st.sent[len(st.flown):])
	b = binary.AppendUvarint(b, uint64(len(st.pending)))
	for id, g := range st.pending {
		b = c.value(binary.AppendUvarint(binary.AppendVarint(b, int64(id)), c.id(g.s)), g.arg)
	}
	b = binary.AppendVarint(b, st.count)
	binary.LittleEndian.PutUint32(b[start:], uint32(len(b)-start-4)) //nolint:gosec // a state's size fits
	return b
}

// counts appends lists of messages' counts.
func counts(b []byte, lists [][]int64) []byte {
	b = binary.AppendUvarint(b, uint64(len(lists)))
	for _, l := range lists {
		b = binary.AppendUvarint(b, uint64(len(l)))
		for _, n := range l {
			b = binary.AppendVarint(b, n)
		}
	}
	return b
}

func (c *stateCodec) waiting(b []byte, w *waiting) []byte {
	b = binary.AppendUvarint(b, uint64(len(w.frames)))
	for _, fr := range w.frames {
		b = binary.AppendUvarint(binary.AppendUvarint(b, c.id(fr.code)), uint64(fr.pc)) //nolint:gosec // an index
		b = c.values(binary.AppendVarint(b, int64(fr.to)), fr.locals)
		b = binary.AppendUvarint(b, uint64(len(fr.iters)))
		for i := range fr.iters {
			it := &fr.iters[i]
			b = c.values(c.value(b, BoolV(it.set)), it.elems[it.next:])
		}
	}
	mv := &w.move
	b = binary.AppendUvarint(append(b, byte(mv.phase)), c.id(mv.to)) // nil too
	return c.value(binary.AppendUvarint(b, c.id(mv.with)), mv.payload)
}

func (c *stateCodec) messages(b []byte, msgs []message) []byte {
	b = binary.AppendUvarint(b, uint64(len(msgs)))
	for _, m := range msgs {
		b = binary.AppendVarint(binary.AppendVarint(b, int64(m.to)), m.n)
		b = c.value(binary.AppendUvarint(b, c.eventID(m.ev.name)), m.ev.payload)
	}
	return b
}

func (c *stateCodec) value(b []byte, v Value) []byte {
	switch v := v.(type) {
	case nil:
		return append(b, '0')
	case NullV:
		return append(b, 'n')
	case IntV:
		return binary.AppendVarint(append(b, 'i'), int64(v))
	case BoolV:
		if v {
			return append(b, 'T')
		}
		return append(b, 'B')
	case FloatV:
		return binary.LittleEndian.AppendUint64(append(b, 'f'), math.Float64bits(float64(v)))
	case StrV:
		return append(binary.AppendUvarint(append(b, 's'), uint64(len(v))), v...)
	case EventV, MachineV, EnumV:
		return binary.AppendUvarint(append(b, 'c'), c.id(v))
	case ForeignV:
		return binary.AppendUvarint(append(b, 'c'), c.intern(foreign{v.Type, v.X.Key()}, v))
	case *TupleV:
		if v.Names == nil {
			return c.values(append(b, 't'), v.Elems)
		}
		return c.values(binary.AppendUvarint(append(b, 'r'), c.namesID(v.Names)), v.Elems)
	case *SeqV:
		return c.values(append(b, 'q'), v.Elems)
	case *SetV:
		return c.values(append(b, 'S'), v.keys)
	case *MapV:
		return c.values(c.values(append(b, 'M'), v.keys), v.vals)
	}
	panic(fmt.Sprintf("internal error: can't encode %T", v))
}

func (c *stateCodec) values(b []byte, vs []Value) []byte {
	b = binary.AppendUvarint(b, uint64(len(vs)))
	for _, v := range vs {
		b = c.value(b, v)
	}
	return b
}

// decoder reads what its codec wrote; the bytes are the search's own, so it doesn't check them.
type decoder struct {
	c *stateCodec
	b []byte
}

// state puts the state encoded in enc, of machines machines and monitors, in st, reusing its slices; it returns st.
func (c *stateCodec) state(st *xstate, enc []byte, machines int) *xstate {
	d := &decoder{c, enc}
	st.ms, st.vals, st.hs, st.flown = resize(st.ms, machines), st.vals[:0], st.hs[:0], nil
	for i := range st.ms {
		m := &st.ms[i]
		at := d.uint()
		m.state, _ = c.val(at >> 1).(*StateDecl)
		lo := len(st.vals)
		for range d.uint() {
			v, h := d.value(), uint64(0)
			if flag(v) != nil {
				h = d.fixed()
			}
			st.vals, st.hs = append(st.vals, v), append(st.hs, h)
		}
		m.vals, m.hs = st.vals[lo:len(st.vals):len(st.vals)], st.hs[lo:len(st.hs):len(st.hs)] // an append may move them: still right
		if m.wait = (waiting{}); at&1 == 1 {
			m.wait = d.waiting()
		}
	}
	st.flying = d.messages(st.flying[:0])
	if o := &st.order; c.ordered != nil {
		o.events, o.before, o.known, o.since = c.ordered, d.counts(o.before[:0]), d.counts(o.known[:0]), d.counts(o.since[:0])
	}
	st.sent = st.sent[:0]
	for n := d.uint(); n > 0; n-- {
		st.sent = append(st.sent, st.flying[d.uint()])
	}
	st.sent = d.messages(st.sent)
	clear(st.pending)
	if n := d.uint(); n > 0 {
		if st.pending == nil {
			st.pending = make(map[int]goingTo, n)
		}
		for range n {
			id := int(d.int())
			s, _ := c.val(d.uint()).(*StateDecl)
			st.pending[id] = goingTo{s, d.value()}
		}
	}
	st.count = d.int()
	return st
}

func (d *decoder) uint() uint64 {
	v, n := binary.Uvarint(d.b)
	d.b = d.b[n:]
	return v
}

func (d *decoder) int() int64 {
	v, n := binary.Varint(d.b)
	d.b = d.b[n:]
	return v
}

func (d *decoder) counts(lists [][]int64) [][]int64 {
	for range d.uint() {
		var l []int64
		if n := d.uint(); n > 0 {
			l = make([]int64, n)
			for i := range l {
				l[i] = d.int()
			}
		}
		lists = append(lists, l)
	}
	return lists
}

func (d *decoder) fixed() uint64 {
	v := binary.LittleEndian.Uint64(d.b)
	d.b = d.b[8:]
	return v
}

func (d *decoder) waiting() waiting {
	w := waiting{frames: make([]*frame, d.uint())}
	for i := range w.frames {
		fr := &frame{}
		fr.code, _ = d.c.val(d.uint()).(*code)
		fr.pc, fr.to, fr.locals = int(d.uint()), int(d.int()), d.values() //nolint:gosec // an index
		for range d.uint() {
			set := d.value() == BoolV(true)
			fr.iters = append(fr.iters, eachOf{elems: d.values(), set: set})
		}
		w.frames[i] = fr
	}
	mv := &w.move
	mv.phase, d.b = phase(d.b[0]), d.b[1:]
	mv.to, _ = d.c.val(d.uint()).(*StateDecl)
	mv.with, _ = d.c.val(d.uint()).(*FunDecl)
	mv.payload = d.value()
	return w
}

// messages appends the messages to out.
func (d *decoder) messages(out []message) []message {
	for n := d.uint(); n > 0; n-- {
		var m message
		m.to, m.n = int(d.int()), d.int()
		m.ev.name, _ = d.c.val(d.uint()).(string)
		m.ev.payload = d.value()
		out = append(out, m)
	}
	return out
}

func (d *decoder) value() Value {
	tag := d.b[0]
	d.b = d.b[1:]
	switch tag {
	case '0':
		return nil
	case 'n':
		return Null
	case 'i':
		return IntV(d.int())
	case 'T':
		return BoolV(true)
	case 'B':
		return BoolV(false)
	case 'f':
		return FloatV(math.Float64frombits(d.fixed()))
	case 's':
		n := d.uint()
		s := StrV(d.b[:n])
		d.b = d.b[n:]
		return s
	case 'c':
		v, _ := d.c.val(d.uint()).(Value)
		return v
	case 't':
		return &TupleV{Elems: d.values()}
	case 'r':
		ns, _ := d.c.val(d.uint()).([]string)
		return &TupleV{Names: ns, Elems: d.values()}
	case 'q':
		return &SeqV{Elems: d.values()}
	case 'S':
		s := &SetV{}
		d.keys(&s.ordered)
		return s
	case 'M':
		m := &MapV{}
		d.keys(&m.ordered)
		m.vals = d.values()
		return m
	}
	panic(fmt.Sprintf("internal error: can't decode tag %q", tag))
}

// keys adds the keys to o, still empty.
func (d *decoder) keys(o *ordered) {
	n := d.uint()
	if n == 0 {
		return
	}
	o.reserve(int(n)) //nolint:gosec // it was in memory
	for range n {
		o.add(d.value())
	}
}

func (d *decoder) values() []Value {
	n := d.uint()
	if n == 0 {
		return nil
	}
	out := make([]Value, n)
	for i := range out {
		out[i] = d.value()
	}
	return out
}
