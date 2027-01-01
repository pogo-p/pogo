package p

import (
	"cmp"
	"encoding/binary"
	"math/bits"
	"slices"
)

// A message is in its receiver's inbox as soon as it is sent, and P gives a machine the first one there that its state doesn't defer. A
// step here is a whole handler, where a run of P may go on with another machine at each send. So the order of the steps doesn't say which
// of two messages came first: the second machine may have sent one between two of the first one's. What does say so:
//   - a machine sends its messages one after the other, and what it took was sent before what it sends next;
//   - of the messages to a machine that it wouldn't have passed over, the one that it took came first.
// Steps that go against neither are those of some run, and each run's keep to both.

// arrivals is which messages in flight were sent before which, as far as the steps say, by count. All that came before one before another
// did too. A search keeps them once a trace needs them.
type arrivals struct {
	events []string  // those that the program sends
	before [][]int64 // before[i]: those sent before flying[i]
	known  [][]int64 // known[id-1]: those sent before all that machine id sends from now on
	since  [][]int64 // since[(id-1)*len(events)+k]: those sent before any events[k] to machine id from now on
}

// arrivals is for machines machines that go on from flying messages of whose order nothing is known.
func (v *verifier) arrivals(flying, machines int) *arrivals {
	a := &arrivals{events: v.s.sent}
	a.before, a.known, a.since = make([][]int64, flying), make([][]int64, machines), make([][]int64, machines*len(a.events))
	return a
}

// set makes a a copy of b; the lists are shared, as none is changed in place.
func (a *arrivals) set(b *arrivals) {
	a.events = b.events
	a.before, a.known, a.since = append(a.before[:0], b.before...), append(a.known[:0], b.known...), append(a.since[:0], b.since...)
}

// sent notes that machine from sent msg, the last in flight.
func (a *arrivals) sent(from int, msg message) {
	past := a.known[from-1]
	if k := slices.Index(a.events, msg.ev.name); k >= 0 {
		past = union(past, a.since[(msg.to-1)*len(a.events)+k])
	}
	a.before = append(a.before, past)
	a.known[from-1] = append(slices.Clip(past), msg.n)
}

// took notes that machine id took flying[at], or with at takesNull the null event, for which P comes past the whole inbox. All others to
// it that it doesn't pass over come later, those not sent yet too.
func (a *arrivals) took(id, at int, flying []message, passes func(ev string) bool) {
	past := a.known[id-1]
	if at >= 0 {
		past = a.before[at]
	}
	if len(past) > 0 {
		for i, o := range flying {
			if i == at || o.to != id || passes(o.ev.name) {
				continue
			}
			a.before[i] = union(a.before[i], past)
			a.each(func(l []int64) []int64 {
				if slices.Contains(l, o.n) {
					return union(l, past)
				}
				return l
			})
		}
		for k, ev := range a.events {
			if !passes(ev) {
				l := &a.since[(id-1)*len(a.events)+k]
				*l = union(*l, past)
			}
		}
	}
	if at < 0 {
		return
	}
	a.known[id-1] = union(a.known[id-1], past)
	a.before = slices.Delete(a.before, at, at+1)
	a.each(func(l []int64) []int64 {
		if k := slices.Index(l, flying[at].n); k >= 0 {
			return slices.Concat(l[:k], l[k+1:])
		}
		return l
	})
}

// each replaces each list by what do makes of it.
func (a *arrivals) each(do func(l []int64) []int64) {
	for _, lists := range [3][][]int64{a.before, a.known, a.since} {
		for i, l := range lists {
			lists[i] = do(l)
		}
	}
}

// made notes that machine by created machine id, which runs only now.
func (a *arrivals) made(by, id int) { a.known[id-1] = union(a.known[id-1], a.known[by-1]) }

func union(a, b []int64) []int64 {
	out := slices.Clip(a)
	for _, n := range b {
		if !slices.Contains(a, n) {
			out = append(out, n)
		}
	}
	return out
}

// passes says that the machine leaves ev in its inbox for one behind it.
func (m *xmachine) passes(ev string) bool {
	if m.wait.in() {
		return !m.wait.takes(ev)
	}
	t := m.state.On[ev]
	return t != nil && t.Kind == Defer
}

// behind says that one of flying, to machine id, which doesn't pass it, was sent before, where sent lists those that were.
func behind(flying []message, id int, sent []int64, passes func(ev string) bool) bool {
	return len(sent) > 0 && slices.ContainsFunc(flying, func(o message) bool {
		return o.to == id && slices.Contains(sent, o.n) && !passes(o.ev.name)
	})
}

// arrives notes that m, between steps, takes flying[at], or with at takesNull the null event, and whether P gives it another one first.
func (rp *replaying) arrives(m *machine, at int) {
	if rp.order == nil {
		return
	}
	passes := func(ev string) bool { return m.queued(ev) == Defer }
	sent := rp.order.known[m.id-1]
	if at >= 0 {
		sent = rp.order.before[at]
	}
	rp.early = rp.early || behind(rp.flying, m.id, sent, passes)
	rp.order.took(m.id, at, rp.flying, passes)
}

// sameOrder says that st.flying[i] and [j] came after, and before, the same others.
func (st *xstate) sameOrder(i, j int) bool {
	a, b := st.flying[i].n, st.flying[j].n
	same := func(l []int64) bool { return slices.Contains(l, a) == slices.Contains(l, b) }
	subset := func(l, of []int64) bool {
		return !slices.ContainsFunc(l, func(n int64) bool { return !slices.Contains(of, n) })
	}
	bi, bj := st.order.before[i], st.order.before[j]
	for k, l := range st.order.before {
		if k != i && k != j && !same(l) {
			return false
		}
	}
	apart := func(l []int64) bool { return !same(l) }
	return !slices.ContainsFunc(st.order.known, apart) && !slices.ContainsFunc(st.order.since, apart) && subset(bi, bj) && subset(bj, bi)
}

// ordering is appendOrder's scratch space.
type ordering struct {
	hs, key   []uint64
	sorted    []int // flying's indexes, by key
	rows, pos []int
}

// appendOrder appends what the run's state keeps of the order of its messages, each machine renamed by ren (nil: as it is). A message is
// named by its place among those in flight sorted by content, then by what came before and after: so mostly alike for states that are.
func (x *explorer) appendOrder(b []byte, ren []int) []byte {
	rp, o := x.rp, &x.fp.order
	if rp.order == nil {
		return b
	}
	n := len(rp.flying)
	o.hs, o.key, o.sorted = resize(o.hs, n), resize(o.key, n), resize(o.sorted, n)
	at := func(num int64) int { return slices.IndexFunc(rp.flying, func(m message) bool { return m.n == num }) }
	for i, m := range rp.flying {
		o.hs[i], o.sorted[i] = x.msgHash(m, ren), i
		o.key[i] = o.hs[i]
	}
	for i, l := range rp.order.before {
		for _, num := range l {
			j := at(num)
			o.key[i] += bits.RotateLeft64(o.hs[j], 17)
			o.key[j] += bits.RotateLeft64(o.hs[i], 29)
		}
	}
	o.rows = resize(o.rows, len(rp.order.known)) // the machines, in the order of their new ids
	for i, l := range rp.order.known {
		o.rows[renamed(i+1, ren)-1] = i
		for _, num := range l {
			o.key[at(num)] += bits.RotateLeft64(uint64(renamed(i+1, ren)), 41) //nolint:gosec // an id
		}
	}
	slices.SortStableFunc(o.sorted, func(i, j int) int { return cmp.Or(cmp.Compare(o.hs[i], o.hs[j]), cmp.Compare(o.key[i], o.key[j])) })
	place := resize(o.pos, n)
	for p, i := range o.sorted {
		place[i] = p
	}
	o.pos = place
	row := func(l []int64) {
		from := len(b) + 4
		b = binary.LittleEndian.AppendUint32(b, uint32(len(l))) //nolint:gosec // a size fits
		for _, num := range l {
			b = binary.LittleEndian.AppendUint32(b, uint32(place[at(num)])) //nolint:gosec // an index
		}
		sortUint32s(b[from:])
	}
	for _, i := range o.sorted {
		b = binary.LittleEndian.AppendUint64(b, o.hs[i])
		row(rp.order.before[i])
	}
	for _, i := range o.rows {
		row(rp.order.known[i])
		for k := range rp.order.events {
			row(rp.order.since[i*len(rp.order.events)+k])
		}
	}
	return b
}

// sortUint32s sorts the little-endian numbers in b: a few.
func sortUint32s(b []byte) {
	le := binary.LittleEndian
	for i := 4; i < len(b); i += 4 {
		for j := i; j > 0 && le.Uint32(b[j-4:]) > le.Uint32(b[j:]); j -= 4 {
			x, y := le.Uint32(b[j-4:]), le.Uint32(b[j:])
			le.PutUint32(b[j-4:], y)
			le.PutUint32(b[j:], x)
		}
	}
}

// inOrder are the commands that have step i go by P's inboxes, where the steps before it do: there are times at which the steps began, in
// order, and the messages were sent, those of a step one after the other, that give the machine what it takes first.
func (u *unrolling) inOrder(i int) []string {
	q, g, l := u.q, u.gs[i], u.labels[i]
	from := q.mark()
	if i == 0 {
		u.sentAt = q.freshFun([]string{sortInt}, sortReal, "sent at") // by the label's count
	}
	sentAt := func(count term) term { return app(u.sentAt, count) }
	chosen := func(step, h int) term { return eq(u.choices[step], intLit(int64(h))) }
	who, began := targetOf(l), q.fresh(sortReal, "began")
	u.began = append(u.began, began)
	if b := i - 1; b >= 0 {
		last := u.began[b]
		q.assume(app("<", last, began))
		for k := range u.width[b] {
			at := sentAt(plus(u.gs[b].count, k))
			q.assume(app("<", last, at))
			last = at
		}
	}
	for b := range i { // what this machine sent in step b, or its maker did before the new, came before this
		if n := u.width[b]; n > 0 {
			q.assume(implies(eq(targetOf(u.labels[b]), who), app("<", sentAt(plus(u.gs[b].count, n-1)), began)))
		}
		for h, picks := range u.picks[b] {
			for _, pk := range picks {
				if pk.made != nil {
					q.assume(implies(and(chosen(b, h), pk.pc, eq(pk.term, who), less(u.gs[b].count, pk.count)),
						app("<", sentAt(plus(pk.count, -1)), began)))
				}
			}
		}
	}
	var nulls, free []term // free: what has step i leave w in the inbox, or enter a state
	var passes []func(w term) term
	for h, c := range u.hs {
		if c.wait == nil && c.ev == "" {
			free = append(free, chosen(i, h))
			continue
		}
		if c.wait == nil && c.ev == nullEvent {
			nulls = append(nulls, chosen(i, h))
		}
		for _, ev := range append(u.v.s.events(), haltEvent) {
			switch t := c.s.on(ev); {
			case c.wait != nil && ev != haltEvent && !c.wait.always(ev): // halt stops a machine in a receive too
				other := not(c.wait.awaits(sel(g.fields[c.m][waitField], who), ev))
				passes = append(passes, func(w term) term { return and(chosen(i, h), isEvent(w, ev), other) })
			case c.wait == nil && t != nil && t.Kind == Defer:
				passes = append(passes, func(w term) term { return and(chosen(i, h), isEvent(w, ev)) })
			}
		}
	}
	null := q.define("Bool", "null", or(nulls...))
	q.assume(implies(not(null), app("<", sentAt(countOf(l)), began))) // the null event's label stands for none
	first := q.define(sortReal, "first", ite(null, began, sentAt(countOf(l))))
	for _, ws := range u.posts[:i] {
		for _, w := range ws {
			may := slices.Clone(free)
			for _, p := range passes {
				may = append(may, p(w))
			}
			q.assume(implies(and(inFlight(g, w), eq(targetOf(w), who), not(eq(countOf(w), countOf(l))), not(or(may...))),
				app("<", first, sentAt(countOf(w)))))
		}
	}
	return q.between(from, q.mark())
}
