package p

import (
	"cmp"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"hash/maphash"
	"math"
	"slices"
	"strconv"
	"sync"
	"sync/atomic"
)

// savedStates is how many of its path's last states a worker keeps saved. Of those before them it keeps one in as many,
// to bound a long path's memory; going back to one between two of those replays the steps since the earlier.
const savedStates = 64

// dfs is one worker's depth-first search of a subtree of schedules: each run goes back to a state on the last one's
// path, replays the choices up to the changed one, then takes the first branch of every new choice; a state already
// explored, in as few steps if they are bounded, ends the run.
type dfs struct {
	script []int    // choices the run replays
	trail  []branch // choices this run made
	root   int      // choices fixed for this subtree: the search never backtracks above them
	limit  []int    // limit[j] > 0: branches from limit[j] on at choice j were handed to other workers
	handed int      // deepest choice with branches handed to other workers in this subtree, -1 for none
	seen   *seenSet // nil when replaying a bug
	seed   maphash.Seed
	path   []pathStep // this run's states, for finding cycles; a prefix carries over from the last run
	onPath pathIndex
	at     int         // scheduling choices reached this run: path[at-1] is the current state
	buf    []byte      // hashing scratch
	saves  int         // savedStates; 0: save none, so every run starts afresh; -1, for tests: keep no hashes either
	spare  []*savedRun // of states off the path, for the next ones saved
	reduce bool        // explore one machine where its step is local: see local.go
	log    *graphLog   // nil: not kept
	rootAt int         // the steps to this subtree's root, -1 until there
	sym    bool        // machines of a kind are interchangeable: see alike.go
	alikes alikes
	acts   *actsOf // what machines may do, by state; nil: no step counts as apart
	habits habits
	read   slotSet // stillReads' scratch
	added  int     // states this worker was the first to reach
	goes   rounds
	walk   *walker         // nil: not a random walk
	stuck  map[uint64]bool // the search's
	unsure bool            // a cycle closed that is no bug alone, but may be part of one
	until  int             // replaying: the steps after which the run fails with ends
	ends   *bugError
}

// fairPick is one $$ or choose(values, fair) taken: a fair cycle takes each value it offers as fair there.
type fairPick struct {
	pos  Pos
	took uint64    // the value's hash; $$: 1 or 0
	fair []uint64  // of the values offered as fair
	as   *fairPick // with the state's machines renamed, for the graph; nil: the same
}

var bothWays = []uint64{0, 1} // a $$'s

// branch is a choice: way v of n was taken.
type branch struct {
	v, n int
	ids  []int // of the machines to move; nil: another choice
}

// name is what scripts call way v: a machine by its id, as the order to try them in may differ.
func (b branch) name(v int) int {
	if b.ids != nil {
		return b.ids[v]
	}
	return v
}

// pathStep is one state of the current run and the machine that moved out of it.
type pathStep struct {
	fp      uint64
	ren     []int  // the renaming fp is up to, by machine id; nil: none
	trailAt int    // choices made before this state: it depends on no later one
	hot     uint64 // bit i: spec i is in a hot state
	did     outcome
	loops   bool     // some spec is in a state that loops
	enabled []int    // machine ids that could move
	places  []uint64 // of each, for habits
	mover   int
	spread  bool       // some step of mover from here, or one handed to another worker, needs the other machines' too
	aside   bool       // some step of mover from here is apart: see apart.go
	led     bool       // its last step, or local steps after it, led to a state that may lead back here, as far as is known
	on      bool       // one before it didn't
	fair    []fairPick // the step out of this state's fair choices
	saved   *savedRun  // nil: not kept
}

// rewind cuts the path to the states that come before the script's changed last choice.
func (d *dfs) rewind() {
	changed := len(d.script) - 1
	k := len(d.path)
	for k > 0 && d.path[k-1].trailAt > changed {
		k--
	}
	d.drop(k)
}

// back takes r, the last run, to the path's last saved state, for the next run to go on from; with none, the next run
// starts afresh and back is false.
func (d *dfs) back(r *run) bool {
	for i := len(d.path) - 1; i >= 0; i-- {
		if s := d.path[i]; s.saved != nil {
			r.load(s.saved, i)
			d.trail, d.at = d.trail[:s.trailAt], i // the choices up to there are still the last run's
			return true
		}
	}
	d.trail, d.at = d.trail[:0], 0
	return false
}

// save keeps r, at the current state, dropping what savedStates leaves out.
func (d *dfs) save(r *run) {
	i := d.at - 1
	if d.saves <= 0 || d.path[i].saved != nil {
		return
	}
	var s *savedRun
	if n := len(d.spare); n > 0 {
		s, d.spare = d.spare[n-1], d.spare[:n-1]
	} else {
		s = &savedRun{}
	}
	r.save(s)
	d.path[i].saved = s
	if old := i - d.saves; old > 0 && old%d.saves != 0 {
		d.unsave(&d.path[old])
	}
}

// unsave drops what is saved of s: only s has it, so the next state saved takes its room.
func (d *dfs) unsave(s *pathStep) {
	if s.saved != nil {
		clear(s.saved.machines)
		d.spare, s.saved = append(d.spare, s.saved), nil
	}
}

// drop takes path states from k on off the path. Every schedule out of them has been explored, unless some were
// handed to other workers, so they are recorded as finished.
func (d *dfs) drop(k int) {
	for i := len(d.path) - 1; i >= k; i-- { // the last first, as all that came of a state is finished before it is
		s := &d.path[i]
		if e := d.onPath.slot(s.fp); e.at == i+1 {
			*e = pathSlot{}
		}
		if d.seen != nil && d.seen.ends && s.trailAt > d.handed && s.trailAt >= d.root && (d.acts == nil || !s.owes()) {
			d.seen.finish(s.fp, i)
		}
		d.unsave(s)
	}
	clear(d.path[k:])
	d.path = d.path[:k]
}

// pathIndex finds a path's states by fingerprint: open addressing, half of it empty. The path's last state leaves it first,
// so emptying its slot leaves the others where slot looks for them.
type pathIndex []pathSlot

type pathSlot struct {
	fp uint64
	at int // 1 + where the first state with fp is in the path; 0: empty
}

// slot is the one that has fp, or the empty one to put it in.
func (x pathIndex) slot(fp uint64) *pathSlot {
	mask := uint64(len(x) - 1) //nolint:gosec // a power of two
	for i := fp & mask; ; i = (i + 1) & mask {
		if e := &x[i]; e.at == 0 || e.fp == fp {
			return e
		}
	}
}

func (e *pathSlot) add(fp uint64, at int) {
	if e.at == 0 { // else a replay goes round a cycle
		*e = pathSlot{fp, at}
	}
}

// place is fp's slot, until the path grows, with room for it.
func (d *dfs) place(fp uint64) *pathSlot {
	if 2*len(d.path) >= len(d.onPath) {
		d.onPath = make(pathIndex, max(1<<6, 2*len(d.onPath)))
		for i := range d.path { // in the path's order, as they leave it in reverse
			d.onPath.slot(d.path[i].fp).add(d.path[i].fp, i+1)
		}
	}
	return d.onPath.slot(fp)
}

// replaying is true while the run retraces the path kept from the last run: the step under way is unchanged.
func (d *dfs) replaying() bool { return d.at < len(d.path) }

func (d *dfs) choose(n int) int { return d.take(branch{n: n}) }

// take is the way b takes: the script's, or the first.
func (d *dfs) take(b branch) int {
	if b.n == 1 { // not a branch: recording it would only lengthen replays
		return 0
	}
	if i := len(d.trail); i < len(d.script) {
		if b.v = d.script[i]; b.ids != nil {
			b.v = slices.Index(b.ids, b.v)
		}
	} else if d.walk != nil {
		b.v = d.walk.rng.IntN(b.n)
	}
	d.trail = append(d.trail, b)
	return b.v
}

// start points d at a new subtree: the schedules that begin with root.
func (d *dfs) start(root []int) {
	d.drop(0) // the last subtree's states
	d.script, d.root, d.limit, d.handed, d.rootAt = root, len(root), d.limit[:0], -1, -1
}

// goesOn says a run past most steps goes on: each state is explored once, and its way from the subtree's root is short
// next to the states found, so it is a big model's and not one that grows for ever.
func (d *dfs) goesOn(steps, most int) bool {
	if d.seen == nil || !d.seen.once {
		return false
	}
	own := steps - d.rootAt
	return d.rootAt < 0 || own < most || 2*own < d.added
}

// bound is how many branches of choice j this worker explores itself.
func (d *dfs) bound(j int) int {
	if j < len(d.limit) && d.limit[j] > 0 {
		return min(d.trail[j].n, d.limit[j])
	}
	return d.trail[j].n
}

// advance makes the next run take the next untried branch of the deepest choice with one; false when the subtree is
// done.
func (d *dfs) advance() bool {
	k := len(d.path) - 1
	for j := len(d.trail) - 1; j >= d.root; j-- {
		for at := d.owner(k, j); k > at; k-- {
			d.leave(k)
		}
		if d.settled(k, j) {
			continue
		}
		if b := d.trail[j]; b.v+1 < d.bound(j) {
			same := min(len(d.script), j)                                              // the run followed the script
			d.script = append(values(d.script[:same], d.trail[same:j]), b.name(b.v+1)) // which is this worker's own
			d.limit = d.limit[:min(len(d.limit), j+1)]                                 // limits below j belonged to the subtree just finished
			return true
		}
	}
	return false
}

// values appends the branches taken in trail to dst, as scripts name them.
func values(dst []int, trail []branch) []int {
	for _, b := range trail {
		dst = append(dst, b.name(b.v))
	}
	return dst
}

// split hands the untried branches of the shallowest choice that has some to other workers, as subtree roots.
func (d *dfs) split() [][]int {
	for j := d.root; j < len(d.trail); j++ {
		b, n := d.trail[j], d.bound(j)
		if b.v+1 >= n {
			continue
		}
		k := d.owner(len(d.path)-1, j)
		if d.settled(k, j) { // or not known yet to need its others
			continue
		}
		if k >= 0 {
			d.path[k].spread = true
		}
		var roots [][]int
		for v := b.v + 1; v < n; v++ {
			roots = append(roots, append(values(make([]int, 0, j+1), d.trail[:j]), b.name(v)))
		}
		for len(d.limit) <= j {
			d.limit = append(d.limit, 0)
		}
		d.limit[j] = b.v + 1
		d.handed = max(d.handed, j)
		return roots
	}
	return nil
}

// next records the state before a scheduling choice and picks the machine to move, or nil to end the run: the state
// closes a cycle on this run's path (a liveness bug if the cycle is fair and keeps a spec hot), or an earlier run
// explored it (with at least as many steps left, if they are bounded).
func (d *dfs) next(r *run, steps int, enabled []*machine) *machine {
	if d.walk != nil {
		return d.wander(r, enabled)
	}
	d.at++
	if d.ends != nil && d.at > d.until {
		r.bug = d.ends
		return nil
	}
	switch {
	case d.replaying():
	case d.at == len(d.path): // the last kept state: steps out of it are new
		s := &d.path[d.at-1]
		s.fair, s.on = s.fair[:0], s.on || !s.led
	default:
		fp, ren := d.identify(r)
		s := newPathStep(r, fp, len(d.trail))
		if d.log != nil {
			s.ren, s.enabled = slices.Clone(ren), idsOf(enabled)
		}
		var from *pathStep
		if len(d.path) > 0 {
			from = &d.path[len(d.path)-1]
		}
		if d.rootAt < 0 && len(d.trail) >= d.root {
			d.rootAt = steps
		}
		log := d.log != nil && len(d.trail) >= d.root
		if log && from != nil {
			d.log.step(from, &s, d.trail)
		}
		explored, added, finished := false, true, false
		onPath := d.place(s.fp)
		if d.ends == nil && len(d.trail) >= len(d.script) { // states on the script's prefix were explored before
			if onPath.at > 0 {
				if r.bug = d.hotCycle(r, d.path[onPath.at-1:]); r.bug == nil {
					d.unsure = d.unsure || r.loops()
					r.endless("it returned to a state it was in")
				}
				return nil
			}
			if d.seen != nil {
				explored, added, finished = d.seen.visit(s.fp, steps)
			}
		}
		if from != nil && (!explored || finished) {
			from.led = false
		}
		if added {
			d.added++
		}
		if log && added {
			d.log.state(from, &s, d.trail)
		}
		if explored {
			return nil
		}
		if d.reduce {
			s.places = r.localFirst(enabled, ren != nil)
		}
		s.enabled = idsOf(enabled)
		d.path = append(d.path, s)
		onPath.add(s.fp, len(d.path))
	}
	d.save(r)
	s := &d.path[d.at-1]
	m := d.pick(r, s.enabled)
	if s.mover != m.id {
		s.mover, s.spread, s.aside, s.on = m.id, false, false, false
	}
	return m
}

// pick chooses the machine to move of those enabled, by id: the one in the middle of P's step, if there is one.
func (d *dfs) pick(r *run, enabled []int) *machine {
	if r.only != nil {
		return r.only
	}
	return r.machines[enabled[d.take(branch{n: len(enabled), ids: enabled})]-1]
}

// identify is the fingerprint of r's state, and the renaming it is up to.
func (d *dfs) identify(r *run) (fp uint64, ren []int) {
	if d.sym && r.hasCopies() {
		return r.canonical()
	}
	return r.fingerprint(), nil
}

// stepped notes what the step that m just took did, and whether it needs the other machines' explored too.
func (d *dfs) stepped(r *run, m *machine) {
	s := &d.path[d.at-1]
	s.did = r.did
	s.did.heated &^= s.hot              // known already, and steps that differ in nothing else are one
	if d.walk != nil || d.replaying() { // which needs no more, or the rest is known
		return
	}
	s.led = true
	if d.reduce {
		d.habits.learn(s.places[slices.Index(s.enabled, m.id)], m, r.told)
	}
	switch {
	case !r.told.any() || s.spread:
	case len(s.enabled) > 1 && r.apart(m, r.told, r.before):
		s.aside = true
	default:
		s.spread = true
	}
}

// owner is the path state, k or one before it, that choice j was made in or in the step out of; -1: a monitor's start made it.
func (d *dfs) owner(k, j int) int {
	for k >= 0 && d.path[k].trailAt > j {
		k--
	}
	return k
}

// settled: choice j picked path state k's machine and its steps so far are local or apart, so no other machine needs a try.
func (d *dfs) settled(k, j int) bool {
	if !d.reduce || k < 0 {
		return false
	}
	s := &d.path[k]
	return s.trailAt == j && len(s.enabled) > 1 && !s.spread && (!s.aside || !s.round())
}

// round says each step of s's mover may lead back here. One that doesn't is enough: what the other machines do is found
// after it, and what they do with another step of the mover's after that step.
func (s *pathStep) round() bool { return s.led && !s.on }

// owes says only local steps from s were explored, and each may lead back here.
func (s *pathStep) owes() bool {
	return s.round() && !s.spread && !s.aside && len(s.enabled) > 1
}

// leave is called once path state k is done with.
func (d *dfs) leave(k int) {
	if k > 0 && d.path[k].owes() {
		d.path[k-1].led = true
	}
}

func idsOf(ms []*machine) []int {
	ids := make([]int, len(ms))
	for i, m := range ms {
		ids[i] = m.id
	}
	return ids
}

func newPathStep(r *run, fp uint64, trailAt int) pathStep {
	st := pathStep{fp: fp, trailAt: trailAt, loops: r.loops()}
	if r.only == nil { // else P's step goes on: only a choice in it shows the heat
		st.hot = r.hot()
	}
	return st
}

// fair records a fair choice in the step under way.
func (d *dfs) fair(f fairPick) {
	if d.at > 0 && !d.replaying() {
		s := &d.path[d.at-1]
		s.fair = append(s.fair, f)
	}
}

// fairChoice records choose(from, fair) taking took.
func (d *dfs) fairChoice(pos Pos, fair Value, from []Value, took Value) {
	if d.at == 0 || d.replaying() {
		return
	}
	pick := func(hash func(Value) uint64) fairPick {
		f := fairPick{pos: pos, took: hash(took)}
		vs, _ := elemsOf(fair)
		for _, v := range vs {
			if slices.ContainsFunc(from, func(x Value) bool { return Equal(x, v) }) { // one not offered can't be owed
				f.fair = append(f.fair, hash(v))
			}
		}
		return f
	}
	f := pick(func(v Value) uint64 {
		d.buf = appendValue(d.buf[:0], v)
		return maphash.Bytes(d.seed, d.buf)
	})
	if d.sym && d.log != nil {
		ren := d.path[d.at-1].ren
		as := pick(func(v Value) uint64 { return d.log.value(v, ren) })
		f.as = &as
	}
	d.fair(f)
}

// taken is the values fair choices took, by where: what says whether they were fair.
type taken map[turn]bool

// turn is a value machine by took: each machine's choices are fair on their own.
type turn struct {
	by int
	fairKey
}

type fairKey struct {
	pos Pos
	v   uint64
}

func (t taken) add(by int, fs []fairPick) {
	for _, f := range fs {
		t[turn{by, fairKey{f.pos, f.took}}] = true
	}
}

// owes says one of by's choices fs offers a value as fair that by never took there.
func (t taken) owes(by int, fs []fairPick) bool {
	return slices.ContainsFunc(fs, func(f fairPick) bool {
		return slices.ContainsFunc(f.fair, func(v uint64) bool { return !t[turn{by, fairKey{f.pos, v}}] })
	})
}

// hotCycle is a liveness bug when a spec is hot somewhere on the cycle and no step cools it (warm states keep the heat,
// as in random search) and the cycle is fair: every machine enabled in each of its states ends a step in it, and its fair
// choices take every value they owe. An unfair cycle is no bug.
func (d *dfs) hotCycle(r *run, cycle []pathStep) *bugError {
	var hot, cooled uint64
	for _, s := range cycle {
		hot |= s.hot | s.did.heated
		cooled |= s.did.cooled
	}
	if hot &^= cooled; hot == 0 {
		return nil
	}
	moved := map[int]bool{}
	always := map[int]int{} // machine id -> states it is enabled in
	took := taken{}
	for _, s := range cycle {
		if !s.did.open {
			moved[s.mover] = true
		}
		for _, id := range s.enabled {
			always[id]++
		}
		took.add(s.mover, s.fair)
	}
	if slices.ContainsFunc(cycle, func(s pathStep) bool { return took.owes(s.mover, s.fair) }) {
		return nil
	}
	for id, n := range always {
		if n == len(cycle) && !moved[id] {
			return nil
		}
	}
	for i, mon := range r.specs {
		if hot&(1<<i) != 0 {
			return &bugError{msg: fmt.Sprintf("liveness: %s can loop forever through hot states (now %s) without a cold one: a fair cycle of %d steps", mon, mon.state.Name, len(cycle))}
		}
	}
	return nil
}

// fingerprint hashes everything that decides what can happen next.
func (r *run) fingerprint() uint64 {
	b, n := r.dfs.buf[:0], 0 // the hashes of those so far, in b[:n]
	defer func() { r.dfs.buf = b }()
	for _, ms := range [][]*machine{r.monitors, r.machines} {
		for _, m := range ms {
			if !m.hashed || r.dfs.saves < 0 {
				b = m.appendAs(b[:n], nil)
				m.hash, m.hashed = maphash.Bytes(r.dfs.seed, b[n:]), true
			}
			b = binary.LittleEndian.AppendUint64(b[:n], m.hash)
			n = len(b)
		}
	}
	b = r.appendTable(b)
	return maphash.Bytes(r.dfs.seed, b)
}

// appendAs encodes m for the fingerprint, each machine renamed by ren (nil: as it is).
func (m *machine) appendAs(b []byte, ren []int) []byte {
	if b = m.appendSelf(b, ren); m.r.dfs.reduce && m.park == dead {
		return b
	}
	b = appendInt(b, len(m.inbox))
	for _, e := range m.inbox {
		b = appendString(b, e.name)
		b = appendValueAs(b, e.payload, ren)
	}
	return b
}

// appendSelf is appendAs without the inbox.
func (m *machine) appendSelf(b []byte, ren []int) []byte {
	b = append(b, byte(m.park)) //nolint:gosec // a handful of park states
	at := m.decl.part           // each kind and state has its own
	if m.state != nil {
		at = m.state.part
	}
	b = appendInt(b, at)
	if m.park.paused() {
		b = m.appendPlace(b)
	}
	m.eachOwn(func(v Value) { b = appendValueAs(b, v, ren) })
	return b
}

// appendPlace encodes where m is in its code.
func (m *machine) appendPlace(b []byte) []byte {
	b = append(b, byte(m.move.phase), strconv.FormatBool(m.r.only == m)[0])
	if mv := &m.move; mv.phase != handling {
		b = appendInt(b, mv.to.part)
		if mv.with != nil {
			b = appendInt(append(b, 'w'), mv.with.code[m.r.mode].id)
		}
	}
	b = appendString(b, m.out.ev.name)
	b = appendInt(b, len(m.frames))
	for _, fr := range m.frames {
		b = appendInt(appendInt(appendInt(b, fr.code.id), fr.code.goesOn(fr.pc)), fr.to)
	}
	return b
}

// eachOwn calls f with the values of m, but its inbox's, that may still be read, in an order that where m is fixes.
func (m *machine) eachOwn(f func(Value)) {
	reduce := m.r.dfs.reduce
	switch {
	case m.park == unstarted:
		f(m.payload)
		return
	case reduce && m.park == dead:
		return
	}
	m.eachVar(f)
	if m.park.paused() {
		m.eachHeld(reduce, f)
	}
}

// eachHeld calls f with the values m goes on with in the middle of a step; reduce: only those that may still be read.
func (m *machine) eachHeld(reduce bool, f func(Value)) {
	for i, fr := range m.frames {
		var w *reading
		if reduce {
			w = m.reading(i)
		}
		for j, v := range fr.locals {
			if i+1 < len(m.frames) && m.frames[i+1].to == j { // the call sets it
				continue
			}
			if reduce && !w.need[fr.pc].has(w.local(j)) {
				continue
			}
			f(v)
		}
		for _, it := range fr.iters {
			f(it.rest())
		}
	}
	if m.move.phase != handling {
		f(m.move.payload)
	}
	if m.out.to > 0 {
		f(m.r.machines[m.out.to-1].self)
	}
	if m.out.ev.payload != nil {
		f(m.out.ev.payload)
	}
}

// reading is what the code of m's frame i reads.
func (m *machine) reading(i int) *reading {
	return m.state.readings[readingOf{m.frames[i].code, i > 0 || m.move.phase != handling}]
}

// eachVar calls f with m's variables that may still be read.
func (m *machine) eachVar(f func(Value)) {
	read := m.stillReads()
	for i, v := range m.vars {
		if read == nil || read.has(i) {
			f(v)
		}
	}
}

// stillReads is the variables that m may read before it writes them; nil: all.
func (m *machine) stillReads() slotSet {
	d := m.r.dfs
	switch {
	case d == nil || !d.reduce || m.state == nil:
		return nil
	case !m.park.paused():
		return m.state.reads
	}
	if mv := &m.move; mv.phase == handling {
		d.read = append(d.read[:0], m.state.reads...)
	} else {
		d.read = append(d.read[:0], mv.to.readsIn...)
		if mv.phase == exiting && mv.with != nil {
			m.state.readings[readingOf{mv.with.code[checking], true}].back(0, d.read)
		}
	}
	for i, fr := range m.frames {
		m.reading(i).back(fr.pc, d.read)
	}
	return d.read
}

func appendInt(b []byte, n int) []byte {
	return binary.LittleEndian.AppendUint32(b, uint32(n)) //nolint:gosec // ids, positions and sizes fit
}

func appendString(b []byte, s string) []byte { return append(appendInt(b, len(s)), s...) }

// appendValue encodes v unambiguously: a type tag, then the contents.
func appendValue(b []byte, v Value) []byte { return appendValueAs(b, v, nil) }

// appendValueAs is appendValue with each machine id renamed by ren (nil: as it is), and a set's or map's keys
// holding machines then in the order of their encodings.
func appendValueAs(b []byte, v Value, ren []int) []byte {
	switch v := v.(type) {
	case nil: // a local before its var statement
		return append(b, 'x')
	case IntV:
		return binary.LittleEndian.AppendUint64(append(b, 'i'), uint64(v)) //nolint:gosec // bit pattern
	case BoolV:
		return append(b, 'b', strconv.FormatBool(bool(v))[0])
	case FloatV:
		return binary.LittleEndian.AppendUint64(append(b, 'f'), math.Float64bits(float64(v)))
	case StrV:
		return appendString(append(b, 's'), string(v))
	case NullV:
		return append(b, 'n')
	case EventV:
		return appendString(append(b, 'e'), string(v))
	case MachineV:
		return appendInt(append(b, 'm'), renamed(v.ID, ren))
	case EnumV:
		return appendInt(appendString(append(b, 'u'), v.Enum.Name), v.I)
	case *TupleV:
		b = appendInt(append(b, 't'), len(v.Elems))
		for i, e := range v.Elems {
			if v.Names != nil {
				b = appendString(b, v.Names[i])
			}
			b = appendValueAs(b, e, ren)
		}
		return b
	case *SeqV:
		return appendValues(append(b, 'q'), v.Elems, ren)
	case *SetV:
		if ren != nil && slices.ContainsFunc(v.keys, holdsMachine) {
			return appendEntries(append(b, 'S'), v.keys, nil, ren)
		}
		return appendValues(append(b, 'S'), v.keys, ren)
	case *MapV:
		if ren != nil && slices.ContainsFunc(v.keys, holdsMachine) {
			return appendEntries(append(b, 'M'), v.keys, v.vals, ren)
		}
		return appendValues(appendValues(append(b, 'M'), v.keys, ren), v.vals, ren)
	case ForeignV:
		return appendString(appendString(append(b, 'F'), v.Type), v.X.Key())
	}
	panic(fmt.Sprintf("internal error: can't encode %T", v))
}

func appendValues(b []byte, vs []Value, ren []int) []byte {
	b = appendInt(b, len(vs))
	for _, v := range vs {
		b = appendValueAs(b, v, ren)
	}
	return b
}

// seenSet is the states every worker has explored, by fingerprint, with the fewest steps each was reached in.
type seenSet struct {
	shards [64]struct { // first, so that the padding gives each its own cache line
		sync.Mutex
		stepsTable
		_ [24]byte
	}
	once bool   // explore each state once, however few steps a later run reaches it in
	live bool   // some spec has hot states: skip only finished states, so no worker misses a cycle
	ends bool   // finished states are marked: with live, or for steps apart
	grew func() // called now and then as states are added, to look at the memory used; may be nil
}

// unexplored is the steps of a state reached but not explored yet: counted, never skipped.
const unexplored = math.MaxUint32

// visit says whether fp, reached after steps, was already explored with at least as many steps left, if it is new, and if
// it is finished, where that is marked. With live set, a state still being explored is not skipped: it may be on another
// worker's path, and a cycle back to it must be seen.
func (s *seenSet) visit(fp uint64, steps int) (explored, added, finished bool) {
	explored, added = s.reach(fp, steps, !s.ends)
	return explored || !added && s.ends && !s.live, added, explored && s.ends
}

// finish records that every schedule out of fp, reached after steps, has been explored.
func (s *seenSet) finish(fp uint64, steps int) { s.reach(fp, steps, true) }

// reach says whether fp was already explored after at most steps, and records these if explored is set.
func (s *seenSet) reach(fp uint64, steps int, explored bool) (before, added bool) {
	after := uint32(min(steps, unexplored-1)) //nolint:gosec // capped
	if s.once {
		after = 0
	}
	sh := &s.shards[fp>>58] // the top bits: the table probes from the bottom ones
	sh.Lock()
	e, added := sh.find(fp)
	before = e.steps <= after
	if explored && !before {
		e.steps = after
	}
	look := added && sh.n%64 == 0 // every 4096 states or so, over the shards
	sh.Unlock()
	if look && s.grew != nil {
		s.grew()
	}
	return before, added
}

func (s *seenSet) len() int {
	n := 0
	for i := range s.shards {
		sh := &s.shards[i]
		sh.Lock()
		n += sh.n
		sh.Unlock()
	}
	return n
}

// stepsTable maps fingerprints to steps by open addressing: half a map's size, with nothing for the GC to scan.
type stepsTable struct {
	slots []stepsSlot
	n     int
}

// stepsSlot holds a fingerprint in halves, so that it takes 12 bytes and not 16; both 0: empty.
type stepsSlot struct{ lo, hi, steps uint32 }

// find is fp's slot, valid until the next find; a new one is added, unexplored.
func (t *stepsTable) find(fp uint64) (slot *stepsSlot, added bool) {
	if 4*(t.n+1) > 3*len(t.slots) {
		old := t.slots
		t.slots = make([]stepsSlot, max(1<<6, 2*len(old)))
		for _, o := range old {
			if o.lo|o.hi != 0 {
				*t.probe(o.lo, o.hi) = o
			}
		}
	}
	fp = max(fp, 1)
	lo, hi := uint32(fp), uint32(fp>>32) //nolint:gosec // its halves
	slot = t.probe(lo, hi)
	if slot.lo|slot.hi == 0 {
		*slot = stepsSlot{lo, hi, unexplored}
		t.n++
		added = true
	}
	return slot, added
}

// probe is the slot that holds lo and hi, or the empty one to put them in.
func (t *stepsTable) probe(lo, hi uint32) *stepsSlot {
	mask := uint32(len(t.slots) - 1) //nolint:gosec // a power of two
	for i := lo & mask; ; i = (i + 1) & mask {
		if e := &t.slots[i]; e.lo == lo && e.hi == hi || e.lo|e.hi == 0 {
			return e
		}
	}
}

// search shares an exhaustive search among workers: subtrees wait in a queue, and a worker that sees others idle
// splits its own subtree for them.
type search struct {
	prog *Program
	t    *TestDecl
	o    Options
	ctx  context.Context
	seed maphash.Seed
	once bool // each state is explored once
	seen *seenSet
	acts *actsOf // dfs.acts

	mu       sync.Mutex
	wake     *sync.Cond
	queue    [][]int // subtree roots
	idle     int
	hungry   atomic.Bool // a worker is waiting for work
	stopped  atomic.Bool // a bug, the schedule cap or cancellation ended the search
	finished bool        // every subtree was explored
	bug      *Bug

	graph  *graph // nil: not kept
	goes   rounds
	stuck  map[uint64]bool // by machine.goes: the pauses no way leads out of, once known; coming to one is a bug
	unsure atomic.Bool
	growth growth

	schedules, cut atomic.Int64
	satisfied      []atomic.Int64
	parts          []atomic.Int64 // activity coverage, by part; nil: not counted
}

// exhaust explores every schedule of t (or o.Schedules of them, when set) with o.Workers workers: to its end where that
// takes some 10 times o.MaxSteps, else up to o.MaxSteps.
func (prog *Program) exhaust(ctx context.Context, t *TestDecl, o Options) Result {
	if !o.FailOnMaxSteps {
		// a state reached again in fewer steps can only go further if some schedule is cut: try with none cut first
		deep := o
		deep.MaxSteps = 10 * o.MaxSteps
		if res := prog.passes(ctx, t, deep, true); res.Cut == 0 || res.Bug != nil || ctx.Err() != nil {
			return res
		}
	}
	o.NoReduce = true // the steps it takes first use up the bound
	return prog.passes(ctx, t, o, false)
}

// passes searches once, and again with the graph if a fair cycle may be made of several; once: each state is explored
// once, and the search ends at the first schedule cut.
func (prog *Program) passes(ctx context.Context, t *TestDecl, o Options, once bool) Result {
	if !prog.choosesFairly { // else nearly every search needs the graph
		if res, unsure := prog.search(ctx, t, o, nil, once); res.Bug != nil || !res.Complete || !unsure {
			return res
		}
	}

	g := &graph{}
	again, _ := prog.search(ctx, t, o, g, once)
	if again.Bug != nil || !again.Complete {
		return again
	}
	if script, steps, bug := g.fairCycle(t.Specs); bug != nil {
		s := &search{prog: prog, t: t, o: o, once: once}
		again.Bug = s.replay(script, maphash.MakeSeed(), bug, steps+1, steps)
	}
	return again
}

// search is one pass of exhaust, which keeps its graph in g if not nil; unsure says that a cycle it closed may be part of
// a fair one.
func (prog *Program) search(ctx context.Context, t *TestDecl, o Options, g *graph, once bool) (res Result, unsure bool) {
	s := &search{prog: prog, t: t, o: o, once: once, seed: maphash.MakeSeed(), graph: g}
	if res = s.run(ctx); res.Bug == nil && res.Complete && res.Cut == 0 {
		if stuck := s.goes.endless(); len(stuck) > 0 { // search again for a way there
			s = &search{prog: prog, t: t, o: o, once: once, seed: s.seed, stuck: stuck}
			res = s.run(ctx)
			res.Complete = false
		}
	}
	return res, s.unsure.Load()
}

func (s *search) run(ctx context.Context) Result {
	prog, t, o, g, once := s.prog, s.t, s.o, s.graph, s.once
	prog.deadMarked.Do(prog.markDead)
	ctx, cancel := context.WithCancelCause(ctx)
	defer cancel(nil)
	s.ctx, s.queue, s.satisfied = ctx, [][]int{nil}, make([]atomic.Int64, len(t.Scenarios))
	s.parts = prog.partCounts(o)
	s.wake = sync.NewCond(&s.mu)
	live := slices.ContainsFunc(t.Specs, (*MachineDecl).live)
	if !live && !o.NoReduce {
		s.acts = prog.findActs(t)
	}
	s.seen = &seenSet{live: live && g == nil, once: once} // the graph has every cycle
	s.seen.ends = s.seen.live || s.acts != nil
	if o.SearchMemory > 0 {
		s.seen.grew = func() {
			if pastMemory(o.SearchMemory) {
				cancel(errMemory)
			}
		}
	}
	stop := context.AfterFunc(ctx, func() { s.halt(nil) })
	defer stop()
	var wg sync.WaitGroup
	for range o.Workers {
		wg.Go(s.work)
	}
	wg.Wait()
	res := Result{Test: t.Name, Exhaustive: true, Schedules: int(s.schedules.Load()), Cut: int(s.cut.Load()),
		States: s.seen.len(), Bug: s.bug, Complete: s.finished, Coverage: coverage(t, s.satisfied),
		OutOfMemory: !s.finished && errors.Is(context.Cause(ctx), errMemory)}
	if !s.finished {
		res.Growth = s.growth.kinds()
	}
	res.Activity, res.Receives = prog.activity(t, s.parts)
	return res
}

var errMemory = errors.New("past Options.SearchMemory")

// symmetric: machines may change places. Searched by steps, a state may be explored under two names. And where a table
// names machines, restOfStep isn't the same for one that changes places.
func (s *search) symmetric() bool {
	return s.once && !s.o.NoReduce && !s.prog.tellsApart && (!s.prog.tablesName || s.o.pures == nil || !s.prog.hasRings())
}

// hasRings says a machine may go round a loop of gotos without an event.
func (prog *Program) hasRings() bool {
	return slices.ContainsFunc(prog.Machines, func(m *MachineDecl) bool {
		return !m.Spec && slices.ContainsFunc(m.States, func(s *StateDecl) bool { return s.rings })
	})
}

func (s *search) newDFS(seed maphash.Seed) *dfs {
	return &dfs{seed: seed, stuck: s.stuck, reduce: !s.o.NoReduce, acts: s.acts, sym: s.symmetric(), habits: habits{}}
}

// newRun is a run of the search's program driven by d.
func (s *search) newRun(d *dfs) *run {
	return &run{prog: s.prog, dfs: d, failCut: s.o.FailOnMaxSteps, pures: s.o.pures}
}

func (s *search) work() {
	d := s.newDFS(s.seed)
	d.seen, d.saves = s.seen, cmp.Or(s.o.saves, savedStates)
	if s.graph != nil {
		d.log = s.graph.log(s.seed, s.seen.once)
	}
	sat := make(tally, len(s.t.Scenarios))
	act := newHits(s.parts)
	var r *run
	var cut int64
	defer func() {
		sat.into(s.satisfied)
		act.into(s.parts)
		s.cut.Add(cut)
		if d.unsure {
			s.unsure.Store(true)
		}
		s.mu.Lock()
		s.goes.join(&d.goes)
		s.mu.Unlock()
	}()
	for {
		root, ok := s.take()
		if !ok {
			return
		}
		d.start(root)
		for !s.done() {
			d.rewind()
			if !d.back(r) {
				r = s.newRun(d)
				r.ctx = s.ctx
				act.attach(r)
				r.begin(s.t)
			}
			if r.schedule(s.o.MaxSteps); r.stopped {
				return
			}
			n := s.schedules.Add(1)
			if s.o.Schedules > 0 && n >= int64(s.o.Schedules) {
				s.halt(nil)
			}
			if n == walksAfter {
				s.walk()
			}
			if r.cut {
				if cut++; s.seen.once {
					s.halt(nil)
				}
			}
			sat.count(r)
			act.count(r)
			if r.bug != nil {
				most := r.steps
				if !r.cut { // the last step failed, and doesn't count yet
					most++
				}
				s.halt(s.replay(values(nil, d.trail), d.seed, r.bug, most, 0))
				break
			}
			if s.hungry.Load() || s.o.shares {
				s.give(d.split())
			}
			if !d.advance() {
				break
			}
		}
	}
}

// take waits for a subtree; false once the search is over.
func (s *search) take() ([]int, bool) {
	s.mu.Lock()
	defer s.mu.Unlock()
	for len(s.queue) == 0 && !s.stopped.Load() && !s.finished {
		s.idle++
		if s.idle == s.o.Workers { // nobody is left to split work: every subtree is done
			s.finished = true
			s.wake.Broadcast()
			break
		}
		s.hungry.Store(true)
		s.wake.Wait()
		s.idle--
	}
	if s.stopped.Load() || s.finished {
		return nil, false
	}
	root := s.queue[0]
	s.queue = s.queue[1:]
	s.hungry.Store(s.idle > 0 && len(s.queue) == 0)
	return root, true
}

func (s *search) give(roots [][]int) {
	if len(roots) == 0 {
		return
	}
	s.mu.Lock()
	s.queue = append(s.queue, roots...)
	s.hungry.Store(false)
	s.mu.Unlock()
	s.wake.Broadcast()
}

// halt ends the search, keeping the first bug reported.
func (s *search) halt(bug *Bug) {
	s.mu.Lock()
	if s.bug == nil && bug != nil { // a timeout's halt may come as run reads bug: no write then
		s.bug = bug
	}
	s.stopped.Store(true)
	s.mu.Unlock()
	s.wake.Broadcast()
}

func (s *search) done() bool { return s.stopped.Load() }

// replay re-runs the schedule that failed with bug from the start, with tracing on, for at most most steps.
func (s *search) replay(script []int, seed maphash.Seed, bug *bugError, most, until int) *Bug {
	d := s.newDFS(seed)
	d.script = script
	if until > 0 {
		d.until, d.ends = until, bug
	}
	return s.newRun(d).traced(s.t, max(s.o.MaxSteps, most), bug, "the failing schedule did not replay: "+bug.msg)
}
