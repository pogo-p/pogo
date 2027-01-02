package p

import (
	"cmp"
	"encoding/binary"
	"fmt"
	"hash/maphash"
	"maps"
	"math"
	"slices"
	"sync"
)

// Fair cycles. The depth-first search sees a cycle only where its path returns to itself, and such a cycle can be
// unfair while two that share a state are fair together. So a search that closed a cycle a hot state may be on, and
// found no bug, runs again and keeps its graph, as the first does where choices are fair by value: a spec can stay hot for good when a strongly connected part of it has
// a hot state, no step into a cold one, and moves every machine that is enabled all over it.

// graph is a search's states and the steps between them. Each worker logs those it comes to; join numbers them.
type graph struct {
	mu   sync.Mutex
	logs []*graphLog

	graphLists
	nodes []graphNode
	slots []int32 // the numbers of nodes plus 1, by fingerprint; 0: empty
	edges []graphEdge
	first []int // node n's steps out are edges[first[n]:first[n+1]]

	part  []int32 // by node: the part it is in, of those looked at
	parts int32
	order []int32 // by node, for components
	low   []int32
	orig  []int32 // lifted: the node of the graph each is one of
}

// graphNode is a state, and the one that first reached it.
type graphNode struct {
	fp, from uint64 // from: 0 at the start
	choices  int32  // made in the step from there
	kind     int32
	ren      int32 // its machines' renaming when it was first reached
}

type graphEdge struct {
	node, mover    int32
	step, choices  int32 // step: in steps
	fromRen, toRen int32 // the renamings of the states it was taken between, as they were then
}

// same says a step to the same state is the same for a cycle through it.
func (e *graphEdge) same(o *graphEdge) bool {
	return e.mover == o.mover && e.step == o.step && e.fromRen == o.fromRen && e.toRen == o.toRen
}

// graphLog is one worker's part of a graph, in records without pointers: a search makes millions.
type graphLog struct {
	graphLists
	nodes chunks[graphNode]
	edges chunks[loggedEdge]
	pack  int // the edges to drop repeats at; 0: a state is explored once, so there are none
	buf   []byte
	ints  []int
}

type loggedEdge struct {
	from, to uint64
	graphEdge
}

// graphLists are what nodes and edges share, by index; few differ.
type graphLists struct {
	stepAt  map[stepKind]int32
	steps   []stepKind
	fairs   listTable[int] // each fair choice's place, the value taken and its offer, as indexes below
	offers  listTable[uint64]
	places  map[fairKey]int
	keys    []fairKey
	choices listTable[int]
	enabled listTable[int]
	kindAt  map[stateKind]int32
	kinds   []stateKind
	rens    listTable[int]   // canonical renamings; 0: none
	values  map[uint64]Value // fair choices' values that hold machines, by hash
	seed    maphash.Seed
}

// stepKind is what matters of a step for a cycle through it, but who makes it.
type stepKind struct {
	outcome
	fairs int32
}

// stateKind is what matters of a state for a cycle through it.
type stateKind struct {
	hot     uint64 // as pathStep's
	loops   bool   // some spec may come back to this state of its after a hot one
	enabled int32
}

// chunks is a list that grows without copying.
type chunks[T any] struct {
	full [][]T
	last []T
	n    int
}

func (c *chunks[T]) add(v T) {
	if len(c.last) == cap(c.last) {
		if c.last != nil {
			c.full = append(c.full, c.last)
		}
		c.last = make([]T, 0, min(max(64, 2*cap(c.last)), 1<<14))
	}
	c.last = append(c.last, v)
	c.n++
}

// take empties c, a chunk at a time.
func (c *chunks[T]) take(f func([]T)) {
	all := slices.Concat(c.full, [][]T{c.last})
	*c = chunks[T]{}
	for i, vs := range all {
		all[i] = nil
		f(vs)
	}
}

// listTable is a table of lists, each once.
type listTable[T any] struct {
	at    map[string]int32
	lists [][]T
}

func (t *listTable[T]) index(key []byte, list []T) int32 {
	i, ok := t.at[string(key)]
	if !ok {
		if t.at == nil {
			t.at = map[string]int32{}
		}
		i = int32(len(t.lists)) //nolint:gosec // memory runs out first
		t.at[string(key)] = i
		t.lists = append(t.lists, slices.Clone(list))
	}
	return i
}

func intsKey(b []byte, ns []int) []byte {
	for _, n := range ns {
		b = binary.AppendUvarint(b, uint64(n)) //nolint:gosec // ids and branches aren't negative
	}
	return b
}

// stepOf is the number in steps of a step that did o and made the fair choices fs.
func (g *graphLists) stepOf(o outcome, fs []fairPick) int32 {
	k := stepKind{o, g.fair(fs)}
	i, ok := g.stepAt[k]
	if !ok {
		if g.stepAt == nil {
			g.stepAt = map[stepKind]int32{}
		}
		i = int32(len(g.steps)) //nolint:gosec // memory runs out first
		g.stepAt[k] = i
		g.steps = append(g.steps, k)
	}
	return i
}

// fair is the number of fs in fairs.
func (g *graphLists) fair(fs []fairPick) int32 {
	var out []int
	for _, f := range fs {
		k := fairKey{f.pos, f.took}
		at, ok := g.places[k]
		if !ok {
			if g.places == nil {
				g.places = map[fairKey]int{}
			}
			at = len(g.keys)
			g.places[k] = at
			g.keys = append(g.keys, k)
		}
		var b []byte
		for _, v := range f.fair {
			b = binary.LittleEndian.AppendUint64(b, v)
		}
		out = append(out, at, int(g.offers.index(b, f.fair)))
	}
	return g.fairs.index(intsKey(nil, out), out)
}

// picks are the fair choices of the steps numbered i.
func (g *graphLists) picks(i int32) []fairPick {
	var out []fairPick
	for at := range slices.Chunk(g.fairs.lists[g.steps[i].fairs], 2) {
		k := g.keys[at[0]]
		out = append(out, fairPick{pos: k.pos, took: k.v, fair: g.offers.lists[at[1]]})
	}
	return out
}

func (g *graphLists) kind(k stateKind) int32 {
	i, ok := g.kindAt[k]
	if !ok {
		if g.kindAt == nil {
			g.kindAt = map[stateKind]int32{}
		}
		i = int32(len(g.kinds)) //nolint:gosec // memory runs out first
		g.kindAt[k] = i
		g.kinds = append(g.kinds, k)
	}
	return i
}

// log is a new worker's; once: it comes to each step once.
func (g *graph) log(seed maphash.Seed, once bool) *graphLog {
	l := &graphLog{}
	l.seed = seed
	l.rens.index(nil, nil)
	if !once {
		l.pack = 1 << 16
	}
	g.mu.Lock()
	defer g.mu.Unlock()
	g.logs = append(g.logs, l)
	return l
}

// ren is the number of the renaming of s.
func (l *graphLog) ren(s *pathStep) int32 {
	l.buf = intsKey(l.buf[:0], s.ren)
	return l.rens.index(l.buf, s.ren)
}

// taken is the number of the choices of trail.
func (l *graphLog) taken(trail []branch) int32 {
	l.ints = values(l.ints[:0], trail)
	l.buf = intsKey(l.buf[:0], l.ints)
	return l.choices.index(l.buf, l.ints)
}

// state logs s, which no worker came to before, reached from the path's last state, if any.
func (l *graphLog) state(from *pathStep, s *pathStep, trail []branch) {
	on := s.enabled
	if s.ren != nil {
		on = slices.Clone(on)
		for i, id := range on {
			on[i] = s.ren[id]
		}
	}
	on = slices.Sorted(slices.Values(on))
	ren := l.ren(s) // before l.buf holds on
	l.buf = intsKey(l.buf[:0], on)
	n := graphNode{fp: s.fp, ren: ren, kind: l.kind(stateKind{hot: s.hot, loops: s.loops, enabled: l.enabled.index(l.buf, on)})}
	if from != nil {
		n.from = from.fp
		trail = trail[from.trailAt:]
	}
	n.choices = l.taken(trail)
	l.nodes.add(n)
}

// step logs the step from the path's last state to s, if a cycle may go through it.
func (l *graphLog) step(from, s *pathStep, trail []branch) {
	if !from.loops || !s.loops {
		return
	}
	fairs := from.fair
	if slices.ContainsFunc(fairs, func(f fairPick) bool { return f.as != nil }) {
		fairs = slices.Clone(fairs)
		for i, f := range fairs {
			if f.as != nil {
				fairs[i] = *f.as
			}
		}
	}
	l.edges.add(loggedEdge{from: from.fp, to: s.fp,
		graphEdge: graphEdge{mover: int32(renamed(from.mover, from.ren)), //nolint:gosec // machine ids fit
			step: l.stepOf(from.did, fairs), choices: l.taken(trail[from.trailAt:]),
			fromRen: l.ren(from), toRen: l.ren(s)}})
	if l.pack > 0 && l.edges.n >= l.pack {
		l.dedupe()
		l.pack = max(l.pack, 2*l.edges.n)
	}
}

// dedupe drops the steps logged before.
func (l *graphLog) dedupe() {
	all := make([]loggedEdge, 0, l.edges.n)
	l.edges.take(func(es []loggedEdge) { all = append(all, es...) })
	slices.SortFunc(all, func(a, b loggedEdge) int {
		return cmp.Or(cmp.Compare(a.from, b.from), cmp.Compare(a.to, b.to), cmp.Compare(a.mover, b.mover), cmp.Compare(a.step, b.step),
			cmp.Compare(a.fromRen, b.fromRen), cmp.Compare(a.toRen, b.toRen))
	})
	all = slices.CompactFunc(all, func(a, b loggedEdge) bool {
		return a.from == b.from && a.to == b.to && a.same(&b.graphEdge)
	})
	l.edges = chunks[loggedEdge]{last: all, n: len(all)}
}

// join puts the logs together, emptying them.
func (g *graph) join() {
	nodes := 0
	for _, l := range g.logs {
		nodes += l.nodes.n
	}
	g.nodes = make([]graphNode, 0, nodes)
	size := 64
	for 3*size < 4*(nodes+1) {
		size *= 2
	}
	g.slots = make([]int32, size)
	g.first = make([]int, nodes+1)
	g.rens.index(nil, nil)
	g.values = map[uint64]Value{}
	if len(g.logs) > 0 {
		g.seed = g.logs[0].seed
	}
	for _, l := range g.logs {
		choices := make([]int32, len(l.choices.lists)) // the log's numbers -> the graph's
		for i, vs := range l.choices.lists {
			choices[i] = g.choices.index(intsKey(nil, vs), vs)
		}
		kinds := make([]int32, len(l.kinds))
		for i, k := range l.kinds {
			on := l.enabled.lists[k.enabled]
			k.enabled = g.enabled.index(intsKey(nil, on), on)
			kinds[i] = g.kind(k)
		}
		rens := make([]int32, len(l.rens.lists))
		for i, vs := range l.rens.lists {
			rens[i] = g.rens.index(intsKey(nil, vs), vs)
		}
		maps.Copy(g.values, l.values)
		steps := make([]int32, len(l.steps))
		for i, k := range l.steps {
			steps[i] = g.stepOf(k.outcome, l.picks(int32(i))) //nolint:gosec // as stepOf
		}
		l.nodes.take(func(ns []graphNode) {
			for _, n := range ns {
				if at := g.slot(n.fp); *at == 0 {
					n.choices, n.kind, n.ren = choices[n.choices], kinds[n.kind], rens[n.ren]
					g.nodes = append(g.nodes, n)
					*at = int32(len(g.nodes)) //nolint:gosec // memory runs out first
				}
			}
		})
		for _, es := range append(l.edges.full, l.edges.last) {
			for i := range es {
				e := &es[i]
				e.step, e.choices, e.fromRen, e.toRen = steps[e.step], choices[e.choices], rens[e.fromRen], rens[e.toRen]
			}
		}
	}
	edges := 0
	for _, l := range g.logs { // how many steps out each has, then where they start
		for _, es := range append(l.edges.full, l.edges.last) {
			edges += len(es)
			for _, e := range es {
				g.first[g.node(e.from)]++
			}
		}
	}
	at := 0
	for i, n := range g.first {
		g.first[i] = at
		at += n
	}
	g.edges = make([]graphEdge, edges)
	end := slices.Clone(g.first)
	for _, l := range g.logs {
		l.edges.take(func(es []loggedEdge) {
			for _, e := range es {
				from := g.node(e.from)
				e.node = g.node(e.to)
				if out := g.edges[g.first[from]:end[from]]; !slices.ContainsFunc(out, func(o graphEdge) bool {
					return o.node == e.node && o.same(&e.graphEdge)
				}) {
					g.edges[end[from]] = e.graphEdge
					end[from]++
				}
			}
		})
	}
	for n := range g.nodes { // the room repeats left
		for i := end[n]; i < g.first[n+1]; i++ {
			g.edges[i].node = -1
		}
	}
	g.logs = nil
}

// slot is where fp's number is, or goes.
func (g *graph) slot(fp uint64) *int32 {
	mask := uint64(len(g.slots) - 1) //nolint:gosec // a length
	for i := fp & mask; ; i = (i + 1) & mask {
		if n := g.slots[i]; n == 0 || g.nodes[n-1].fp == fp {
			return &g.slots[i]
		}
	}
}

func (g *graph) node(fp uint64) int32 { return *g.slot(fp) - 1 }

// out are the steps out of n.
func (g *graph) out(n int32) []graphEdge {
	es := g.edges[g.first[n]:g.first[n+1]]
	for len(es) > 0 && es[len(es)-1].node < 0 {
		es = es[:len(es)-1]
	}
	return es
}

func (g *graph) kindOf(n int32) *stateKind { return &g.kinds[g.nodes[n].kind] }

// fairCycle is a walk from the start into a fair hot cycle and round it, as the choices to make and the steps they
// take; bug is nil when there is none.
func (g *graph) fairCycle(specs []*MachineDecl) (script []int, steps int, bug *bugError) {
	g.join()
	for i, d := range specs {
		if i >= 64 || !d.live() {
			continue
		}
		if part, in, n := g.fairSpec(1 << i); part != nil {
			script, steps = g.walk(part, in)
			return script, steps, &bugError{msg: fmt.Sprintf("liveness: %s can loop forever through hot states without a cold one: "+
				"a fair cycle through %d states", d.Name, n)}
		}
	}
	return nil, 0, nil
}

// fairSpec is a part a fair run can go round that keeps the spec with bit spec hot, and its size.
func (g *graph) fairSpec(spec uint64) ([]int32, inside, int) {
	all, in := g.whole(spec)
	if len(g.rens.lists) < 2 { // no machines changed places
		part, in := g.fairPart(all, in)
		return part, in, len(part)
	}
	for _, part := range g.components(all, in) {
		inner := g.only(part, in)
		if !inner.hot(part) {
			continue
		}
		l := g.lift(part, inner)
		if found, _ := l.fairPart(l.whole(spec)); found != nil {
			for i, n := range found {
				found[i] = l.orig[n]
			}
			slices.Sort(found)
			states := len(found)
			found = slices.Compact(found)
			return found, g.only(found, in), states
		}
	}
	return nil, inside{}, 0
}

// whole is all of g, to look for cycles in.
func (g *graph) whole(spec uint64) ([]int32, inside) {
	n := len(g.nodes)
	g.part, g.order, g.low, g.parts = make([]int32, n), make([]int32, n), make([]int32, n), 0
	all := make([]int32, n)
	for i := range all {
		all[i] = int32(i) //nolint:gosec // as join
	}
	return all, inside{g: g, spec: spec}
}

// only is in with no states but part's.
func (g *graph) only(part []int32, in inside) inside {
	g.parts++
	for _, n := range part {
		g.part[n] = g.parts
	}
	in.id = g.parts
	return in
}

// inside is a part of the graph still looked at: states where the spec may be hot again, and steps that don't cool it.
type inside struct {
	g     *graph
	spec  uint64         // its bit
	id    int32          // its states' in graph.part
	owing map[turns]bool // steps left out
}

// turns is a kind of step, and who makes it.
type turns struct{ mover, step int32 }

func (in inside) has(n int32) bool {
	k := in.g.kindOf(n)
	return in.g.part[n] == in.id && k.loops
}

func (in inside) keeps(e *graphEdge) bool {
	return in.has(e.node) && in.g.steps[e.step].cooled&in.spec == 0 && !in.owing[turns{e.mover, e.step}]
}

// hot says the spec is hot in one of ns, the states of in, or in a step between them.
func (in inside) hot(ns []int32) bool {
	return slices.ContainsFunc(ns, func(n int32) bool { return in.g.kindOf(n).hot&in.spec != 0 }) || slices.ContainsFunc(ns, func(n int32) bool {
		return slices.ContainsFunc(in.g.out(n), func(e graphEdge) bool {
			return in.g.steps[e.step].heated&in.spec != 0 && in.keeps(&e)
		})
	})
}

// fairPart is a strongly connected part of ns, the states of in, with a hot state that a fair run can go round, and
// what is left in it.
func (g *graph) fairPart(ns []int32, in inside) ([]int32, inside) {
	for _, part := range g.components(ns, in) {
		inner := g.only(part, in)
		if !inner.hot(part) {
			continue
		}
		moved, made, enabled := map[int]bool{}, map[turns]bool{}, map[int32]bool{}
		for _, n := range part {
			enabled[g.kindOf(n).enabled] = true
			out := g.out(n)
			for i := range out {
				if e := &out[i]; inner.keeps(e) {
					if !g.steps[e.step].open {
						moved[int(e.mover)] = true
					}
					made[turns{e.mover, e.step}] = true
				}
			}
		}
		always := slices.Clone(g.enabled.lists[g.kindOf(part[0]).enabled])
		for i := range enabled {
			always = slices.DeleteFunc(always, func(id int) bool { return !slices.Contains(g.enabled.lists[i], id) })
		}
		if slices.ContainsFunc(always, func(id int) bool { return !moved[id] }) {
			continue // and in any part of it too
		}
		// a fair run that stays here can't keep offering what no step here takes: look again without such offers
		took := taken{}
		for i := range made {
			took.add(int(i.mover), g.picks(i.step))
		}
		owing := maps.Clone(in.owing)
		for i := range made {
			if took.owes(int(i.mover), g.picks(i.step)) {
				if owing == nil {
					owing = map[turns]bool{}
				}
				owing[i] = true
			}
		}
		if len(owing) == len(in.owing) {
			return part, inner
		}
		inner.owing = owing
		if p, k := g.fairPart(part, inner); p != nil {
			return p, k
		}
	}
	return nil, inside{}
}

// components are the strongly connected parts of ns, the states of in, that have a step inside (Tarjan's algorithm,
// without recursion).
func (g *graph) components(ns []int32, in inside) [][]int32 {
	type visit struct {
		n    int32
		next int
	}
	const unseen, done = 0, math.MaxInt32
	order, low := g.order, g.low // of discovery, then the lowest reached
	for _, n := range ns {
		order[n] = unseen
	}
	var parts [][]int32
	var stack []int32
	var calls []visit
	count := int32(0)
	enter := func(n int32) {
		count++
		order[n], low[n] = count, count
		stack = append(stack, n)
		calls = append(calls, visit{n: n})
	}
	for _, root := range ns {
		if order[root] != unseen || !in.has(root) {
			continue
		}
		enter(root)
		for len(calls) > 0 {
			c := &calls[len(calls)-1]
			n, out := c.n, g.out(c.n)
			if c.next < len(out) {
				e := &out[c.next]
				c.next++
				if !in.keeps(e) {
					continue
				}
				switch {
				case order[e.node] == unseen:
					enter(e.node)
				case low[e.node] != done:
					low[n] = min(low[n], order[e.node])
				}
				continue
			}
			calls = calls[:len(calls)-1]
			l := low[n]
			if l == order[n] {
				i := len(stack) - 1
				for stack[i] != n {
					i--
				}
				for _, m := range stack[i:] {
					low[m] = done
				}
				if len(stack)-i > 1 || slices.ContainsFunc(out, func(e graphEdge) bool { return e.node == n && in.keeps(&e) }) {
					parts = append(parts, slices.Clone(stack[i:]))
				}
				stack = stack[:i]
			}
			if len(calls) > 0 && l != order[n] {
				up := calls[len(calls)-1].n
				low[up] = min(low[up], l)
			}
		}
	}
	return parts
}

// walk goes from the start to part, then round it through its states and steps kept: all of them, unless machines
// change places on the way, as the steps out of a state are known only with its machines as they first were.
func (g *graph) walk(part []int32, in inside) (script []int, steps int) {
	take := func(choices int32) { script = append(script, g.choices.lists[choices]...) }
	way := []int32{part[0]}
	for n := &g.nodes[part[0]]; n.from != 0; n = &g.nodes[way[len(way)-1]] {
		way = append(way, g.node(n.from))
	}
	steps = len(way) - 1
	for _, n := range slices.Backward(way) {
		take(g.nodes[n].choices) // at the start: those a monitor's start made
	}
	at := part[0]
	follow := func(es []graphEdge) {
		for _, e := range es {
			take(e.choices)
			steps++
			at = e.node
		}
	}
	most := steps + maxWalk
	for _, n := range part {
		for _, e := range g.out(n) {
			if steps < most && g.follows(n, &e, in) {
				if to, ok := g.route(at, n, in); ok {
					follow(append(to, e))
				}
			}
		}
	}
	back, _ := g.route(at, part[0], in)
	follow(back)
	return script, steps
}

// maxWalk bounds a trace's way round a part: past it, the trace shows only some of the cycle.
const maxWalk = 2000

// follows says a walk can take e, a step out of n that in keeps.
func (g *graph) follows(n int32, e *graphEdge, in inside) bool {
	return in.keeps(e) && e.fromRen == g.nodes[n].ren && e.toRen == g.nodes[e.node].ren
}

// route is the shortest way a walk can take from a to b, if there is one.
func (g *graph) route(a, b int32, in inside) ([]graphEdge, bool) {
	type arrival struct {
		from int32
		e    graphEdge
	}
	came := map[int32]arrival{a: {from: -1}}
	for queue := []int32{a}; len(queue) > 0; queue = queue[1:] {
		n := queue[0]
		if n == b {
			var out []graphEdge
			for c := came[n]; c.from >= 0; c = came[c.from] {
				out = append(out, c.e)
			}
			slices.Reverse(out)
			return out, true
		}
		for _, e := range g.out(n) {
			if _, ok := came[e.node]; !ok && g.follows(n, &e, in) {
				came[e.node] = arrival{n, e}
				queue = append(queue, e.node)
			}
		}
	}
	return nil, false
}

// live says spec d has a hot state, which no run may end in.
func (d *MachineDecl) live() bool {
	return !d.Scenario && slices.ContainsFunc(d.States, func(s *StateDecl) bool { return s.Hot })
}

// markLoops finds the states of specs that are hot or that a run may come back to after a hot one.
func (prog *Program) markLoops() {
	for _, d := range prog.Machines {
		if !d.Spec || !d.live() {
			continue
		}
		next := map[*StateDecl][]*StateDecl{}
		for _, s := range d.States {
			next[s] = d.targets(s)
		}
		for _, h := range d.States {
			if !h.Hot {
				continue
			}
			h.loops = true
			for s := range spread(next, h) {
				s.loops = s.loops || spread(next, s)[h]
			}
		}
	}
}

// targets are the states d may go to from s: by its handlers, or by any function of d, called or not.
func (d *MachineDecl) targets(s *StateDecl) []*StateDecl {
	fs := append(byName(d.Funs), s.Entry)
	var out []*StateDecl
	for _, t := range s.transitions() {
		if t.Target != nil {
			out = append(out, t.Target)
		}
		fs = append(fs, t.Fun)
	}
	for _, f := range fs {
		if f == nil || f.Body == nil {
			continue
		}
		eachStmt(f.Body, func(st Stmt) {
			if g, ok := st.(*GotoStmt); ok && g.Target != nil { // nil: an unknown state, in an editor
				out = append(out, g.Target)
			}
		})
	}
	return out
}

// loops says some spec is in a state that loops.
func (r *run) loops() bool {
	return slices.ContainsFunc(r.specs, func(m *machine) bool { return m.state.loops })
}
