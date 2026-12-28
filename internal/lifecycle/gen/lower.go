package gen

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"
	"sync"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

type gen struct {
	ground   *ground
	prog     *ssa.Program
	main     *ssa.Package
	own      map[string]bool         // packages whose code is translated
	std      map[string]bool         // Go's own, but for those
	libs     map[string]*ssa.Package // lib's, by name
	swapped  map[*ssa.Function]*ssa.Function
	extra    map[*ssa.Function]bool            // what only the library calls, see findGifts
	instead  map[*ssa.CallCommon]*ssa.Function // what calls in the model go to for what they do in the program, see locks.go
	joined   map[site]bool                     // whose goroutines others can tell
	only     *site                             // the one left out that is followed; nil: each, one at a time; the zero site: none
	most     int                               // goroutines of one kind at once, where nothing says how many there are
	requests int                               // at once
	inTime   bool                              // HTTP requests end by themselves
	work     bool                              // what is asked is whether main leaves others at work, see work.go
	src      *source
	says     map[string]map[int]string // the //pogo: comments, by file and line
	entries  []*entry
	enters   map[ssa.Value][]*ssa.Function // the methods they name, by the object
	back     map[int]bool                  // the steps that the program's own calls go on at; true: it says that they come back
	debug    bool
	keep     map[string]bool // forgotten places brought back, see forget.go

	c      *calls
	n      *needs
	fns    []*fn
	byFn   map[*ssa.Function]*fn
	steps  []string       // by number
	in     []int          // the function of each step
	now    int            // the function being written
	looks  map[int]string // by step: what a goroutine waits for before it
	lives  map[int][]int  // by step: the registers it reads
	where  map[int]token.Pos
	aparts []int // the first steps of the library calls that are functions of their own
	globs  map[ssa.Value]int
	types  []types.Type
	strs   map[string]int
	texts  int // those of them that are in order
	larges []constant.Value
	asked  map[string]*types.Func   // interface methods called
	ifaces []types.Type             // asserted
	sites  []site                   // by number
	past   map[*ssa.BasicBlock]bool // from where main doesn't come to the one site of only any more, once: it comes there only once
	once   bool
	near   map[site]bool // those main and the goroutines joined come to
	maxPhi int
	sizes  typeutil.Map
}

type fn struct {
	f     *ssa.Function
	id    int
	regs  map[ssa.Value]int
	n     int
	heads map[*ssa.BasicBlock]int
	end   int // the step that ends it where no branch says how
	defs  bool
	lead  int // how many defers it begins with that tell others it ended
	skel  int
}

const waitStep = 100000

// Model is a program's P model.
type Model struct {
	P      []byte
	Took   []string          // what it takes for granted: calls that return, loops that end
	sites  []site            // by number
	starts []string          // the program's lines, by site
	begins []string          // the functions that goroutines started there run, by site
	near   []site            // whose goroutines may be left out, started by main and those that aren't
	tells  []site            // whose goroutines tell others that they ended even if they are left out
	under  map[site]bool     // the sites that those of the site the part is about come to
	Kept   []string          // the data and branches in the model
	Forgot []string          // the data read but left out, by number
	Where  map[int]string    // the program's lines, by step
	quiet  map[string]bool   // the lines with a lock left out
	writes map[site][]string // the data that goroutines started at those in near change
	quits  []site            // whose goroutines, or those they start, may end the process
	leaves bool              // of the model with nothing brought back: main may leave a goroutine with work
}

// Program is a loaded Go program.
type Program struct {
	g        *gen
	most     int // goroutines of one kind at once
	requests int
	Debug    bool // the model says more of what it does
}

// Load loads the main package in dir and all it uses.
func Load(dir, pattern string, follow ...string) (*Program, error) {
	g, err := load(dir, pattern, follow)
	if err != nil {
		return nil, err
	}
	g.ground = &ground{}
	return &Program{g: g}, nil
}

// site is where goroutines start: a go statement, or a call that hands a library f.
type site struct {
	i ssa.CallInstruction
	f *ssa.Function
}

func (p *Program) at(s site) string {
	if s.i == nil {
		return "main"
	}
	return p.g.place(s.i.Pos())
}

// model is the program's model, with the goroutine started at only alone among those left out. Goroutines started at
// the sites joined stay in it with all others, and so do the forgotten data in keep.
func (p *Program) model(only *site, joined []site, keep []string) *Model {
	g := &gen{ground: p.g.ground, prog: p.g.prog, main: p.g.main, own: p.g.own, std: p.g.std, libs: p.g.libs, swapped: maps.Clone(p.g.swapped), inTime: p.g.inTime, most: p.most, requests: p.requests, work: p.g.work, says: p.g.says, enters: p.g.enters, src: p.g.src, only: only, instead: map[*ssa.CallCommon]*ssa.Function{}, joined: map[site]bool{}, keep: map[string]bool{}, debug: p.Debug}
	for _, s := range joined {
		g.joined[s] = true
	}
	for _, k := range keep {
		g.keep[k] = true
	}
	text := g.model()
	m := &Model{P: []byte(text), Took: g.granted(), Kept: g.why(), Forgot: make([]string, g.n.lastDim)}
	m.Where = map[int]string{}
	for i := range g.steps {
		m.Where[i] = g.said(i)
	}
	for k, i := range g.n.dims {
		m.Forgot[i-1] = g.n.describe(k)
	}
	m.quiet = map[string]bool{}
	for i, o := range g.n.locks.ops {
		if o.take && (g.n.silent(i) || g.n.locks.hollow[i]) {
			m.quiet[g.line(i.Pos())] = true
		}
	}
	m.sites = g.sites
	if g.work && len(joined)+len(keep) == 0 {
		m.leaves = slices.ContainsFunc(g.sites, g.canLose)
	}
	m.writes = map[site][]string{}
	if only != nil && only.i != nil {
		var from []*ssa.Function
		g.c.each(only.i, func(f *ssa.Function) { from = append(from, f) })
		m.under = g.c.sites(from, func(site) bool { return true })
	}
	for _, s := range g.sites {
		m.starts, m.begins = append(m.starts, p.at(s)), append(m.begins, g.begin(s))
		if slices.ContainsFunc(g.c.runs(s), g.n.quits) {
			m.quits = append(m.quits, s)
		}
		g.c.each(s.i, func(f *ssa.Function) {
			if x := g.byFn[f]; x != nil && x.skel != 0 && !g.isJoined(s) && !slices.Contains(m.tells, s) {
				m.tells = append(m.tells, s)
			}
		})
		if g.near[s] && !g.isJoined(s) {
			m.near = append(m.near, s)
			m.writes[s] = g.n.sames.writtenBy(s.i)
		}
	}
	return m
}

func (g *gen) model() string {
	g.back = map[int]bool{}
	g.byFn, g.looks, g.lives, g.where, g.globs = map[*ssa.Function]*fn{}, map[int]string{}, map[int][]int{}, map[int]token.Pos{}, map[ssa.Value]int{}
	g.strs, g.asked = map[string]int{}, map[string]*types.Func{}
	g.steps, g.in, g.now = []string{"", "unwind();"}, []int{0, 0}, 0
	var roots []*ssa.Function
	for _, name := range slices.Sorted(maps.Keys(g.libs)) {
		if f := g.libs[name].Func("init"); f != nil {
			roots = append(roots, f)
		}
	}
	start := g.main.Func("main")
	roots = append(roots, g.main.Func("init"), start)
	waits := []*ssa.Function{g.libs["context"].Func("Call")} // see waitsOutside
	if h := g.libs["http"]; h != nil {
		waits = append(waits, h.Func("Wait"))
	}
	waits = append(waits, g.doers()...)
	g.ground.once.Do(func() { g.ground.find(g, slices.Concat(roots, waits)) })
	g.c = g.ground.calls(g)
	g.n = g.findNeeds(g.c)
	g.findConsts()
	g.near = g.c.near()
	g.past = map[*ssa.BasicBlock]bool{}
	if g.only != nil && g.only.i != nil {
		var way []*ssa.BasicBlock
		way, g.once = g.c.once(*g.only)
		for _, b := range way {
			before := leadsTo(b)
			for _, o := range b.Parent().Blocks {
				if o != b && !before[o] {
					g.past[o] = true
				}
			}
		}
	}
	for _, f := range roots {
		if g.n.alive[f] || f == start {
			g.fn(f)
		}
	}
	for i := 0; i < len(g.fns); i++ {
		g.function(g.fns[i])
	}
	core := core
	if g.work {
		core = strings.ReplaceAll(core, "hot state Stopping", "state Stopping") // one that never ends keeps main from returning
	}
	if g.debug {
		core = strings.ReplaceAll(core, "//DEBUG ", "")
	}
	core = strings.Replace(core, "//CODE\n", g.code(roots), 1)
	core += limitScenarios()
	if g.only != nil && *g.only == (site{}) {
		for n, s := range g.sites {
			if g.near[s] && !g.isJoined(s) {
				core += fmt.Sprintf("scenario Left%d observes eLeft { start state A { on eLeft do (s: int) { if (s == %d) { goto B; } } } cold state B { ignore eLeft; } }\n", n, n)
			}
		}
	}
	return core
}

// ground is what all models of a program begin with: who calls whom, and what its libraries are given.
type ground struct {
	once    sync.Once
	c       *calls
	found   found
	swapped map[*ssa.Function]*ssa.Function
}

func (b *ground) find(g *gen, roots []*ssa.Function) {
	g.extra = map[*ssa.Function]bool{}
	for known := false; !known; {
		b.c = g.findCalls(roots)
		n := g.newNeeds(b.c)
		known = n.findGifts()
		b.found = n.found
	}
	b.swapped = maps.Clone(g.swapped)
}

// calls are those for the model g, which may change what a call calls.
func (b *ground) calls(g *gen) *calls {
	g.swapped = maps.Clone(b.swapped)
	c := *b.c
	c.g, c.to, c.ran = g, maps.Clone(b.c.to), map[ssa.CallInstruction][]*ssa.Function{}
	return &c
}

func (g *gen) fn(f *ssa.Function) *fn {
	x := g.byFn[f]
	if x == nil {
		if g.n.flow[f] == nil {
			panic("not found by reach: " + f.String())
		}
		x = &fn{f: f, id: len(g.fns) + 1, regs: map[ssa.Value]int{}, heads: map[*ssa.BasicBlock]int{}}
		g.byFn[f] = x
		g.fns = append(g.fns, x)
	}
	return x
}

// size is how many parts of a value of type t are in the model.
func (g *gen) size(t types.Type) int {
	if !g.n.wide(t) {
		return 1
	}
	if s, ok := g.sizes.At(t).(int); ok {
		return s
	}
	s := 0
	switch u := under(g.mapped(t)).(type) {
	case *types.Struct:
		for i := range u.NumFields() {
			s += g.fieldSize(u, i)
		}
	case *types.Array:
		s = int(min(u.Len(), 1<<20)) * g.elemSize(u.Elem())
	}
	g.sizes.Set(t, s)
	return s
}

func (g *gen) fieldSize(s *types.Struct, i int) int {
	return g.sizeAt(s.Field(i).Type(), fieldOf{g.n.id(s), i})
}

func (g *gen) elemSize(t types.Type) int { return g.sizeAt(t, elemOf{g.n.id(t)}) }

// sizeAt is the size of a value of type t in the place k.
func (g *gen) sizeAt(t types.Type, k any) int {
	if g.n.wide(t) {
		return g.size(t)
	}
	if g.n.has(k) {
		return 1
	}
	return 0
}

// whole is the size of a struct or array all parts of which are in the model, 0 of other types; less than 0: some aren't,
// see lacks in core.p.
func (g *gen) whole(t types.Type) int {
	if !g.n.wide(t) {
		return 0
	}
	if k := g.n.lacks(t); k > 0 {
		return -k
	}
	return max(1, g.size(t))
}

// offset is where field i of the struct t is, or -1.
func (g *gen) offset(t types.Type, i int) int {
	s, i := g.fieldAt(t, i)
	if s == nil || g.fieldSize(s, i) == 0 {
		return -1
	}
	o := 0
	for j := range i {
		o += g.fieldSize(s, j)
	}
	return o
}

func (g *gen) typ(t types.Type) int {
	t = g.mapped(t)
	for i, o := range g.types {
		if types.Identical(o, t) {
			return i + 1
		}
	}
	g.types = append(g.types, t)
	return len(g.types)
}

const zero, dunno, closes = "num(0)", "dunno()", "(k = 3, v = -1, o = 0)"

// global numbers the global variables, and what the library is given of a value.
func (g *gen) global(v ssa.Value) int {
	if g.globs[v] == 0 {
		g.globs[v] = len(g.globs) + 1
	}
	return g.globs[v]
}

func (g *gen) val(x *fn, v ssa.Value) string {
	switch c := v.(type) {
	case nil:
		return zero
	case *ssa.Const:
		return g.constant(c)
	case *ssa.Global:
		return fmt.Sprintf("(k = 1, v = -%d, o = 0)", g.global(g.ours(c)))
	case *ssa.Function:
		f := g.swap(c)
		if !g.hasBody(f) {
			return "outer()"
		}
		return fmt.Sprintf("(k = 3, v = %d, o = 0)", g.fn(f).id)
	case *ssa.Builtin:
		return "outer()"
	}
	if !g.n.vals[v] {
		return zero
	}
	return fmt.Sprintf("r(%d)", x.reg(v))
}

func (g *gen) constant(c *ssa.Const) string {
	if c.Value == nil {
		return zero
	}
	switch c.Value.Kind() {
	case constant.Bool:
		if constant.BoolVal(c.Value) {
			return "num(1)"
		}
		return zero
	case constant.String:
		if s := constant.StringVal(c.Value); s != "" {
			return g.text("\"" + s)
		}
		return zero
	default:
	}
	v := constant.ToInt(c.Value)
	if v.Kind() != constant.Int {
		return g.text(c.Value.ExactString())
	}
	if n, ok := constant.Int64Val(v); ok && n < large && n > -large {
		return fmt.Sprintf("num(%d)", n)
	}
	i, _ := slices.BinarySearchFunc(g.larges, v, compare)
	if constant.Sign(v) < 0 { // the least comes first
		i -= len(g.larges) + 1
	}
	return fmt.Sprintf("num(%d)", (large+max(i, -i))*constant.Sign(v))
}

// large is where numbers begin of which the model only knows the order. Texts are numbered in order too.
const large = 1000000

// findConsts finds those the program names.
func (g *gen) findConsts() {
	g.larges = nil
	texts := []string{}
	for _, f := range g.c.all {
		for ins := range instrs(f) {
			for _, o := range ins.Operands(nil) {
				if c, ok := (*o).(*ssa.Const); ok && c.Value != nil {
					if c.Value.Kind() == constant.String {
						texts = append(texts, constant.StringVal(c.Value))
					} else if v := constant.ToInt(c.Value); v.Kind() == constant.Int {
						if n, ok := constant.Int64Val(v); !ok || n >= large || n <= -large {
							g.larges = append(g.larges, v)
						}
					}
				}
			}
		}
	}
	slices.SortFunc(g.larges, compare)
	g.larges = slices.CompactFunc(g.larges, func(a, b constant.Value) bool { return compare(a, b) == 0 })
	slices.Sort(texts)
	for _, s := range slices.Compact(texts) {
		if s != "" {
			g.text("\"" + s)
		}
	}
	g.texts = len(g.strs)
}

func compare(a, b constant.Value) int { return constant.Sign(constant.BinaryOp(a, token.SUB, b)) }

func (g *gen) text(s string) string {
	if g.strs[s] == 0 {
		g.strs[s] = 1 + len(g.strs)
	}
	return fmt.Sprintf("(k = 6, v = %d, o = 0)", g.strs[s])
}

func (x *fn) reg(v ssa.Value) int {
	if e, ok := v.(*ssa.Extract); ok {
		return x.reg(e.Tuple) + e.Index
	}
	if r, ok := x.regs[v]; ok {
		return r
	}
	r := x.n
	x.regs[v] = r
	x.n += width(v)
	return r
}

// all are the numbers of its registers.
func (x *fn) all() (out []int) {
	for i := range x.n {
		out = append(out, i)
	}
	return out
}

func width(v ssa.Value) int {
	if t, ok := v.Type().(*types.Tuple); ok {
		return max(1, t.Len())
	}
	return 1
}

// dst is the register for part i of v, or -1 when nobody reads it.
func (g *gen) dst(x *fn, v ssa.Value, i int) int {
	if v == nil || !g.n.wantsPart(v, i) {
		return -1
	}
	return x.reg(v) + i
}

// edge is where a block goes on.
type edge struct {
	to   *ssa.BasicBlock // nil: the end
	pred int             // which of its predecessors this is, or -1
}

func (g *gen) edges(b *ssa.BasicBlock) []edge {
	last := b.Instrs[len(b.Instrs)-1]
	if _, ok := last.(*ssa.If); ok && !g.n.branch[b] {
		a := g.n.flow[b.Parent()].after[b.Index]
		if a < 0 {
			return []edge{{nil, -1}}
		}
		to := b.Parent().Blocks[a]
		return []edge{{to, slices.Index(to.Preds, b)}}
	}
	var out []edge
	for i, s := range b.Succs {
		out = append(out, edge{s, predOf(b, i)})
	}
	return out
}

// predOf is which of the ways into its block number k of those after p is.
func predOf(p *ssa.BasicBlock, k int) int {
	s := p.Succs[k]
	i := slices.Index(s.Preds, p)
	if k == 1 && p.Succs[0] == s {
		i += 1 + slices.Index(s.Preds[i+1:], p)
	}
	return i
}

// inModel: the instruction does something there.
func (g *gen) inModel(ins ssa.Instruction) bool {
	if g.n.kept(ins) {
		return true
	}
	v, ok := ins.(ssa.Value)
	return ok && g.n.vals[v]
}

func (x *fn) uses(g *gen, ins ssa.Instruction, into map[int]bool) {
	var use func(v ssa.Value)
	use = func(v ssa.Value) {
		if g.n.vals[v] {
			into[x.reg(v)] = true
		}
		if m, ok := v.(*ssa.MakeInterface); ok {
			if c, ok := ins.(ssa.CallInstruction); ok && (isCore(orNil(c.Common().StaticCallee())) || g.c.of(c).outside) {
				use(m.X)
			}
		}
	}
	for _, o := range ins.Operands(nil) {
		use(*o)
	}
	if c, ok := ins.(ssa.CallInstruction); ok {
		for _, w := range g.n.written(c) {
			use(w.v)
		}
	}
}

func orNil(f *ssa.Function) *ssa.Function {
	if f == nil {
		return &ssa.Function{}
	}
	return f
}

// liveness is which registers something still reads after each instruction, and at the start of each block.
func (x *fn) liveness(g *gen) (map[ssa.Instruction]map[int]bool, map[*ssa.BasicBlock]map[int]bool) {
	in, live := map[*ssa.BasicBlock]map[int]bool{}, map[ssa.Instruction]map[int]bool{}
	for more := true; more; {
		more = false
		for _, b := range slices.Backward(x.f.Blocks) {
			cur := map[int]bool{}
			for _, e := range g.edges(b) {
				if e.to == nil {
					continue
				}
				maps.Copy(cur, in[e.to])
				for _, ins := range e.to.Instrs {
					if p, ok := ins.(*ssa.Phi); ok && g.n.vals[p] && !g.n.missing(merged{p}) {
						if e.pred >= 0 && g.n.vals[p.Edges[e.pred]] {
							cur[x.reg(p.Edges[e.pred])] = true
						}
						if e.to.Dominates(b) && isInt(p.Type()) && goesUp(p) {
							for _, v := range g.n.bounds(p).with {
								if g.n.vals[v] {
									cur[x.reg(v)] = true
								}
							}
						}
					}
				}
			}
			for _, ins := range slices.Backward(b.Instrs) {
				live[ins] = maps.Clone(cur)
				if _, ok := ins.(*ssa.Extract); ok {
					continue
				}
				if v, ok := ins.(ssa.Value); ok && g.n.vals[v] {
					for i := range width(v) {
						delete(cur, x.reg(v)+i)
					}
				}
				_, phi := ins.(*ssa.Phi)
				_, ret := ins.(*ssa.Return)
				_, br := ins.(*ssa.If)
				if !phi && (ret || g.inModel(ins)) && (!br || g.n.branch[b]) {
					x.uses(g, ins, cur)
				}
			}
			if len(cur) != len(in[b]) {
				in[b], more = cur, true
			}
		}
	}
	return live, in
}

func list(m map[int]bool) []int { return slices.Sorted(maps.Keys(m)) }

// writer writes the steps of one function.
type writer struct {
	*gen
	x    *fn
	b    *ssa.BasicBlock
	pc   int
	text strings.Builder
	live map[ssa.Instruction]map[int]bool
	in   map[*ssa.BasicBlock]map[int]bool
}

func (w *writer) p(format string, a ...any) { fmt.Fprintf(&w.text, format+" ", a...) }
func (w *writer) end(next int) {
	w.steps[w.pc] = w.text.String()
	w.text.Reset()
	w.pc = next
}

func (g *gen) function(x *fn) {
	g.now = x.id
	defer func() { g.now = 0 }()
	for _, p := range x.f.Params {
		x.reg(p)
	}
	for _, p := range x.f.FreeVars {
		x.reg(p)
	}
	w := &writer{gen: g, x: x}
	w.live, w.in = x.liveness(g)
	seen := map[*ssa.BasicBlock]bool{}
	todo := []*ssa.BasicBlock{x.f.Blocks[0]}
	if x.f.Recover != nil {
		todo = append(todo, x.f.Recover)
	}
	for ins := range instrs(x.f) {
		switch i := ins.(type) {
		case *ssa.Defer:
			x.defs = x.defs || g.inModel(i)
		case *ssa.Call: // what the body of a loop over a function defers
			x.defs = x.defs || builtin(&i.Call) == "ssa:deferstack" && g.n.vals[i]
		}
	}
	x.end = g.step("")
	for len(todo) > 0 {
		b := todo[0]
		todo = todo[1:]
		if seen[b] {
			continue
		}
		seen[b] = true
		x.head(g, b, w)
		for _, e := range g.edges(b) {
			if e.to != nil {
				todo = append(todo, e.to)
			}
		}
	}
	g.steps[x.end] = "ret(default(seq[tVal]));"
	if x.defs {
		g.steps[x.end] = fmt.Sprintf("undo(%s, %s);", to(x.end), to(g.step("ret(default(seq[tVal]));")))
	}
	g.lives[x.end] = nil
	for _, b := range x.f.Blocks {
		if seen[b] {
			w.block(b)
		}
	}
	g.leading(x)
}

func (x *fn) head(g *gen, b *ssa.BasicBlock, w *writer) int {
	if h, ok := x.heads[b]; ok {
		return h
	}
	h := g.step("")
	x.heads[b] = h
	m := map[int]bool{}
	maps.Copy(m, w.in[b])
	for _, ins := range b.Instrs {
		if p, ok := ins.(*ssa.Phi); ok && g.n.vals[p] && !g.n.missing(merged{p}) {
			m[x.reg(p)] = true
		}
	}
	g.lives[h] = list(m)
	return h
}

// leading finds the defers a function begins with that tell others it ended: wg.Done() and close(done).
func (g *gen) leading(x *fn) {
	var calls []string
	for _, ins := range x.f.Blocks[0].Instrs {
		d, ok := ins.(*ssa.Defer)
		if !ok {
			if _, isVal := ins.(ssa.Value); isVal && !g.n.kept(ins) {
				continue
			}
			break
		}
		c := d.Common()
		f := closes
		if builtin(c) != "close" {
			s := g.callee(c)
			if s == nil || s.String() != "(*"+libPath+"sync.WaitGroup).Done" {
				break
			}
			f = g.val(x, s)
		}
		of := g.path(x, c.Args[0])
		if of == "" {
			break
		}
		calls = append(calls, fmt.Sprintf("arg(%s); call(%s, -1, 0, NEXT, false);", of, f))
	}
	x.lead = len(calls)
	if x.lead == 0 {
		return
	}
	all := x.all()
	x.skel = g.step("fr.pc = 0;")
	for _, c := range calls {
		g.lives[x.skel] = all
		x.skel = g.step(strings.ReplaceAll(c, "NEXT", to(x.skel)))
	}
	g.lives[x.skel] = all
}

// path is v said by the function's parameters and what it captured, or "".
func (g *gen) path(x *fn, v ssa.Value) string {
	switch y := v.(type) {
	case *ssa.Parameter, *ssa.FreeVar:
		if g.n.vals[v] {
			return g.val(x, v)
		}
	case *ssa.Global:
		return g.val(x, v)
	case *ssa.FieldAddr:
		if in, o := g.path(x, y.X), g.offset(deref(y.X.Type()), y.Field); in != "" && o >= 0 {
			return fmt.Sprintf("add(%s, %d)", in, o)
		}
	case *ssa.UnOp:
		if in := g.path(x, y.X); y.Op == token.MUL && in != "" && !g.n.wide(y.Type()) {
			return fmt.Sprintf("ld(%s)", in)
		}
	case *ssa.ChangeType:
		return g.path(x, y.X)
	}
	return ""
}
