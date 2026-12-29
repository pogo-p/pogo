package gen

import (
	"cmp"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Whether a loop ends may be up to what is outside the program, which is taken to answer every way some round. hope works
// out whether that is enough: whether the answers can make the loop end whatever else it asks.
type hope struct {
	s       *sames
	h       *here
	r       *round
	sure    bool                     // nothing outside is asked: the loop counts, or waits for the clock
	stay    bool                     // whether it can go round instead, for as long as the outside fails or brings nothing
	ask     *ssa.Call                // one that it goes by
	bars    map[*ssa.BasicBlock]bool // stay: the loop's branches that go by that
	fails   map[*ssa.Call]parts      // stay: what fails or brings nothing, in which results; without any it calls what does
	had     map[wish]bool
	by      *caller
	callers map[caller]*caller // each once, for had
	zeros   map[types.Type]*ssa.Const
}

type parts map[int]bool

// failing: a call may fail or bring nothing for ever; in: it is in the loop that this keeps from looking whether to stop, else
// this holds only where such a loop comes to it.
type failing struct {
	parts
	in bool
}

// keeps notes how the outside may keep o's loop from looking whether to stop.
func (o *hope) keeps() {
	n := o.s.n
	for b := range o.bars {
		n.flow[b.Parent()].spins[b.Index] = true
	}
	for c, ps := range o.fails {
		f := n.fails[c]
		if f == nil {
			f = &failing{parts: parts{}}
			n.fails[c] = f
		}
		maps.Copy(f.parts, ps)
		f.in = f.in || o.r.in[c.Block()]
	}
}

// wish is that v, or what a function returns, comes out as t says, called by by.
type wish struct {
	v  any
	t  test
	by *caller
}

// caller is how the loop comes to f. Without c it isn't followed any more.
type caller struct {
	c  *ssa.Call
	f  *ssa.Function
	up *caller
}

const mostCallers = 200

// test is what is asked of a value: how it compares with a constant, or whether it is true. The zero one holds only for what
// may be anything.
type test struct {
	op   token.Token
	with *ssa.Const
	want bool
}

// findSpins marks the branches of f's loops that nothing says will end.
func (s *sames) findSpins(f *ssa.Function) {
	fl := s.n.flow[f]
	for _, r := range fl.rounds {
		h := s.here(f, r.in)
		ask := func(sure, stay bool) *hope {
			return &hope{s: s, h: h, r: r, sure: sure, stay: stay, had: map[wish]bool{}, callers: map[caller]*caller{}, bars: map[*ssa.BasicBlock]bool{}, fails: map[*ssa.Call]parts{}, zeros: map[types.Type]*ssa.Const{}}
		}
		if ask(true, false).ends() {
			r.open = false
			continue
		}
		var on rest
		if !isLib(f) {
			on = s.restsOn(r)
		}
		if o := ask(false, true); on.stop && o.ends() {
			o.keeps()
		} else if o := ask(false, false); o.ends() {
			r.open = false
			s.n.hopes = append(s.n.hopes, o)
			continue
		} else if on.ask != nil {
			o.ask = on.ask
			s.n.hopes = append(s.n.hopes, o)
		}
		for _, b := range r.outs {
			fl.spins[b.Index] = true
		}
	}
	fl.follow(f)
}

// ends: the outside can have it that the loop is left, or with stay that it goes round again, whichever way the rest goes.
func (o *hope) ends() bool {
	return o.gets(o.r.head, func(p *ssa.BasicBlock, k int) (yes, known bool) {
		again := p.Succs[k] == o.r.head
		return again == o.stay, again || !o.r.in[p.Succs[k]]
	}, nil)
}

// rest is what the ways round a loop, and out of it, go by.
type rest struct {
	of   *round    // the loop
	stop bool      // whether another goroutine or the signal said to stop
	ask  *ssa.Call // of what is outside, if it doesn't look whether to stop first each round
}

func (s *sames) restsOn(r *round) (on rest) {
	looks := map[*ssa.BasicBlock]bool{}
	for _, b := range r.outs {
		x := rest{of: r}
		s.follow(cond(b), &x, map[any]bool{})
		on.stop, looks[b] = on.stop || x.stop, x.stop && x.ask == nil
		on.ask = cmp.Or(on.ask, x.ask)
	}
	again, by := false, rest{of: r} // without a look
	seen, todo := map[*ssa.BasicBlock]bool{}, []*ssa.BasicBlock{r.head}
	for ; len(todo) > 0; todo = todo[1:] {
		b := todo[0]
		if seen[b] || looks[b] {
			continue
		}
		seen[b] = true
		if len(b.Succs) == 2 {
			s.follow(cond(b), &by, map[any]bool{})
		}
		for _, t := range b.Succs {
			if again = again || t == r.head; r.in[t] {
				todo = append(todo, t)
			}
		}
	}
	if again {
		on.ask = cmp.Or(on.ask, by.ask)
	}
	return on
}

// follow adds what v is computed from.
func (s *sames) follow(v ssa.Value, on *rest, seen map[any]bool) {
	if v == nil || seen[v] {
		return
	}
	seen[v] = true
	switch x := v.(type) {
	case *ssa.Call:
		f := x.Call.StaticCallee()
		if f != nil && isCore(f) {
			if guesses(f) {
				on.ask = cmp.Or(on.ask, x)
			}
			return
		}
		pkg, name := called(&x.Call)
		pkg = strings.TrimPrefix(pkg, libPath)
		if pkg == "context" || (pkg == "sync/atomic" || pkg == "atomic" || pkg == "sync") && (strings.HasPrefix(name, "Load") || strings.HasPrefix(name, "CompareAndSwap")) {
			on.stop = true
			return
		}
		if builtin(&x.Call) == "len" {
			s.inMap(x.Call.Args[0], on, seen)
		}
		fs := s.n.c.of(x).fns
		if len(fs) > 0 && isLib(fs[0]) { // only what it is given, and whether it asks outside, matter
			in := rest{of: on.of}
			if pkg != "errors" {
				s.follow(x.Call.Value, &in, seen)
				s.into(fs, &in, seen)
			}
			if in.ask != nil {
				on.ask = cmp.Or(on.ask, x)
			}
			break
		}
		s.into(fs, on, seen)
		if len(fs) == 0 && builtin(&x.Call) == "" && (f == nil || !s.deaf(f) && !sameAgain(f)) {
			on.ask = cmp.Or(on.ask, x)
		}
	case *ssa.Select:
		on.stop = true
		return
	case *ssa.UnOp:
		switch x.Op {
		case token.ARROW:
			on.stop = true
			return
		case token.MUL:
			if k := s.n.pointsTo(x.X); k != nil {
				s.told(k, on.of.own(x.X), on, seen)
			}
		default:
		}
	case *ssa.Lookup:
		s.inMap(x.X, on, seen)
	case *ssa.Range:
		s.inMap(x.X, on, seen)
	case *ssa.Phi: // and by what one of its values is chosen
		for _, p := range x.Block().Preds {
			for _, d := range s.n.flow[x.Parent()].deps[p.Index] {
				if x.Block().Idom().Dominates(d) {
					s.follow(cond(d), on, seen)
				}
			}
		}
	}
	if i, ok := v.(ssa.Instruction); ok {
		for _, o := range i.Operands(nil) {
			s.follow(*o, on, seen)
		}
	}
}

// told adds what is written to k, which another goroutine may do to say stop. It is read from the object own, if not nil: what
// is written to another one, or before the loop, says nothing.
func (s *sames) told(k any, own *ssa.Alloc, on *rest, seen map[any]bool) {
	for _, w := range s.writes[s.n.root(k)] {
		st, _ := w.(*ssa.Store)
		before := false
		if own != nil && st != nil {
			switch to := base(st.Addr).(type) {
			case *ssa.Alloc, *ssa.Global:
				if to != ssa.Value(own) {
					continue
				}
				before = !on.of.in[w.Block()]
			}
		}
		on.stop = on.stop || !before && s.beside(w.Parent(), on.of.head.Parent())
		if st != nil {
			s.follow(st.Val, on, seen)
		}
	}
}

// own is the object that the address a is in, if r's function made it before r.
func (r *round) own(a ssa.Value) *ssa.Alloc {
	f := r.head.Parent()
	a = base(a)
	if v, ok := a.(*ssa.FreeVar); ok && v.Parent().Parent() == f {
		for ins := range instrs(f) { // only a closure called right there has it from this call of f
			if m, ok := ins.(*ssa.MakeClosure); ok && m.Fn == v.Parent() && direct(m) {
				a = m.Bindings[slices.Index(v.Parent().FreeVars, v)]
			}
		}
	}
	if o, ok := a.(*ssa.Alloc); ok && o.Parent() == f && !r.in[o.Block()] {
		return o
	}
	return nil
}

// inMap is told for what is in m, if that is a map.
func (s *sames) inMap(m ssa.Value, on *rest, seen map[any]bool) {
	if k := s.dict(m); k != nil {
		s.told(k, nil, on, seen)
	}
}

// into adds what the results of fs are computed from.
func (s *sames) into(fs []*ssa.Function, on *rest, seen map[any]bool) {
	for _, f := range fs {
		if seen[f] {
			continue
		}
		seen[f] = true
		for _, b := range f.Blocks {
			switch i := b.Instrs[len(b.Instrs)-1].(type) {
			case *ssa.Return:
				for _, r := range i.Results {
					s.follow(r, on, seen)
				}
			case *ssa.If:
				s.follow(i.Cond, on, seen)
			}
		}
	}
}

// gets: from b on the outside can have it that the way taken comes to where to says yes, whichever way
// the rest goes. Loops inside end: each is judged on its own.
func (o *hope) gets(b *ssa.BasicBlock, to func(p *ssa.BasicBlock, k int) (yes, known bool), ret func(*ssa.Return) bool) bool {
	good, seen, all := map[*ssa.BasicBlock]bool{}, map[*ssa.BasicBlock]bool{b: true}, []*ssa.BasicBlock{b}
	for i := 0; i < len(all); i++ {
		for k, s := range all[i].Succs {
			if _, known := to(all[i], k); !known && !seen[s] {
				seen[s], all = true, append(all, s)
			}
		}
	}
	var way func(p *ssa.BasicBlock, k int) bool
	way = func(p *ssa.BasicBlock, k int) bool {
		if yes, known := to(p, k); known {
			return yes
		}
		s := p.Succs[k]
		if noCase(s) {
			return true
		}
		if !s.Dominates(p) {
			return good[s]
		}
		r := o.s.n.flow[s.Parent()].roundAt(s)
		return !slices.ContainsFunc(r.outs, func(b *ssa.BasicBlock) bool {
			return !r.in[b.Succs[0]] && !way(b, 0) || !r.in[b.Succs[1]] && !way(b, 1)
		})
	}
	one := func(b *ssa.BasicBlock) bool {
		switch i := b.Instrs[len(b.Instrs)-1].(type) {
		case *ssa.Return:
			return ret != nil && ret(i)
		case *ssa.If:
			if slices.Contains(o.r.turns, b) {
				return !o.stay
			}
			x, not := plain(i.Cond)
			if is, ok := o.settled(b, func(y ssa.Value) bool { return alike(x, y) }); ok {
				return is != not && way(b, 0) || is == not && way(b, 1)
			}
			yes, no := way(b, 0), way(b, 1)
			if yes == no {
				return yes
			}
			if !o.may(i.Cond, test{want: yes}) {
				return false
			}
			if o.r.in[b] {
				o.bars[b] = true
			}
			return true
		case *ssa.Jump:
			return way(b, 0)
		}
		return !o.stay // the program ends
	}
	for more := true; more && !good[b]; {
		more = false
		for _, b := range all {
			if !good[b] && one(b) {
				good[b], more = true, true
			}
		}
	}
	return good[b]
}

// has: b runs each round, or is in what the loop calls.
func (o *hope) has(b *ssa.BasicBlock) bool { return b.Parent() != o.r.head.Parent() || o.r.in[b] }

// settled: what is asked was so asked on the way to b, with that answer.
func (o *hope) settled(b *ssa.BasicBlock, asked func(plain ssa.Value) bool) (is, ok bool) {
	for d := b.Idom(); d != nil && o.has(d); d = d.Idom() {
		if len(d.Succs) != 2 || d.Succs[0] == d.Succs[1] {
			continue
		}
		x, not := plain(cond(d))
		if !asked(x) {
			continue
		}
		for k, s := range d.Succs {
			if len(s.Preds) == 1 && s.Dominates(b) {
				return (k == 0) != not, true
			}
		}
	}
	return false, false
}

// stored is what v reads from a variable set just before, as results are where a function defers; or v.
func stored(v ssa.Value) ssa.Value {
	u, ok := v.(*ssa.UnOp)
	if !ok || u.Op != token.MUL {
		return v
	}
	a, ok := u.X.(*ssa.Alloc)
	if !ok || slices.ContainsFunc(*a.Referrers(), func(r ssa.Instruction) bool {
		s, store := r.(*ssa.Store)
		_, load := r.(*ssa.UnOp)
		return !load && (!store || s.Val == a)
	}) {
		return v
	}
	ins := u.Block().Instrs
	for i := slices.Index(ins, ssa.Instruction(u)) - 1; i >= 0; i-- {
		if s, ok := ins[i].(*ssa.Store); ok && s.Addr == a {
			return s.Val
		}
	}
	return v
}

// mayAt is may where b runs: there it may be known whether v is nil.
func (o *hope) mayAt(b *ssa.BasicBlock, v ssa.Value, t test) bool {
	v = stored(v)
	if t.with != nil && isNil(t.with) {
		is, ok := o.settled(b, func(x ssa.Value) bool {
			c, ok := x.(*ssa.BinOp)
			return ok && (c.Op == token.EQL || c.Op == token.NEQ) && c.X == v && isNil(c.Y)
		})
		if ok {
			return (t.op == token.EQL) == is == t.want
		}
	}
	return o.may(v, t)
}

// plain is v without its nots, != being that of ==.
func plain(v ssa.Value) (of ssa.Value, not bool) {
	for {
		u, ok := v.(*ssa.UnOp)
		if !ok || u.Op != token.NOT {
			break
		}
		v, not = u.X, !not
	}
	if b, ok := v.(*ssa.BinOp); ok && b.Op == token.NEQ {
		not = !not
	}
	return v, not
}

// alike: a and b, both plain, ask the same.
func alike(a, b ssa.Value) bool {
	if a == b {
		return true
	}
	x, ok1 := a.(*ssa.BinOp)
	y, ok2 := b.(*ssa.BinOp)
	is := func(t token.Token) token.Token {
		if t == token.NEQ {
			return token.EQL
		}
		return t
	}
	same := func(a, b ssa.Value) bool {
		c, ok1 := a.(*ssa.Const)
		d, ok2 := b.(*ssa.Const)
		return a == b || ok1 && ok2 && (c.Value == nil && d.Value == nil || c.Value != nil && d.Value != nil && c.Value.ExactString() == d.Value.ExactString())
	}
	return ok1 && ok2 && is(x.Op) == is(y.Op) && same(x.X, y.X) && same(x.Y, y.Y)
}

// may: the outside can have it that v is as t says.
func (o *hope) may(v ssa.Value, t test) bool {
	return o.wish(wish{v, t, o.by}, func() bool { return o.work(v, t) })
}

func (o *hope) wish(w wish, is func() bool) bool {
	r, ok := o.had[w]
	if !ok {
		o.had[w] = false
		r = is()
		o.had[w] = r
	}
	return r
}

// free: v may be anything.
func (o *hope) free(v ssa.Value) bool { return o.may(v, test{op: token.ILLEGAL}) && !isBool(v.Type()) }

func isBool(t types.Type) bool {
	b, ok := under(t).(*types.Basic)
	return ok && b.Info()&types.IsBoolean != 0
}

func (o *hope) work(v ssa.Value, t test) bool {
	if c, ok := v.(*ssa.Const); ok {
		return t.holds(c)
	}
	if t.with != nil && isBool(v.Type()) {
		return o.may(v, test{want: constant.BoolVal(t.with.Value) == (t.op == token.EQL) == t.want})
	}
	if o.s.neverNil(v) {
		return t.with != nil && isNil(t.with) && (t.op == token.NEQ) == t.want
	}
	if p, ok := v.(*ssa.Parameter); ok {
		return o.given(p, t)
	}
	i, ok := v.(ssa.Instruction)
	if !ok || !o.has(i.Block()) {
		return false
	}
	switch x := v.(type) {
	case *ssa.Phi:
		b := x.Block()
		up := b.Idom()
		if up == nil || !o.has(up) || slices.ContainsFunc(b.Preds, func(p *ssa.BasicBlock) bool { return b.Dominates(p) }) {
			return false
		}
		return o.gets(up, func(p *ssa.BasicBlock, k int) (yes, known bool) {
			switch s := p.Succs[k]; {
			case s == b:
				return o.mayAt(p, x.Edges[predOf(p, k)], t), true
			case !o.has(s):
				return true, true
			default:
				return false, s == o.r.head
			}
		}, nil)
	case *ssa.BinOp:
		return o.binary(x, t)
	case *ssa.UnOp:
		switch x.Op {
		case token.NOT:
			return o.may(x.X, test{want: !t.want})
		case token.MUL:
			return o.free(base(x.X))
		case token.ARROW:
			return false
		default:
		}
		return o.free(x.X)
	case *ssa.ChangeType:
		return o.may(x.X, t)
	case *ssa.ChangeInterface:
		return o.may(x.X, t)
	case *ssa.Convert:
		if o.stay {
			return o.empty(x, x.X, t)
		}
		return o.free(x.X)
	case *ssa.TypeAssert:
		return o.free(x.X)
	case *ssa.Field:
		return o.free(x.X)
	case *ssa.Index:
		return o.free(x.X)
	case *ssa.Lookup:
		return o.free(x.X)
	case *ssa.Call:
		return o.call(x, 0, t)
	case *ssa.Extract:
		switch of := x.Tuple.(type) {
		case *ssa.Call:
			return o.call(of, x.Index, t)
		case *ssa.TypeAssert:
			return o.free(of.X)
		case *ssa.Lookup:
			return o.free(of.X)
		}
	}
	return false
}

// base is the object that the address a is in.
func base(a ssa.Value) ssa.Value {
	for {
		switch x := a.(type) {
		case *ssa.FieldAddr:
			a = x.X
		case *ssa.IndexAddr:
			a = x.X
		default:
			return a
		}
	}
}

func (o *hope) binary(x *ssa.BinOp, t test) bool {
	switch x.Op {
	case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
	default:
		return o.free(x.X) || o.free(x.Y)
	}
	if is, ok := o.s.inTheEnd(x, o.h); ok {
		return is == t.want
	}
	v, c, op := x.X, x.Y, x.Op
	if _, k := v.(*ssa.Const); k {
		v, c = c, v
		if turned, ok := map[token.Token]token.Token{token.LSS: token.GTR, token.LEQ: token.GEQ, token.GTR: token.LSS, token.GEQ: token.LEQ}[op]; ok {
			op = turned
		}
	}
	k, ok := c.(*ssa.Const)
	if !ok {
		return o.free(v) || o.free(c)
	}
	if isZero(k) && !mayBeLess(v) && (op == token.LSS || op == token.GEQ) {
		return (op == token.GEQ) == t.want
	}
	return o.may(v, test{op, k, t.want})
}

// mayBeLess: v may be below 0.
func mayBeLess(v ssa.Value) bool {
	_, unsigned := size(v.Type())
	if c, ok := v.(*ssa.Call); ok && (builtin(&c.Call) == "len" || builtin(&c.Call) == "cap") {
		return false
	}
	return !unsigned
}

// holds: c is as t says.
func (t test) holds(c *ssa.Const) bool {
	switch {
	case t.op == token.ILLEGAL && t.with == nil:
		return c.Value != nil && c.Value.Kind() == constant.Bool && constant.BoolVal(c.Value) == t.want
	case c.Value == nil || t.with.Value == nil:
		return (t.op == token.EQL) == (c.Value == nil && t.with.Value == nil) == t.want
	}
	return constant.Compare(c.Value, t.op, t.with.Value) == t.want
}

// call: the outside can have it that result j of c is as t says.
func (o *hope) call(c *ssa.Call, j int, t test) bool {
	args := func() bool { return slices.ContainsFunc(c.Call.Args, func(a ssa.Value) bool { return o.free(a) }) }
	switch b := builtin(&c.Call); b {
	case "":
	case "len", "cap":
		if o.stay {
			return o.empty(c, c.Call.Args[0], t)
		}
		return args()
	default:
		return false
	}
	if asksKind(c) {
		if !args() {
			return false
		}
		o.failing(c)[j] = true
		return true
	}
	if fs := o.s.n.c.of(c).fns; len(fs) > 0 {
		if slices.ContainsFunc(fs, func(f *ssa.Function) bool { return !o.gives(c, f, j, t) }) {
			return false
		}
		o.failing(c)
		return true
	}
	if f := c.Call.StaticCallee(); f != nil {
		if isCore(f) && !guesses(f) {
			return !o.stay && isLib(o.r.head.Parent()) // written so that it ends
		}
		if p := home(f); p != nil && p.Pkg.Path() == "errors" || sameAgain(f) {
			return args()
		}
	}
	if is, ok := o.s.inTheEnd(c, o.h); ok {
		return is == t.want
	}
	if o.sure || o.same(c) {
		return false
	}
	o.ask = cmp.Or(o.ask, c)
	if !o.stay {
		return true
	}
	if !t.poor(c.Call.Signature().Results().At(j).Type()) {
		return false
	}
	o.failing(c)[j] = true
	return true
}

func (o *hope) failing(c *ssa.Call) parts {
	if o.fails[c] == nil {
		o.fails[c] = parts{}
	}
	return o.fails[c]
}

// asksKind: c asks what kind of error one is.
func asksKind(c *ssa.Call) bool {
	pkg, name := called(&c.Call)
	return strings.TrimPrefix(pkg, libPath) == "errors" && (name == "Is" || name == "As")
}

// guesses: what f, of core, says is up to the outside.
func guesses(f *ssa.Function) bool {
	return slices.Contains([]string{"Maybe", "Comes", "Some"}, coreName(f))
}

// empty: v is as t says when it is the zero value of its type, and it is if from, that it is made of, is that of its own.
func (o *hope) empty(v, from ssa.Value, t test) bool {
	return t.with != nil && t.holds(o.zero(v.Type())) && o.may(from, test{token.EQL, o.zero(from.Type()), true})
}

// zero is the same constant each time, for had.
func (o *hope) zero(t types.Type) *ssa.Const {
	if o.zeros[t] == nil {
		o.zeros[t] = ssa.NewConst(nil, t)
	}
	return o.zeros[t]
}

// poor: what comes when the outside fails or brings nothing, of type of, is as t says.
func (t test) poor(of types.Type) bool {
	if isError(of) {
		return t.with == nil || !isNil(t.with) || (t.op == token.NEQ) == t.want
	}
	return t.holds(ssa.NewConst(nil, of))
}

// given: what p's function is called with may be as t says.
func (o *hope) given(p *ssa.Parameter, t test) bool {
	return o.passed(p, func(a ssa.Value) bool { return o.may(a, t) })
}

// same: v is the same each round, also when the loop comes to it by calls.
func (o *hope) same(v ssa.Value) bool {
	h := *o.h
	h.news = func(p *ssa.Parameter) bool { return o.passed(p, func(a ssa.Value) bool { return !o.same(a) }) }
	return o.s.same(v, &h, map[ssa.Value]bool{})
}

// passed: is holds, where the call is, for what p's function is called with. False if that isn't known.
func (o *hope) passed(p *ssa.Parameter, is func(ssa.Value) bool) bool {
	by := o.by
	if by == nil || by.c == nil || by.f != p.Parent() {
		return false
	}
	args := by.c.Call.Args
	if by.c.Call.IsInvoke() {
		args = slices.Concat([]ssa.Value{by.c.Call.Value}, args)
	}
	i := slices.Index(by.f.Params, p)
	if len(args) != len(by.f.Params) {
		return false
	}
	defer func() { o.by = by }()
	o.by = by.up
	return is(args[i])
}

func isError(t types.Type) bool { return types.Identical(t, types.Universe.Lookup("error").Type()) }

// gives: result j of f, called each round, may be as t says.
func (o *hope) gives(c *ssa.Call, f *ssa.Function, j int, t test) bool {
	if len(f.Blocks) == 0 || f == o.r.head.Parent() {
		return false
	}
	for by := o.by; by != nil; by = by.up {
		if by.f == f {
			return false
		}
	}
	by := caller{c, f, o.by}
	if o.callers[by] == nil {
		if len(o.callers) >= mostCallers {
			by = caller{f: f}
		}
		o.callers[by] = cmp.Or(o.callers[by], &by)
	}
	defer func(was *caller) { o.by = was }(o.by)
	o.by = o.callers[by]
	return o.wish(wish{result{f, j}, t, o.by}, func() bool {
		return o.gets(f.Blocks[0], func(*ssa.BasicBlock, int) (yes, known bool) { return false, false }, func(r *ssa.Return) bool {
			return o.mayAt(r.Block(), r.Results[j], t)
		})
	})
}

// neverNil: v is something in any case.
func (s *sames) neverNil(v ssa.Value) bool {
	switch x := v.(type) {
	case *ssa.MakeInterface, *ssa.Alloc, *ssa.MakeClosure, *ssa.MakeMap, *ssa.MakeChan, *ssa.Function, *ssa.Global, *ssa.FieldAddr, *ssa.IndexAddr:
		return true
	case *ssa.Call:
		pkg, name := called(&x.Call)
		return pkg == "errors" && name == "New" || pkg == "fmt" && name == "Errorf"
	case *ssa.UnOp:
		g, ok := x.X.(*ssa.Global)
		if !ok || x.Op != token.MUL || !types.Implements(g.Type().Underlying().(*types.Pointer).Elem(), errorType) {
			return false
		}
		if !s.n.g.own[g.Pkg.Pkg.Path()] {
			return true
		}
		ws := s.writes[s.n.root(s.n.pointsTo(g))]
		return len(ws) > 0 && !slices.ContainsFunc(ws, func(w ssa.Instruction) bool {
			st, ok := w.(*ssa.Store)
			return !ok || w.Parent().Name() != "init" || !s.neverNil(st.Val)
		})
	}
	return false
}

var errorType = types.Universe.Lookup("error").Type().Underlying().(*types.Interface)
