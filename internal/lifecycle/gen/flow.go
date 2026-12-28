package gen

import (
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// flow is how a function's blocks follow one another.
type flow struct {
	after  []int               // the block every way out of a block comes to next; -1: the function's end
	deps   [][]*ssa.BasicBlock // the blocks whose branch decides whether a block runs
	spins  []bool              // the branch of a loop that nothing says will end
	still  []bool              // the branch of a loop that leaves it for something that is the same each round
	steady map[ssa.Value]bool  // the conditions of those
	rounds []*round            // its loops
	level  []int               // of a loop's first block: how many loops it is in
	many   []bool              // in a loop that goes round any number of times
	turns  []bool              // the branch of a loop that leaves it some time: it counts up to a number, or goes over a map
}

// round is a loop.
type round struct {
	head  *ssa.BasicBlock
	in    map[*ssa.BasicBlock]bool
	outs  []*ssa.BasicBlock // whose branch may leave it
	turns []*ssa.BasicBlock // and does some time: it counts up to a number, or goes over a map
	open  bool              // nothing says that it ends
}

// leaves is the outermost loop that the branch of b leaves one way only, which way, and that it does so some time.
func (fl *flow) leaves(b *ssa.BasicBlock) (r *round, way bool) {
	loops := slices.Clone(fl.rounds)
	slices.SortStableFunc(loops, func(x, y *round) int { return len(x.in) - len(y.in) })
	for _, l := range loops {
		yes, no := !l.in[b.Succs[0]], !l.in[b.Succs[1]]
		switch {
		case !l.in[b] || yes && no:
			continue
		case yes == no || r != nil && yes != way || l.open && !slices.Contains(l.turns, b):
			return r, way
		}
		r, way = l, yes
	}
	return r, way
}

// noCase: b is where a blocking select would go on in none of its cases.
func noCase(b *ssa.BasicBlock) bool {
	p, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Panic)
	if !ok || slices.ContainsFunc(b.Instrs, func(i ssa.Instruction) bool { _, sel := i.(*ssa.Select); return sel }) {
		return false // select {} is in the block itself
	}
	m, ok := p.X.(*ssa.MakeInterface)
	if !ok {
		return false
	}
	c, ok := m.X.(*ssa.Const)
	return ok && c.Value != nil && c.Value.Kind() == constant.String && constant.StringVal(c.Value) == "blocking select matched no case"
}

func newFlow(f *ssa.Function) *flow {
	n := len(f.Blocks)
	fl := &flow{after: make([]int, n), deps: make([][]*ssa.BasicBlock, n), spins: make([]bool, n), still: make([]bool, n), steady: map[ssa.Value]bool{}, level: make([]int, n), many: make([]bool, n), turns: make([]bool, n)}
	fl.loops(f)
	fl.follow(f)
	return fl
}

// follow works out what comes after what, and what decides it. An open loop may go round for ever.
func (fl *flow) follow(f *ssa.Function) {
	end := len(f.Blocks)
	succs := make([][]int, end+1)
	at := map[*ssa.BasicBlock]int{} // going round an open loop: from there on to its first block, or never
	for _, r := range fl.rounds {
		if r.open {
			at[r.head] = len(succs)
			succs = append(succs, []int{r.head.Index, end})
		}
	}
	ends := make([]bool, len(succs)) // reaches the end
	ends[end] = true
	for i, b := range f.Blocks {
		for _, s := range b.Succs {
			if again, ok := at[s]; ok && s.Dominates(b) {
				succs[i] = append(succs[i], again)
			} else if !noCase(s) {
				succs[i] = append(succs[i], s.Index)
			}
		}
		if len(b.Succs) == 0 {
			succs[i] = []int{end}
		}
	}
	for { // what is stuck in a circle is let out
		for more := true; more; {
			more = false
			for i := range succs {
				if !ends[i] && slices.ContainsFunc(succs[i], func(s int) bool { return ends[s] }) {
					ends[i], more = true, true
				}
			}
		}
		stuck := slices.Index(ends, false)
		if stuck < 0 {
			break
		}
		succs[stuck] = append(succs[stuck], end)
	}
	// post[i] has j: every way from i to the end passes j
	post := make([]map[int]bool, len(succs))
	post[end] = map[int]bool{end: true}
	for more := true; more; {
		more = false
		for i := len(succs) - 1; i >= 0; i-- {
			var in map[int]bool
			for _, s := range succs[i] {
				if post[s] == nil {
					continue
				}
				if in == nil {
					in = maps.Clone(post[s])
					continue
				}
				maps.DeleteFunc(in, func(k int, _ bool) bool { return !post[s][k] })
			}
			if in == nil {
				continue
			}
			in[i] = true
			if len(post[i]) != len(in) {
				post[i], more = in, true
			}
		}
	}
	clear(fl.deps)
	for i, b := range f.Blocks {
		fl.after[i] = -1
		best := -1
		for k := range post[i] {
			if k != i && k != end && len(post[k]) > best {
				best, fl.after[i] = len(post[k]), k
			}
		}
		if k := fl.after[i]; k > end {
			fl.after[i] = succs[k][0]
		}
		if len(b.Succs) < 2 {
			continue
		}
		for j := range f.Blocks {
			some, all := false, true
			for _, s := range succs[i] {
				if s != end && post[s][j] {
					some = true
				} else {
					all = false
				}
			}
			if some && (!all || j == i) {
				fl.deps[j] = append(fl.deps[j], b)
			}
		}
	}
}

// loops finds f's loops, and the branches that leave them for a count or never.
func (fl *flow) loops(f *ssa.Function) {
	for _, h := range f.Blocks {
		in := map[*ssa.BasicBlock]bool{}
		var todo []*ssa.BasicBlock
		for _, p := range h.Preds {
			if h.Dominates(p) {
				todo = append(todo, p)
			}
		}
		if len(todo) == 0 {
			continue
		}
		in[h] = true
		for len(todo) > 0 {
			b := todo[len(todo)-1]
			todo = todo[:len(todo)-1]
			if !in[b] {
				in[b] = true
				todo = append(todo, b.Preds...)
			}
		}
		r := &round{head: h, in: in, open: true}
		fl.rounds = append(fl.rounds, r)
		for _, b := range f.Blocks {
			if !in[b] {
				continue
			}
			fl.level[b.Index]++
			if len(b.Succs) != 2 || in[b.Succs[0]] && in[b.Succs[1]] {
				continue
			}
			r.outs = append(r.outs, b)
			if turnsOut(cond(b), in, in[b.Succs[0]]) || lands(b, h, in) {
				r.turns, fl.turns[b.Index] = append(r.turns, b), true
			}
			if c := cond(b); still(c, in) {
				fl.still[b.Index], fl.steady[c] = true, true
			}
		}
		if !fl.few(h, in) {
			for b := range in {
				fl.many[b.Index] = true
			}
		}
		if len(r.outs) == 0 {
			fl.spins[h.Index] = true
		}
	}
}

func (fl *flow) roundAt(h *ssa.BasicBlock) *round {
	return fl.rounds[slices.IndexFunc(fl.rounds, func(r *round) bool { return r.head == h })]
}

// few: the loop from h on goes round as often as a number in the program says.
func (fl *flow) few(h *ssa.BasicBlock, in map[*ssa.BasicBlock]bool) bool {
	for b := range in {
		if len(b.Succs) == 2 && in[b.Succs[0]] != in[b.Succs[1]] && eachRound(b, h, in) && fl.turns[b.Index] {
			if c, ok := cond(b).(*ssa.BinOp); ok && (fixed(c.X) || fixed(c.Y)) {
				return true
			}
		}
	}
	return false
}

// eachRound: no round of the loop from h on goes on to the next without b.
func eachRound(b, h *ssa.BasicBlock, in map[*ssa.BasicBlock]bool) bool {
	return !slices.ContainsFunc(h.Preds, func(p *ssa.BasicBlock) bool { return in[p] && !b.Dominates(p) })
}

// lands: b leaves the loop from h on when a count is a certain number, and it comes to exactly that.
func lands(b, h *ssa.BasicBlock, in map[*ssa.BasicBlock]bool) bool {
	c, ok := cond(b).(*ssa.BinOp)
	if !ok || c.Op != token.EQL && c.Op != token.NEQ || (c.Op == token.EQL) == in[b.Succs[0]] || !eachRound(b, h, in) {
		return false
	}
	num := func(v ssa.Value) (int64, bool) {
		k, ok := v.(*ssa.Const)
		if !ok || k.Value == nil || k.Value.Kind() != constant.Int {
			return 0, false
		}
		return constant.Int64Val(k.Value)
	}
	at, ok := num(c.Y)
	if !ok {
		return false
	}
	v, first := c.X, int64(0) // what is compared is so much more than the count
	add := func(o *ssa.BinOp) (int64, bool) {
		k, ok := num(o.Y)
		if o.Op == token.SUB {
			k = -k
		}
		return k, ok && (o.Op == token.ADD || o.Op == token.SUB)
	}
	if o, ok := v.(*ssa.BinOp); ok {
		if first, ok = add(o); !ok {
			return false
		}
		v = o.X
	}
	p, ok := v.(*ssa.Phi)
	if !ok || p.Block() != h {
		return false
	}
	step, starts := int64(0), []int64{}
	for i, e := range p.Edges {
		if !in[h.Preds[i]] {
			s, ok := num(e)
			if !ok {
				return false
			}
			starts = append(starts, s+first)
			continue
		}
		o, ok := e.(*ssa.BinOp)
		if !ok || o.X != p {
			return false
		}
		k, ok := add(o)
		if !ok || k == 0 || step != 0 && k != step {
			return false
		}
		step = k
	}
	return step != 0 && !slices.ContainsFunc(starts, func(s int64) bool { return (at-s)%step != 0 || (at-s)/step < 0 })
}

func cond(b *ssa.BasicBlock) ssa.Value { return b.Instrs[len(b.Instrs)-1].(*ssa.If).Cond }

// still: v is the same each round.
func still(v ssa.Value, in map[*ssa.BasicBlock]bool) bool {
	i, ok := v.(ssa.Instruction)
	if !ok || !in[i.Block()] {
		return true
	}
	switch i := v.(type) {
	case *ssa.BinOp:
		return still(i.X, in) && still(i.Y, in)
	case *ssa.Convert:
		return still(i.X, in)
	case *ssa.ChangeType:
		return still(i.X, in)
	case *ssa.UnOp:
		if g, ok := i.X.(*ssa.Global); ok && i.Op == token.MUL {
			return g.Pkg.Pkg.Path() == "os"
		}
		return (i.Op == token.NOT || i.Op == token.SUB || i.Op == token.XOR) && still(i.X, in)
	case *ssa.Call:
		if b := builtin(&i.Call); b == "len" || b == "cap" {
			if _, m := under(i.Call.Args[0].Type()).(*types.Map); m {
				return false
			}
		} else if f := i.Call.StaticCallee(); f == nil || !sameAgain(f) {
			return false
		}
		for _, a := range i.Call.Args {
			if _, list := under(a.Type()).(*types.Slice); !still(a, in) || list && builtin(&i.Call) == "" {
				return false // others may write what is in a list
			}
		}
		return true
	}
	return false
}

// sameAgain: called with the same, f returns the same.
func sameAgain(f *ssa.Function) bool {
	p := home(f)
	if p == nil || f.Signature.Recv() != nil {
		return false
	}
	switch p.Pkg.Path() {
	case "strings", "strconv", "math", "unicode", "unicode/utf8", "path", "cmp":
		return true
	case "slices", "bytes":
		return slices.Contains([]string{"Contains", "Equal", "Compare", "Index", "Max", "Min", "HasPrefix", "HasSuffix"}, coreName(f))
	case "os":
		return slices.Contains([]string{"Getenv", "LookupEnv", "Getpid"}, f.Name())
	}
	return false
}

// turnsOut: the loop goes on while cond is stay, and that can't be for ever.
func turnsOut(v ssa.Value, in map[*ssa.BasicBlock]bool, stay bool) bool {
	if e, ok := v.(*ssa.Extract); ok {
		n, ok := e.Tuple.(*ssa.Next)
		return ok && stay && !in[n.Iter.(ssa.Instruction).Block()]
	}
	b, ok := v.(*ssa.BinOp)
	if !ok {
		return false
	}
	if wraps(b, in) {
		return false
	}
	up := map[token.Token]int{token.LSS: 1, token.LEQ: 1, token.GTR: -1, token.GEQ: -1}[b.Op]
	if !stay {
		up = -up
	}
	return up != 0 && (counts(b.X, in) == up && still(b.Y, in) || counts(b.Y, in) == -up && still(b.X, in))
}

// wraps: the count that c compares may go past the last number of its type before c turns out.
func wraps(c *ssa.BinOp, in map[*ssa.BasicBlock]bool) bool {
	v, to, op := c.X, c.Y, c.Op
	if counts(v, in) == 0 {
		v, to, op = to, v, map[token.Token]token.Token{token.LSS: token.GTR, token.LEQ: token.GEQ, token.GTR: token.LSS, token.GEQ: token.LEQ}[op]
	}
	bits, unsigned := size(v.Type())
	if bits == 0 || counts(v, in) == 0 {
		return false
	}
	one := constant.MakeInt64(1)
	low, high := constant.MakeInt64(0), constant.BinaryOp(constant.Shift(one, token.SHL, bits), token.SUB, one)
	if !unsigned {
		high = constant.BinaryOp(constant.Shift(one, token.SHL, bits-1), token.SUB, one)
		low = constant.BinaryOp(constant.UnaryOp(token.SUB, high, 0), token.SUB, one)
	}
	k, ok := to.(*ssa.Const)
	if !ok || k.Value == nil || k.Value.Kind() != constant.Int {
		return bits < 32 && (op == token.LEQ || op == token.GEQ)
	}
	step := stepOf(v)
	last := constant.BinaryOp(k.Value, token.ADD, step) // the furthest it may come to
	switch op {
	case token.LSS:
		return constant.Compare(constant.BinaryOp(last, token.SUB, one), token.GTR, high)
	case token.LEQ:
		return constant.Compare(last, token.GTR, high)
	case token.GTR:
		return constant.Compare(constant.BinaryOp(last, token.ADD, one), token.LSS, low)
	case token.GEQ:
		return constant.Compare(last, token.LSS, low)
	default:
		return false
	}
}

// size is how many bits an integer of the type has; 0: it is no integer.
func size(t types.Type) (bits uint, unsigned bool) {
	b, ok := under(t).(*types.Basic)
	if !ok || b.Info()&types.IsInteger == 0 {
		return 0, false
	}
	unsigned = b.Info()&types.IsUnsigned != 0
	switch b.Kind() {
	case types.Int8, types.Uint8:
		return 8, unsigned
	case types.Int16, types.Uint16:
		return 16, unsigned
	case types.Int32, types.Uint32:
		return 32, unsigned
	default:
		return 64, unsigned
	}
}

func isZero(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.Value != nil && c.Value.Kind() == constant.Int && constant.Sign(c.Value) == 0
}

// stepOf is how much more v, that counts, is each round.
func stepOf(v ssa.Value) constant.Value {
	most := constant.MakeInt64(0)
	if b, ok := v.(*ssa.BinOp); ok {
		if _, k := b.Y.(*ssa.Const); k {
			v = b.X
		}
	}
	for _, e := range v.(*ssa.Phi).Edges {
		if s, ok := e.(*ssa.BinOp); ok && s.X == v {
			k := s.Y.(*ssa.Const).Value
			if s.Op == token.SUB {
				k = constant.UnaryOp(token.SUB, k, 0)
			}
			if constant.Compare(constant.BinaryOp(k, token.MUL, k), token.GTR, constant.BinaryOp(most, token.MUL, most)) {
				most = k
			}
		}
	}
	return most
}

// counts: v goes up (1) or down (-1) by a constant each round, or 0.
func counts(v ssa.Value, in map[*ssa.BasicBlock]bool) int {
	b, ok := v.(*ssa.BinOp)
	if ok && (b.Op == token.ADD || b.Op == token.SUB) {
		if _, k := b.Y.(*ssa.Const); k {
			v = b.X
		}
	}
	p, ok := v.(*ssa.Phi)
	if !ok || !in[p.Block()] {
		return 0
	}
	way := 0
	for i, e := range p.Edges {
		if !in[p.Block().Preds[i]] {
			continue
		}
		s, ok := e.(*ssa.BinOp)
		if !ok || (s.Op != token.ADD && s.Op != token.SUB) || s.X != p {
			return 0
		}
		k, ok := s.Y.(*ssa.Const)
		if !ok || k.Value == nil || k.Value.Kind() != constant.Int {
			return 0
		}
		w := constant.Sign(k.Value)
		if s.Op == token.SUB {
			w = -w
		}
		if w == 0 || way != 0 && way != w {
			return 0
		}
		way = w
	}
	return way
}
