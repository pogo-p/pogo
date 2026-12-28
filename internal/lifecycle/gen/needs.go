package gen

import (
	"cmp"
	"go/token"
	"go/types"
	"iter"
	"slices"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

// needs is what of the program can decide where a goroutine waits, for how long, or whether it panics. The rest isn't in the
// model. What is dropped is read by nothing that is kept, so dropping too little costs size and never a verdict.
type needs struct {
	c       *calls
	g       *gen
	vals    map[ssa.Value]bool
	parts   map[part]bool // of a value that is several
	res     map[any]bool
	places  map[any]bool
	up      groups // places that may be the same one
	alive   map[*ssa.Function]bool
	because map[*ssa.Function]ssa.Instruction // the first that made it so, to see what makes the model big
	branch  map[*ssa.BasicBlock]bool
	flow    map[*ssa.Function]*flow
	ids     typeutil.Map
	more    bool
	chanOf  map[any]int // see kinds
	sames   *sames
	found
	awake   set              // the gifts whose functions are in the model
	holed   map[target][]any // what a call outside may write by it
	holding typeutil.Map
	shares  map[int]bool                  // see findShares
	racy    map[ssa.Instruction]ssa.Value // see findRaces
	loose   map[any]bool                  // contexts that may end only by a cancel, or never
	most    int                           // numbers above it are all alike
	types   []types.Type                  // by id
	dims    map[any]int                   // see forget.go
	lastDim int
	fixed   map[any]bool
	runs    map[any]bool // results of functions that run anyway
	locks   *locks
	nils    *nils
	thrown  bool                   // what a panic is of
	hopes   []*hope                // the loops taken to end
	fails   map[*ssa.Call]*failing // what may keep others from looking whether to stop
	into    map[any][]any          // see held
	away    map[*ssa.MakeChan]bool // see lend
	heldAt  map[any][]types.Type
}

type part struct {
	v ssa.Value
	i int
}
type result struct {
	f *ssa.Function
	i int
}

// Places in memory, told apart by type: a field, the elements of lists, what a pointer to a type points to, ...
type (
	fieldOf struct{ t, i int }
	elemOf  struct{ t int }
	at      struct{ t int }
	keysOf  struct{ t int }
	valOf   struct{ t int }
	sentOn  struct{ t int }
	countIn struct{ made *ssa.MakeChan } // how many are in a large buffer
	rounds  struct{ of *ssa.Phi }        // how large a loop's variable is
	merged  struct{ of *ssa.Phi }        // a variable where ways meet
	ends    struct{}                     // when a context knows that the one it is under ended
	inBox   struct{ t int }
)

func (n *needs) id(t types.Type) int {
	t = n.g.mapped(t)
	if i, ok := n.ids.At(t).(int); ok {
		return i
	}
	if s, ok := t.(*types.Struct); ok {
		if bare := types.NewStruct(slices.Collect(s.Fields()), nil); !types.Identical(s, bare) { // tags: one may be made the other
			i := n.id(bare)
			n.ids.Set(t, i)
			return i
		}
	}
	n.types = append(n.types, t)
	n.ids.Set(t, len(n.types))
	return len(n.types)
}

func (n *needs) root(k any) any { return n.up.root(k) }

func (n *needs) same(a, b any) {
	if a, b = n.root(a), n.root(b); a != b {
		n.up.join(a, b)
		if n.inLib(a) || n.inLib(b) || n.fixed[a] {
			n.fixed[b] = true
		}
	}
}

func (n *needs) has(k any) bool { return n.places[n.root(k)] }
func (n *needs) place(k any) {
	if k = n.root(k); n.places[k] || n.dims[k] > 0 {
		return
	}
	n.more = true
	if n.forgettable(k) {
		n.dim(k)
		return
	}
	n.places[k] = true
}

// miss makes sure that the forgotten k has a number.
func (n *needs) miss(k any) {
	if k = n.root(k); n.dims[k] == 0 {
		n.more = true
		n.dim(k)
	}
}

func (n *needs) dim(k any) {
	n.lastDim++
	n.dims[k] = n.lastDim
}

// returned: result i of f is in the model.
func (n *needs) returned(f *ssa.Function, i int) bool { return n.res[n.root(result{f, i})] }

func (n *needs) val(v ssa.Value) {
	switch x := v.(type) {
	case nil, *ssa.Const, *ssa.Global, *ssa.Function, *ssa.Builtin:
		return
	case *ssa.Extract:
		n.part(x.Tuple, x.Index)
	}
	if !n.vals[v] {
		n.vals[v], n.more = true, true
	}
}

func (n *needs) part(v ssa.Value, i int) {
	if k := (part{v, i}); !n.parts[k] {
		n.parts[k], n.more = true, true
	}
	n.val(v)
}

// under is the type t is made of; of one that stands for any list, or any map, that.
func under(t types.Type) types.Type {
	if p, ok := types.Unalias(t).(*types.TypeParam); ok {
		it := p.Constraint().Underlying().(*types.Interface)
		if it.NumEmbeddeds() == 1 {
			if u, ok := it.EmbeddedType(0).(*types.Union); ok && u.Len() == 1 {
				return u.Term(0).Type().Underlying()
			}
		}
	}
	return t.Underlying()
}

func deref(t types.Type) types.Type {
	if p, ok := under(t).(*types.Pointer); ok {
		return p.Elem()
	}
	return t
}

// wide: a value of the type is several.
func (n *needs) wide(t types.Type) bool {
	switch under(n.g.mapped(t)).(type) {
	case *types.Struct, *types.Array:
		return true
	}
	return false
}

// field is the place of field i of the struct t, or nil if lib's version has none.
func (n *needs) field(t types.Type, i int) (types.Type, any) {
	s, i := n.g.fieldAt(t, i)
	if s == nil {
		return nil, nil
	}
	return s.Field(i).Type(), fieldOf{n.id(s), i}
}

// fieldAt is the struct type and field that lib's version has for field i of t.
func (g *gen) fieldAt(t types.Type, i int) (*types.Struct, int) {
	s, ok := under(t).(*types.Struct)
	m := g.mapped(t)
	if !ok || m == t {
		return s, i
	}
	mine, ok := under(m).(*types.Struct)
	if !ok {
		return nil, 0
	}
	for j := range mine.NumFields() {
		if mine.Field(j).Name() == s.Field(i).Name() {
			return mine, j
		}
	}
	return nil, 0
}

// pointsTo is the place an address is of.
func (n *needs) pointsTo(a ssa.Value) any {
	switch x := a.(type) {
	case *ssa.Global:
		return n.g.ours(x)
	case *ssa.FieldAddr:
		if _, p := n.field(deref(x.X.Type()), x.Field); p != nil {
			return p
		}
		return at{0}
	case *ssa.IndexAddr:
		return elemOf{n.id(deref(x.Type()))}
	case *ssa.Alloc, *ssa.FreeVar, *ssa.Parameter:
		return x
	}
	return at{n.id(deref(a.Type()))}
}

// parts of a struct's or array's type t: the places in it, also in those it has in it.
func (n *needs) partsOf(t types.Type) iter.Seq[any] {
	return func(yield func(any) bool) { n.eachPart(t, yield) }
}

// placesOf are k, or those in it if it holds a struct or an array.
func (n *needs) placesOf(t types.Type, k any) iter.Seq[any] {
	if n.wide(t) {
		return n.partsOf(t)
	}
	return func(yield func(any) bool) { yield(k) }
}

func (n *needs) eachPart(t types.Type, yield func(any) bool) bool {
	part := func(t types.Type, k any) bool {
		if n.wide(t) {
			return n.eachPart(t, yield)
		}
		return yield(k)
	}
	switch u := under(n.g.mapped(t)).(type) {
	case *types.Struct:
		for i := range u.NumFields() {
			if !part(u.Field(i).Type(), fieldOf{n.id(u), i}) {
				return false
			}
		}
	case *types.Array:
		return u.Len() == 0 || part(u.Elem(), elemOf{n.id(u.Elem())})
	}
	return true
}

// anyOf: some place in a value of type t is needed.
func (n *needs) anyOf(t types.Type) bool {
	for k := range n.partsOf(t) {
		if n.has(k) {
			return true
		}
	}
	return false
}

// whole makes all places in a value of type t needed.
func (n *needs) whole(t types.Type) {
	for k := range n.partsOf(t) {
		n.place(k)
	}
}

// lacks is the number of the first forgotten place in a value of type t, 0 if all are in the model.
func (n *needs) lacks(t types.Type) int {
	for k := range n.partsOf(t) {
		if !n.has(k) {
			return cmp.Or(n.dims[n.root(k)], 1000000)
		}
	}
	return 0
}

// holds: a value of type t kept in place k is needed there.
func (n *needs) holds(t types.Type, k any) bool {
	if n.wide(t) {
		return n.anyOf(t)
	}
	return n.has(k)
}

// want makes a value of type t in place k needed.
func (n *needs) want(t types.Type, k any) {
	if !n.wide(t) {
		n.place(k)
	}
}

func (g *gen) newNeeds(c *calls) *needs {
	n := &needs{c: c, g: g, fails: map[*ssa.Call]*failing{}, vals: map[ssa.Value]bool{}, parts: map[part]bool{}, res: map[any]bool{}, runs: map[any]bool{}, places: map[any]bool{}, up: groups{},
		alive: map[*ssa.Function]bool{}, because: map[*ssa.Function]ssa.Instruction{}, branch: map[*ssa.BasicBlock]bool{}, flow: map[*ssa.Function]*flow{}, loose: map[any]bool{}, chanOf: map[any]int{}, most: max(4, g.most+1), dims: map[any]int{}, fixed: map[any]bool{}, holed: map[target][]any{}}
	for _, f := range c.all {
		n.aliases(f)
	}
	return n
}

func (g *gen) findNeeds(c *calls) *needs {
	n := g.newNeeds(c)
	n.found = g.ground.found
	for _, f := range c.all {
		n.flow[f] = newFlow(f)
	}
	n.findShares()
	n.contexts()
	n.kinds()
	n.findSames()
	n.findLocks()
	if !g.keep[n.describe(ends{})] {
		n.miss(ends{})
	}
	for n.more = true; n.more; {
		n.more = false
		for _, f := range c.all {
			n.visit(f)
		}
		n.hear()
	}
	n.nils = n.findNils()
	n.findRaces()
	return n
}

// aliases joins the places one pointer may be to.
func (n *needs) aliases(f *ssa.Function) {
	scalar := func(v ssa.Value) bool {
		p, ok := under(v.Type()).(*types.Pointer)
		return ok && !n.wide(p.Elem())
	}
	for ins := range instrs(f) {
		switch i := ins.(type) {
		case *ssa.MakeClosure:
			fn := i.Fn.(*ssa.Function)
			for j, v := range i.Bindings {
				if scalar(v) {
					n.same(n.pointsTo(v), fn.FreeVars[j])
				}
			}
			continue
		case *ssa.DebugRef:
			continue
		case ssa.CallInstruction:
			cc := i.Common()
			if fs := n.c.of(i).fns; len(fs) > 1 { // what one call may get from any of them goes together
				for _, f := range fs {
					for j := range min(f.Signature.Results().Len(), fs[0].Signature.Results().Len()) {
						n.same(result{f, j}, result{fs[0], j})
					}
				}
			}
			if s := n.g.callee(cc); s != nil && (n.g.hasBody(s) || isCore(s)) {
				for j, a := range cc.Args {
					if j < len(s.Params) && scalar(a) {
						n.same(n.pointsTo(a), s.Params[j])
						if isCore(s) {
							n.same(n.pointsTo(a), at{n.id(deref(a.Type()))})
						}
					}
				}
				continue
			}
		}
		for _, o := range ins.Operands(nil) {
			v := *o
			if v == nil || !scalar(v) {
				continue
			}
			switch i := ins.(type) {
			case *ssa.UnOp:
				continue
			case *ssa.Store:
				if v == i.Addr && v != i.Val {
					continue
				}
			case *ssa.FieldAddr, *ssa.IndexAddr:
				continue
			}
			n.same(n.pointsTo(v), at{n.id(deref(v.Type()))})
		}
	}
	for _, t := range n.c.taken { // called with a pointer from anywhere
		if t == f {
			for _, p := range f.Params {
				if scalar(p) {
					n.same(p, at{n.id(deref(p.Type()))})
				}
			}
		}
	}
	if f.Signature.Recv() != nil && len(f.Params) > 0 && scalar(f.Params[0]) {
		n.same(f.Params[0], at{n.id(deref(f.Params[0].Type()))})
	}
}

// builtin is the name of the builtin a call is of.
func builtin(c *ssa.CallCommon) string {
	if b, ok := c.Value.(*ssa.Builtin); ok {
		return b.Name()
	}
	return ""
}

// aliveCall: the call does something others can tell, or waits.
func (n *needs) aliveCall(i ssa.CallInstruction) bool {
	if _, ok := n.locks.ops[i]; ok && n.silent(i) || n.idleOnce(i) {
		return false
	}
	cc := i.Common()
	switch builtin(cc) {
	case "close", "recover":
		return true
	case "delete", "clear", "copy":
		if s, ok := under(cc.Args[0].Type()).(*types.Slice); ok {
			return n.holds(s.Elem(), elemOf{n.id(s.Elem())})
		}
		return n.mapNeeded(cc.Args[0].Type())
	case "":
	default:
		return false
	}
	switch n.g.coreCall(cc) {
	case "":
	case "Fill", "Swap":
		return len(n.written(i)) > 0
	case "init", "Len", "Wraps", "Returns", "Ended", "Under", "Armed", "Maybe", "Comes", "Raised", "Meets", "Some", "Known", "Owned", "Forgotten", "Like":
		return false
	case "Work":
		return n.g.work
	default:
		return true
	}
	if makes(cc) || !cc.IsInvoke() && cc.StaticCallee() == nil && n.endsUnheard(cc.Value, map[ssa.Value]bool{}) {
		return false
	}
	o := n.c.of(i)
	for _, f := range o.fns {
		if n.alive[f] {
			return true
		}
	}
	return o.outside && (n.exits(i) || n.actsOutside(i))
}

// actsOutside: a call of a function outside does something others can tell.
func (n *needs) actsOutside(i ssa.CallInstruction) bool {
	if len(n.stands(i)) > 0 || n.lentLock(i) {
		return true
	}
	if x := n.gifts[i]; x != nil && (x.new.meets(n.awake) || x.old.meets(n.awake)) {
		return true
	}
	return n.callsBack(i) || len(n.written(i)) > 0
}

// callsBack: i hands a function in the model to one outside.
func (n *needs) callsBack(i ssa.CallInstruction) bool {
	return slices.ContainsFunc(n.c.of(i).handed, func(f *ssa.Function) bool { return n.alive[f] })
}

// calledBack are the functions in the model that i hands to one outside.
func (n *needs) calledBack(i ssa.CallInstruction) []*ssa.Function {
	var out []*ssa.Function
	for _, f := range n.c.of(i).handed {
		if n.alive[f] {
			out = union(out, f)
		}
	}
	return out
}

// quits: f may end the process.
func (n *needs) quits(f *ssa.Function) bool {
	for i := range callsIn(f) {
		if n.exits(i) {
			return true
		}
	}
	return false
}

func (n *needs) exits(i ssa.CallInstruction) bool {
	f := i.Common().StaticCallee()
	return f != nil && slices.Contains([]string{"os.Exit", "syscall.Exit", "log.Fatal", "log.Fatalf", "log.Fatalln", "(*log.Logger).Fatal", "(*log.Logger).Fatalf", "(*log.Logger).Fatalln"}, f.String())
}

func (n *needs) mapNeeded(t types.Type) bool {
	m, ok := under(t).(*types.Map)
	return ok && (n.has(keysOf{n.id(m)}) || n.has(valOf{n.id(m)}))
}

// kept: the instruction is in the model, whoever reads its value.
func (n *needs) kept(ins ssa.Instruction) bool {
	switch i := ins.(type) {
	case *ssa.MakeInterface, *ssa.MakeClosure:
		return len(n.givenOf(ins)) > 0
	case *ssa.Send:
		return true
	case *ssa.Panic:
		return !noCase(i.Block())
	case *ssa.Select:
		return !idle(i)
	case *ssa.UnOp:
		return i.Op == token.ARROW && !fromClock(i.X)
	case *ssa.Store:
		if t := i.Val.Type(); n.wide(t) {
			return n.anyOf(t) && (fresh(i.Addr) == nil || n.vals[fresh(i.Addr)])
		}
		if a := fresh(i.Addr); a != nil && !n.vals[a] {
			return false
		}
		return n.has(n.pointsTo(i.Addr))
	case *ssa.MapUpdate:
		return n.mapNeeded(i.Map.Type())
	case ssa.CallInstruction:
		return n.aliveCall(i)
	case *ssa.If:
		return n.branch[i.Block()]
	}
	return false
}

func (n *needs) control(b *ssa.BasicBlock) {
	for _, c := range n.flow[b.Parent()].deps[b.Index] {
		n.needBranch(c)
	}
}

func (n *needs) needBranch(b *ssa.BasicBlock) {
	i, ok := b.Instrs[len(b.Instrs)-1].(*ssa.If)
	if !ok || n.branch[b] {
		return
	}
	n.branch[b], n.more = true, true
	n.val(i.Cond)
	n.control(b)
}

func (n *needs) visit(f *ssa.Function) {
	live := func(ins ssa.Instruction) {
		if !n.alive[f] {
			n.alive[f], n.more = true, true
			n.awake.add(n.of[f])
			n.because[f] = ins
			n.recall(f)
		}
	}
	fl := n.flow[f]
	for _, b := range f.Blocks {
		if fl.spins[b.Index] { // a loop that may never end by itself
			live(b.Instrs[len(b.Instrs)-1])
			n.needBranch(b)
		}
		for _, ins := range b.Instrs {
			switch i := ins.(type) {
			case *ssa.Return:
				for j, r := range i.Results {
					if n.returned(f, j) {
						n.val(r)
						n.control(b)
					}
				}
				continue
			case *ssa.If, *ssa.Jump, *ssa.DebugRef, *ssa.RunDefers:
				continue
			}
			v, isVal := ins.(ssa.Value)
			k := n.kept(ins)
			if k && quiet(ins) {
				if k = n.alive[f] || n.answers(f); k {
					n.control(b)
				}
			} else if k {
				live(ins)
				n.control(b)
			}
			if k || isVal && n.vals[v] {
				n.operands(ins)
			}
		}
	}
}

// quiet: ins only lets others come first or fills in what the function has just made, which nobody can tell where
// nothing follows from it.
func quiet(ins ssa.Instruction) bool {
	if s, ok := ins.(*ssa.Store); ok {
		return fresh(s.Addr) != nil
	}
	i, ok := ins.(*ssa.Call)
	return ok && i.Call.StaticCallee() != nil && isCore(i.Call.StaticCallee()) && coreName(i.Call.StaticCallee()) == "Yield"
}

// fresh is the variable or object made in the function itself that a is in, or nil.
func fresh(a ssa.Value) *ssa.Alloc {
	for {
		switch x := a.(type) {
		case *ssa.Alloc:
			return x
		case *ssa.FieldAddr:
			a = x.X
		case *ssa.IndexAddr:
			if _, ok := under(x.X.Type()).(*types.Pointer); !ok {
				return nil
			}
			a = x.X
		default:
			return nil
		}
	}
}

// answers: what f returns is needed somewhere.
func (n *needs) answers(f *ssa.Function) bool {
	for j := range f.Signature.Results().Len() {
		if n.returned(f, j) {
			return true
		}
	}
	return false
}

// operands makes what ins reads needed.
func (n *needs) operands(ins ssa.Instruction) {
	if len(n.givenOf(ins)) > 0 {
		if m, ok := ins.(*ssa.MakeInterface); ok {
			n.val(m.X)
			n.place(inBox{n.id(m.X.Type())})
		} else {
			n.val(ins.(ssa.Value))
		}
	}
	switch i := ins.(type) {
	case *ssa.Phi:
		if n.missing(merged{i}) {
			n.miss(merged{i})
			return
		}
		b := i.Block()
		if isInt(i.Type()) && goesUp(i) {
			if b := n.bounds(i); (b.most > 3 || b.other || len(b.with) > 0) && !n.g.keep[n.describe(rounds{i})] {
				n.miss(rounds{i})
			}
		}
		same := true
		for _, e := range i.Edges {
			n.val(e)
			same = same && e == i.Edges[0]
		}
		if !same {
			for _, p := range b.Preds {
				n.needBranch(p)
				n.control(p)
			}
		}
	case *ssa.Send:
		n.val(i.Chan)
		if t := i.X.Type(); n.holds(t, sentOn{n.id(t)}) {
			n.val(i.X)
		}
	case *ssa.Select:
		r := 2
		for _, s := range i.States {
			n.val(s.Chan)
			t := under(s.Chan.Type()).(*types.Chan).Elem()
			if s.Dir == types.SendOnly {
				if n.holds(t, sentOn{n.id(t)}) {
					n.val(s.Send)
				}
				continue
			}
			if n.parts[part{i, r}] {
				n.want(t, sentOn{n.id(t)})
			}
			r++
		}
	case *ssa.UnOp:
		if i.Op == token.MUL {
			if n.want(i.Type(), n.pointsTo(i.X)); n.gone(i, 0) > 0 {
				return
			}
		}
		n.val(i.X)
		if i.Op == token.ARROW && n.vals[i] && (!i.CommaOk || n.parts[part{i, 0}]) {
			t := under(i.X.Type()).(*types.Chan).Elem()
			n.want(t, sentOn{n.id(t)})
		}
	case *ssa.Store:
		n.val(i.Addr)
		n.val(i.Val)
	case *ssa.Field:
		if t, p := n.field(i.X.Type(), i.Field); p != nil {
			if n.want(t, p); n.gone(i, 0) > 0 {
				return
			}
		}
		n.val(i.X)
	case *ssa.Index:
		if n.want(i.Type(), elemOf{n.id(i.Type())}); n.gone(i, 0) > 0 {
			return
		}
		n.val(i.X)
		n.val(i.Index)
	case *ssa.MapUpdate:
		n.val(i.Map)
		n.keyed(i.Key)
		if m := under(i.Map.Type()).(*types.Map); n.holds(m.Elem(), valOf{n.id(m)}) {
			n.val(i.Value)
		}
	case *ssa.Lookup:
		m, ok := under(i.X.Type()).(*types.Map)
		if !ok {
			return // a string's byte: any
		}
		if n.place(keysOf{n.id(m)}); n.forgot(keysOf{n.id(m)}) > 0 {
			return
		}
		n.val(i.X)
		n.keyed(i.Index)
		if !i.CommaOk || n.parts[part{i, 0}] {
			n.want(m.Elem(), valOf{n.id(m)})
		}
	case *ssa.Range:
		if m, ok := under(i.X.Type()).(*types.Map); ok {
			if n.place(keysOf{n.id(m)}); n.forgot(keysOf{n.id(m)}) > 0 {
				return
			}
		}
		n.val(i.X)
	case *ssa.Next:
		n.val(i.Iter)
		if r, ok := i.Iter.(*ssa.Range); ok && !i.IsString && n.parts[part{i, 2}] {
			m := under(r.X.Type()).(*types.Map)
			n.want(m.Elem(), valOf{n.id(m)})
		}
	case *ssa.MakeInterface:
		if t := i.X.Type(); n.holds(t, inBox{n.id(t)}) {
			n.val(i.X)
		}
	case *ssa.TypeAssert:
		n.val(i.X)
		if !types.IsInterface(i.AssertedType) && (!i.CommaOk || n.parts[part{i, 0}]) {
			n.want(i.AssertedType, inBox{n.id(i.AssertedType)})
		}
	case *ssa.MakeClosure:
		fn := i.Fn.(*ssa.Function)
		for j, v := range i.Bindings {
			if n.vals[fn.FreeVars[j]] {
				n.val(v)
			}
		}
	case *ssa.Slice:
		if p, ok := under(i.X.Type()).(*types.Pointer); ok {
			n.most = max(n.most, int(min(100, under(p.Elem()).(*types.Array).Len())))
		}
		n.val(i.X)
		n.val(i.Low)
		n.val(i.High)
		n.val(i.Max)
	case *ssa.MakeChan:
		n.val(i.Size)
		if c, ok := i.Size.(*ssa.Const); (!ok || c.Int64() > 16) && !n.g.keep[n.describe(countIn{i})] {
			n.miss(countIn{i})
		}
	case *ssa.MakeSlice:
		n.val(i.Len)
		n.number(i.Len)
		if n.shares[n.id(under(i.Type()).(*types.Slice).Elem())] {
			n.val(i.Cap)
		}
	case *ssa.BinOp:
		if k, _ := n.vague(i); k != nil {
			n.miss(k)
			return
		}
		n.val(i.X)
		n.val(i.Y)
		n.number(i.X)
		n.number(i.Y)
		if t := i.X.Type(); n.wide(t) {
			n.whole(t)
		}
		n.boxes(i.X.Type(), true)
		n.boxes(i.Y.Type(), true)
	case ssa.CallInstruction:
		n.callOperands(i)
	case *ssa.Panic:
		if n.thrown {
			n.val(i.X)
		}
	default:
		for _, o := range ins.Operands(nil) {
			n.val(*o)
		}
	}
}

func (n *needs) number(v ssa.Value) {
	if c, ok := v.(*ssa.Const); ok && c.Value != nil && isInt(c.Type()) {
		if i := c.Int64(); i <= 100 {
			n.most = max(n.most, int(i))
		}
	}
}

// boxes: comparing interfaces of the type reads what is in them.
func (n *needs) boxes(of types.Type, all bool) {
	if !types.IsInterface(of) {
		return
	}
	for _, t := range n.c.boxed {
		if !types.AssignableTo(t, of) || !types.Comparable(t) {
			continue
		}
		if n.wide(t) {
			n.whole(t)
		} else if _, basic := under(t).(*types.Basic); all && (!basic || !types.Identical(of, types.Universe.Lookup("error").Type())) {
			n.hold(inBox{n.id(t)})
		}
	}
}

// keyed: v is a key of a map, all parts of which say which one it is.
func (n *needs) keyed(v ssa.Value) {
	n.val(v)
	if n.wide(v.Type()) {
		n.whole(v.Type())
	}
	n.boxes(v.Type(), false)
}

// asksWhat: more is asked of what recover returns than whether it is nil.
func (n *needs) asksWhat(i *ssa.Call) bool {
	return slices.ContainsFunc(*i.Referrers(), func(r ssa.Instruction) bool {
		if b, ok := r.(*ssa.BinOp); ok && (isNil(b.X) || isNil(b.Y)) {
			return false
		}
		v, ok := r.(ssa.Value)
		return n.kept(r) || ok && n.vals[v]
	})
}

func (n *needs) callOperands(i ssa.CallInstruction) {
	cc := i.Common()
	if d, ok := i.(*ssa.Defer); ok && d.DeferStack != nil {
		n.val(d.DeferStack)
	}
	v := i.Value()
	wants := v != nil && n.vals[v]
	if name := builtin(cc); name != "" {
		switch name {
		case "append":
			n.val(cc.Args[0])
			n.val(cc.Args[1])
		case "delete":
			n.val(cc.Args[0])
			n.keyed(cc.Args[1])
		case "recover":
			if c, ok := i.(*ssa.Call); ok && !n.thrown && wants && n.asksWhat(c) {
				n.thrown, n.more = true, true
			}
		case "ssa:deferstack":
		default:
			if m, ok := under(cc.Args[0].Type()).(*types.Map); ok {
				if n.place(keysOf{n.id(m)}); n.forgot(keysOf{n.id(m)}) > 0 {
					return
				}
			}
			for _, a := range cc.Args {
				n.val(a)
			}
		}
		return
	}
	if name := n.g.coreCall(cc); name != "" {
		for _, a := range cc.Args {
			n.val(a)
			n.val(unboxed(a))
			if name == "Await" {
				n.hold(n.pointsTo(a))
			}
		}
		for _, t := range n.written(i) {
			n.reach(t)
		}
		if name == "Len" {
			for _, b := range n.c.boxed {
				if _, ok := under(b).(*types.Slice); ok {
					n.hold(inBox{n.id(b)})
				}
			}
		}
		return
	}
	o := n.c.of(i)
	if cc.IsInvoke() || cc.StaticCallee() == nil {
		n.val(cc.Value)
	} else if m, ok := cc.Value.(*ssa.MakeClosure); ok {
		n.val(m)
	}
	args := cc.Args
	for _, f := range o.fns {
		ps := f.Params
		if cc.IsInvoke() {
			if len(ps) == 0 {
				continue
			}
			if n.vals[ps[0]] {
				t := f.Signature.Recv().Type()
				n.want(t, inBox{n.id(t)})
				for _, b := range n.c.boxed { // a method of what is embedded
					if g := n.g.method(b, under(cc.Method.Signature().Recv().Type()).(*types.Interface), cc.Method); g == f {
						n.want(b, inBox{n.id(b)})
					}
				}
			}
			ps = ps[1:]
		}
		for j, p := range ps {
			if j < len(args) && n.vals[p] {
				n.val(args[j])
				if n.inLib(result{f, 0}) { // what a library counts, such as a WaitGroup
					n.number(args[j])
				}
			}
		}
		if wants {
			for j := range f.Signature.Results().Len() {
				if k := n.root(result{f, j}); n.wantsPart(v, j) && !n.res[k] && n.dims[k] == 0 {
					n.more = true
					if n.forgettable(k) {
						n.dim(k)
					} else {
						n.res[k] = true
					}
				}
			}
		}
	}
	if o.outside {
		if c := n.contextOf(i); c != nil && n.wantsPart(v, n.contextIn(v)) {
			n.val(c)
		}
		for _, s := range n.stands(i) {
			n.val(s.of)
		}
		if n.callsBack(i) {
			for _, a := range args {
				n.val(a)
				if m, ok := a.(*ssa.MakeInterface); ok {
					n.val(m.X)
					n.place(inBox{n.id(m.X.Type())})
				}
			}
		}
		for _, w := range n.written(i) {
			n.reach(w)
		}
	}
}

func (n *needs) wantsPart(v ssa.Value, i int) bool {
	if _, ok := v.Type().(*types.Tuple); !ok {
		return n.vals[v]
	}
	return n.parts[part{v, i}]
}

func isContext(t types.Type) bool {
	nt, ok := types.Unalias(t).(*types.Named)
	return ok && nt.Obj().Name() == "Context" && nt.Obj().Pkg() != nil && nt.Obj().Pkg().Path() == "context"
}

// contextOf is the context a function outside is given to return one under it, which nobody can tell from that.
func (n *needs) contextOf(i ssa.CallInstruction) (c ssa.Value) {
	if v := i.Value(); v == nil || !n.c.of(i).outside || n.contextIn(v) < 0 {
		return nil
	}
	for _, a := range i.Common().Args {
		if isContext(a.Type()) {
			if c != nil {
				return nil
			}
			c = a
		}
	}
	return c
}

// contextIn is which part of v is a context, or -1.
func (n *needs) contextIn(v ssa.Value) int {
	t, ok := v.Type().(*types.Tuple)
	if !ok {
		if isContext(v.Type()) {
			return 0
		}
		return -1
	}
	return slices.IndexFunc(slices.Collect(t.Variables()), func(v *types.Var) bool { return isContext(v.Type()) })
}

// stand is a call of lib that stands for one outside, given what may end that.
type stand struct {
	f  *ssa.Function
	of ssa.Value // nil: nothing does
}

// stands are those for i, in their order.
func (n *needs) stands(i ssa.CallInstruction) []stand {
	out := n.jobs(i)
	if f, a := n.waitsOutside(i); f != nil {
		out = append(out, stand{f, a})
	}
	return out
}

// waitsOutside: the call may last until a context it is given ends, and only a cancel in the program ends that. It is lib's
// function that says how, and what that is given.
func (n *needs) waitsOutside(i ssa.CallInstruction) (*ssa.Function, ssa.Value) {
	cc := i.Common()
	pkg, name := called(cc)
	if n.exits(i) || readers[pkg] && !cc.IsInvoke() {
		return nil, nil
	}
	if h := n.g.libs["http"]; h != nil && !n.g.inTime && cc.IsInvoke() && pkg == "net/http" && name == "RoundTrip" {
		return h.Func("Wait"), cc.Args[0]
	}
	for _, a := range cc.Args {
		if isContext(a.Type()) && n.loose[n.key(a)] {
			return n.g.libs["context"].Func("Call"), a
		}
	}
	return nil, nil
}

func (n *needs) key(v ssa.Value) any {
	switch x := v.(type) {
	case *ssa.Extract:
		return part{x.Tuple, x.Index}
	case *ssa.Const:
		return at{0}
	}
	return v
}

// contexts finds those that may be loose: made by WithCancel under one no signal and no clock ends, or come from
// who knows where in the program.
func (n *needs) contexts() {
	bare := map[any]bool{} // under nothing
	made := map[any]any{}  // by WithCancel, and what it is under
	fromLib := func(i ssa.CallInstruction) bool {
		s := i.Common().StaticCallee()
		return s != nil && (s.String() == "os/signal.NotifyContext" || s.Pkg != nil && s.Pkg.Pkg.Path() == "context")
	}
	ws := n.ways(isContext, fromLib)
	for _, f := range n.c.all {
		mine := !isLib(f)
		for ins := range instrs(f) {
			switch i := ins.(type) {
			case *ssa.MakeInterface:
				n.loose[i] = mine && isContext(i.Type())
			case *ssa.ChangeInterface:
				n.loose[i] = mine && isContext(i.Type()) && !isContext(i.X.Type())
			case *ssa.TypeAssert:
				n.loose[i] = mine && isContext(i.AssertedType)
				n.loose[part{i, 0}] = n.loose[i]
			case *ssa.Call:
				if !fromLib(i) {
					if c := n.contextOf(i); c != nil {
						if j := n.contextIn(i); width(i) > 1 {
							ws = append(ws, way{part{i, j}, n.key(c)})
						} else {
							ws = append(ws, way{i, n.key(c)})
						}
					}
					continue
				}
				switch i.Call.StaticCallee().Name() {
				case "Background", "TODO", "WithoutCancel":
					bare[i] = true
				case "WithCancel", "WithCancelCause":
					made[part{i, 0}] = n.key(i.Call.Args[0])
				case "WithValue":
					ws = append(ws, way{i, n.key(i.Call.Args[0])})
				}
			}
		}
	}
	for more := true; more; {
		more = false
		set := func(m map[any]bool, k any) {
			if !m[k] {
				m[k], more = true, true
			}
		}
		for _, w := range ws {
			if bare[w.from] {
				set(bare, w.to)
			}
			if n.loose[w.from] {
				set(n.loose, w.to)
			}
		}
		for k, p := range made {
			if bare[p] || n.loose[p] {
				set(n.loose, k)
			}
		}
	}
}
