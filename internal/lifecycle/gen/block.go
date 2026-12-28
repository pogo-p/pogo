package gen

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"regexp"
	"slices"
	"strings"
	"unicode/utf8"

	"golang.org/x/tools/go/ssa"

	"github.com/pogo-p/pogo/internal/term"
)

// waits: a goroutine may have to wait before the instruction, or others may come first.
func (g *gen) waits(ins ssa.Instruction) bool {
	switch i := ins.(type) {
	case *ssa.Send, *ssa.Select:
		return true
	case *ssa.UnOp:
		return i.Op == token.ARROW
	case *ssa.Call:
		if builtin(&i.Call) == "close" || g.n.exits(i) {
			return true
		}
		return slices.Contains([]string{"Await", "Yield", "Ending", "Count", "Signal", "Other", "Answer", "Work", "Exit"}, g.coreCall(&i.Call))
	}
	return false
}

func (w *writer) set(v ssa.Value, format string, a ...any) {
	if w.n.vals[v] {
		w.p("set1(%d, %s);", w.x.reg(v), fmt.Sprintf(format, a...))
	}
}

// run is set, or only what computing it does if nobody reads v.
func (w *writer) run(v ssa.Value, format string, a ...any) {
	if w.set(v, format, a...); !w.n.vals[v] {
		w.p(format+";", a...)
	}
}

func (w *writer) v(v ssa.Value) string { return w.val(w.x, v) }

func (w *writer) args(vs []ssa.Value) {
	for _, a := range vs {
		w.p("arg(%s);", w.v(a))
	}
}

// returnsTo: i goes on at step n, which stays a step of its own, as it is where the program is until then.
func (w *writer) returnsTo(i ssa.CallInstruction, n int) {
	if !isLib(w.x.f) {
		w.back[n] = w.told(i.Pos(), saysReturns)
	}
}

// next is a new step for what follows ins.
func (w *writer) next(ins ssa.Instruction, waits bool) int {
	n, m := w.step(""), map[int]bool{}
	w.where[n] = ins.Pos()
	maps.Copy(m, w.live[ins])
	if v, ok := ins.(ssa.Value); ok && w.n.vals[v] {
		for i := range width(v) {
			delete(m, w.x.reg(v)+i)
		}
	}
	w.lives[n] = list(m)
	if waits {
		w.x.uses(w.gen, ins, m)
		w.lives[n+waitStep] = list(m)
	}
	return n
}

// within is a new step for the rest of ins itself.
func (w *writer) within(ins ssa.Instruction) int {
	n := w.next(ins, true)
	w.lives[n] = w.lives[n+waitStep]
	return n
}

// jump goes to an edge, with the values its phis take.
func (w *writer) jump(e edge) string {
	if e.to == nil {
		return fmt.Sprintf("fr.pc = %s;", to(w.x.end))
	}
	var sets []string
	back := e.to.Dominates(w.b)
	for _, ins := range e.to.Instrs {
		phi, ok := ins.(*ssa.Phi)
		if !ok || !w.n.vals[phi] || w.n.missing(merged{phi}) {
			continue
		}
		if e.pred < 0 {
			return fmt.Sprintf("lost(%q);", "a branch left out that matters")
		}
		v := w.v(phi.Edges[e.pred])
		if back && isInt(phi.Type()) {
			v = w.widened(phi, v)
		}
		if w.n.nils.phi(phi) {
			v = "nilOr(" + v + ")"
		}
		sets = append(sets, fmt.Sprintf("%d, %s", w.x.reg(phi), v))
	}
	w.maxPhi = max(w.maxPhi, len(sets))
	phis := ""
	if len(sets) > 0 {
		phis = fmt.Sprintf("set%d(%s); ", len(sets), strings.Join(sets, ", ")) // all are read before one is set
	}
	head := w.x.heads[e.to]
	if back {
		at := w.step(fmt.Sprintf("fr.pc = %s;", to(head)))
		for _, ins := range slices.Backward(w.b.Instrs) {
			if w.where[at] = ins.Pos(); w.where[at].IsValid() {
				break
			}
		}
		w.looks[at] = "w.k = 8; "
		w.lives[at], w.lives[at+waitStep] = w.lives[head], w.lives[head]
		return fmt.Sprintf("%sround(%s, %s, %d, %v);", phis, to(head), to(at+waitStep), w.n.flow[w.x.f].level[e.to.Index], w.counted(e.to))
	}
	return fmt.Sprintf("%s%sfr.pc = %s;", phis, w.begins(w.b, e.to), to(head))
}

// begins says that a loop that ends some time was left before, if b goes on to its start from elsewhere.
func (w *writer) begins(b, head *ssa.BasicBlock) string {
	fl := w.n.flow[w.x.f]
	i := slices.IndexFunc(fl.rounds, func(r *round) bool { return r.head == head && !r.in[b] })
	if i < 0 || !slices.ContainsFunc(fl.rounds[i].outs, func(o *ssa.BasicBlock) bool {
		r, _ := fl.leaves(o)
		return r == fl.rounds[i] && w.n.branch[o]
	}) {
		return ""
	}
	return fmt.Sprintf("quits(%s, true); ", to(w.x.heads[head]))
}

func isInt(t types.Type) bool {
	b, ok := under(t).(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0
}

func (w *writer) block(b *ssa.BasicBlock) {
	w.b, w.pc = b, w.x.heads[b]
	w.where[w.pc] = b.Instrs[0].Pos()
	if w.past[b] {
		w.p("past();")
	}
	for _, ins := range b.Instrs {
		switch i := ins.(type) {
		case *ssa.If:
			es := w.edges(b)
			if len(es) == 1 {
				w.p("%s", w.jump(es[0]))
			} else {
				fl := w.n.flow[w.x.f]
				way := fmt.Sprintf("trial(%s)", w.v(i.Cond))
				if r, yes := fl.leaves(b); r != nil {
					way = fmt.Sprintf("ends(%s, %v, %s)", w.v(i.Cond), yes, to(w.x.heads[r.head]))
				} else if fl.still[b.Index] {
					way = fmt.Sprintf("stays(%s)", w.v(i.Cond))
				}
				w.p("if (%s) { %s } else { %s }", way, w.jump(es[0]), w.jump(es[1]))
			}
			w.end(0)
			return
		case *ssa.Jump:
			w.p("%s", w.jump(w.edges(b)[0]))
			w.end(0)
			return
		case *ssa.Return:
			if w.x.defs && !slices.ContainsFunc(b.Instrs, func(i ssa.Instruction) bool { _, ok := i.(*ssa.RunDefers); return ok }) {
				n, m := w.step(""), map[int]bool{} // only the body of a loop over a function defers: ssa forgets these
				w.x.uses(w.gen, i, m)
				w.lives[n] = list(m)
				w.undo(n)
			}
			w.p("args = default(seq[tVal]);")
			for j, r := range i.Results {
				switch {
				case !w.n.returned(w.x.f, j):
					w.p("arg(num(0));")
				case w.n.nils.result(w.x.f, j):
					w.p("arg(nilOr(%s));", w.v(r))
				default:
					w.p("arg(%s);", w.v(r))
				}
			}
			w.p("ret(args);")
			w.end(0)
			return
		case *ssa.Panic:
			if nt, ok := unboxed(i.X).Type().(*types.Named); ok && nt.String() == libPath+"core.Fatal" {
				w.p("fatal(%q);", said(i.X))
			} else if w.n.thrown {
				w.p("panics(%s, %q);", w.v(i.X), said(i.X))
			} else {
				w.p("crash(%q);", said(i.X))
			}
			w.end(0)
			return
		case *ssa.RunDefers:
			if w.x.defs {
				w.undo(w.next(ins, false))
			}
			continue
		}
		if !w.inModel(ins) {
			continue
		}
		if a := w.n.racy[ins]; a != nil && !w.unread(ins) {
			w.pause(ins, a)
		}
		if w.waits(ins) {
			n := w.next(ins, true)
			w.looks[n] = w.look(ins)
			w.p("fr.pc = %s;", to(n+waitStep))
			w.end(n)
			w.forget(ins)
			continue
		}
		if w.unread(ins) {
			w.forget(ins)
			continue
		}
		if !w.instr(ins) {
			w.end(0)
			return
		}
		w.forget(ins)
		w.give(ins)
	}
	w.end(0)
}

var register = regexp.MustCompile(`\br\(`)

// pause lets others come first that may change what a points to.
func (w *writer) pause(ins ssa.Instruction, a ssa.Value) {
	n := w.within(ins)
	w.looks[n] = fmt.Sprintf("w.k = 3; w.a = %s; ", register.ReplaceAllString(w.v(a), "of(r, "))
	w.p("fr.pc = %s;", to(n+waitStep))
	w.end(n)
}

// undo runs what was deferred before step n.
func (w *writer) undo(n int) {
	self := w.step("")
	w.lives[self] = w.lives[n]
	w.steps[self] = fmt.Sprintf("undo(%s, %s);", to(self), to(n))
	w.p("fr.pc = %s;", to(self))
	w.end(n)
}

// unread: all ins does is read forgotten data.
func (w *writer) unread(ins ssa.Instruction) bool {
	v, ok := ins.(ssa.Value)
	if c, call := v.(*ssa.Call); !ok || (!call || builtin(&c.Call) != "") && w.n.gone(v, 0) == 0 {
		return false
	}
	switch v := v.(type) {
	case *ssa.UnOp, *ssa.Field, *ssa.Index, *ssa.BinOp, *ssa.Phi:
		return true
	case *ssa.Call:
		if builtin(&v.Call) == "" {
			if w.n.kept(ins) {
				return false
			}
			for j := range width(v) {
				if w.dst(w.x, v, j) >= 0 && w.n.gone(v, j) == 0 {
					return false
				}
			}
			return true
		}
	}
	_, keys := w.n.from(v, 0).(keysOf)
	return keys
}

// forget makes what ins read of forgotten data anything.
func (w *writer) forget(ins ssa.Instruction) {
	v, ok := ins.(ssa.Value)
	if !ok || !w.n.vals[v] {
		return
	}
	for j := range width(v) {
		if k := w.n.gone(v, j); k > 0 {
			if d := w.dst(w.x, v, j); d >= 0 {
				w.p("set1(%d, gone(%d));", d, k)
			}
		}
	}
}

// instr writes one instruction; false if nothing follows it.
func (w *writer) instr(ins ssa.Instruction) bool {
	for _, o := range ins.Operands(nil) {
		if gl, ok := (*o).(*ssa.Global); ok && w.theirVar(gl) && !w.certain(gl) {
			if v, ok := ins.(ssa.Value); !ok || w.n.vals[v] {
				w.p("theirVar(%d, %v, %v);", w.global(gl), gl.String() == "os.Args", w.points(gl))
			}
		}
	}
	switch i := ins.(type) {
	case *ssa.Phi, *ssa.DebugRef, *ssa.Extract:
	case *ssa.Alloc:
		w.set(i, "obj()")
	case *ssa.MakeChan:
		if w.n.away[i] {
			w.set(i, "thing()") // others have it too
			break
		}
		t := under(i.Type()).(*types.Chan).Elem()
		w.set(i, "mk(%s, %v, %d)", w.v(i.Size), w.n.holds(t, sentOn{w.n.id(t)}), w.n.dims[countIn{i}])
	case *ssa.MakeMap:
		w.set(i, "dict()")
	case *ssa.MakeSlice:
		l := fmt.Sprintf("list(obj(), %s)", w.v(i.Len))
		if w.n.shares[w.n.id(under(i.Type()).(*types.Slice).Elem())] && i.Cap != i.Len {
			l = fmt.Sprintf("roomy(%s, %s)", l, w.v(i.Cap))
		}
		w.set(i, "%s", l)
	case *ssa.MakeClosure:
		if !w.n.vals[i] {
			break
		}
		f, some := i.Fn.(*ssa.Function), false
		for _, v := range f.FreeVars {
			some = some || w.n.vals[v]
		}
		if !some {
			w.set(i, "(k = 3, v = %d, o = 0)", w.fn(f).id)
			break
		}
		r := w.x.reg(i)
		w.p("set1(%d, obj()); sto(r(%d), %s);", r, r, w.v(f))
		for j, v := range i.Bindings {
			if w.n.vals[f.FreeVars[j]] {
				w.p("sto(add(r(%d), %d), %s);", r, j+1, w.v(v))
			}
		}
	case *ssa.MakeInterface:
		x := zero
		if t := i.X.Type(); w.n.holds(t, inBox{w.n.id(t)}) {
			x = w.v(i.X)
		} else if k := w.n.forgot(inBox{w.n.id(t)}); k > 0 {
			x = fmt.Sprintf("shade(%d)", k)
		}
		w.set(i, "box(%s, %d)", x, w.typ(i.X.Type()))
	case *ssa.ChangeInterface:
		w.set(i, "%s", w.v(i.X))
	case *ssa.ChangeType:
		w.set(i, "%s", w.v(i.X))
	case *ssa.MultiConvert:
		w.set(i, "%s", w.v(i.X))
	case *ssa.Convert:
		from, to := i.X.Type(), i.Type()
		bits, unsigned := size(to)
		switch had, positive := size(from); {
		case types.Identical(under(from), under(to)), bits > 0 && had > 0 && (bits >= had && unsigned == positive || bits > had && positive):
			w.set(i, "%s", w.v(i.X))
		case bits > 0 && had > 0:
			w.set(i, "sized(%s, %d, %v)", w.v(i.X), bits, unsigned)
		default:
			if _, ok := under(from).(*types.Slice); ok {
				w.set(i, "text(%s)", w.v(i.X))
			} else {
				w.set(i, "made(%s)", w.v(i.X))
			}
		}
	case *ssa.SliceToArrayPointer:
		w.set(i, "read(%s)", w.v(i.X))
	case *ssa.TypeAssert:
		w.assert(i)
	case *ssa.FieldAddr:
		if o := w.offset(deref(i.X.Type()), i.Field); o < 0 {
			w.set(i, "outer()")
		} else {
			w.set(i, "add(%s, %d)", w.v(i.X), o)
		}
	case *ssa.Field:
		o := w.offset(i.X.Type(), i.Field)
		switch {
		case o < 0:
			w.set(i, "some()")
		case w.n.wide(i.Type()):
			w.set(i, "fld(%s, %d)", w.v(i.X), o)
		default:
			w.set(i, "part1(%s, %d)", w.v(i.X), o)
		}
	case *ssa.Index:
		if b, ok := under(i.X.Type()).(*types.Basic); ok && b.Info()&types.IsString != 0 {
			w.set(i, "some()")
		} else if at := w.inArray(i.X, i.Index, under(i.X.Type()), true); w.n.wide(i.Type()) {
			w.set(i, "%s", at)
		} else {
			w.set(i, "read(%s)", at)
		}
	case *ssa.IndexAddr:
		looks := !slices.ContainsFunc(*i.Referrers(), func(r ssa.Instruction) bool {
			l, ok := r.(*ssa.UnOp)
			return !ok || l.Op != token.MUL
		})
		if s, ok := under(i.X.Type()).(*types.Slice); ok {
			w.set(i, "at(%s, %s, %d, %v)", w.v(i.X), w.v(i.Index), max(1, w.elemSize(s.Elem())), looks)
		} else {
			w.set(i, "%s", w.inArray(i.X, i.Index, under(deref(i.X.Type())), looks))
		}
	case *ssa.Store:
		if t := i.Val.Type(); w.n.wide(t) {
			w.p("into(%s, %s, %d);", w.v(i.Addr), w.v(i.Val), w.size(t))
		} else {
			w.p("sto(%s, %s);", w.v(i.Addr), w.v(i.Val))
		}
	case *ssa.UnOp:
		w.unary(i)
	case *ssa.BinOp:
		w.binary(i)
	case *ssa.Lookup:
		if _, ok := under(i.X.Type()).(*types.Map); !ok {
			w.set(i, "some()")
			break
		}
		if ok := -1; w.n.vals[i] {
			if i.CommaOk {
				ok = w.dst(w.x, i, 1)
			}
			w.p("get(%s, %s, %d, %d, %d);", w.v(i.X), w.v(i.Index), w.whole(i.Index.Type()), w.dst(w.x, i, 0), ok)
		}
	case *ssa.MapUpdate:
		m := under(i.Map.Type()).(*types.Map)
		x := zero
		if w.n.holds(m.Elem(), valOf{w.n.id(m)}) {
			x = w.v(i.Value)
		}
		w.p("put(%s, %s, %d, %s);", w.v(i.Map), w.v(i.Key), w.whole(i.Key.Type()), x)
	case *ssa.Range:
		if m, ok := under(i.X.Type()).(*types.Map); ok {
			if w.n.forgot(keysOf{w.n.id(m)}) == 0 {
				w.set(i, "iter(%s)", w.v(i.X))
			}
		} else {
			n := fmt.Sprintf("letters(%s)", w.v(i.X))
			if k, ok := i.X.(*ssa.Const); ok {
				n = fmt.Sprintf("small(%d)", utf8.RuneCountInString(constant.StringVal(k.Value)))
			}
			w.set(i, "runes(%s)", n)
		}
	case *ssa.Next:
		next := "nextOf"
		if i.IsString {
			next = "nextRune"
		}
		w.p("%s(%s, %d, %d, %d);", next, w.v(i.Iter), w.x.reg(i), w.dst(w.x, i, 1), w.dst(w.x, i, 2))
	case *ssa.Slice:
		w.slice(i)
	case *ssa.Go:
		if name := builtin(i.Common()); name != "" && name != "close" {
			w.p("lost(%q);", "go "+name)
			return true
		}
		s := len(w.sites)
		w.sites = append(w.sites, site{i, nil})
		w.starts(i, func(f string) string { return fmt.Sprintf("spawn(%d, %s);", s, f) })
	case *ssa.Defer:
		w.deferred(i)
	case *ssa.Call:
		return w.call(i)
	default:
		w.p("lost(%q);", fmt.Sprintf("%T", ins))
	}
	return true
}

// inArray is where element i of the array a is.
func (w *writer) inArray(a, i ssa.Value, t types.Type, looks bool) string {
	of, ok := t.(*types.Array)
	if !ok {
		return "outer()" // of one of several types
	}
	return fmt.Sprintf("atA(%s, %s, %d, num(%d), %v)", w.v(a), w.v(i), max(1, w.elemSize(of.Elem())), min(of.Len(), large-1), looks)
}

func (w *writer) assert(i *ssa.TypeAssert) {
	v, d, ok := w.v(i.X), w.dst(w.x, i, 0), -2
	if i.CommaOk {
		ok = w.dst(w.x, i, 1)
	}
	if types.IsInterface(i.AssertedType) {
		k := slices.IndexFunc(w.ifaces, func(t types.Type) bool { return types.Identical(t, i.AssertedType) })
		if k < 0 {
			k = len(w.ifaces)
			w.ifaces = append(w.ifaces, i.AssertedType)
		}
		w.p("asserted(%s, has_%d(typeOf(%s)), false, %d, %d);", v, k, v, d, ok)
		return
	}
	if nt, isNamed := types.Unalias(deref(i.AssertedType)).(*types.Named); isNamed && nt.Obj().Pkg() != nil && strings.HasPrefix(nt.Obj().Pkg().Path(), libPath) {
		v = "ours(" + v + ")"
	}
	w.p("asserted(%s, typeOf(%s) == %d, true, %d, %d);", v, v, w.typ(i.AssertedType), d, ok)
}

// certain: what a library's variable holds is one certain thing, such as io.EOF.
func (w *writer) certain(v *ssa.Global) bool {
	return types.Implements(deref(v.Type()), errorType) || w.points(v) && !w.n.sames.written(v)
}

// points: v is a variable of Go's own that points to something from the start.
func (w *writer) points(v *ssa.Global) bool {
	switch under(deref(v.Type())).(type) {
	case *types.Interface, *types.Pointer:
		return w.std[v.Pkg.Pkg.Path()]
	}
	return false
}

func (w *writer) unary(i *ssa.UnOp) {
	switch i.Op {
	case token.MUL:
		if gl, ok := i.X.(*ssa.Global); ok && w.theirVar(gl) && w.certain(gl) {
			w.set(i, "%s", w.v(gl))
			return
		}
		if w.n.wide(i.Type()) {
			w.set(i, "out(%s, %d)", w.v(i.X), w.size(i.Type()))
		} else {
			how := "read"
			if strings.HasPrefix(i.Parent().String(), "(*"+libPath+"sync.WaitGroup)") {
				how = "ld" // it says itself when what one waits for has come
			}
			w.set(i, "%s(%s)", how, w.v(i.X))
		}
	case token.NOT:
		w.set(i, "not(%s)", w.v(i.X))
	case token.SUB:
		w.set(i, "bin(2, num(0), %s)", w.v(i.X))
	default:
		w.set(i, dunno)
	}
}

// said is what a panic with v says, if the program's text has it.
func said(v ssa.Value) string {
	if c, ok := unboxed(v).(*ssa.Const); ok && c.Value != nil && c.Value.Kind() == constant.String {
		if s := term.Line(constant.StringVal(c.Value)); s != "" && len(s) <= lineShown {
			return strings.NewReplacer("{", "(", "}", ")").Replace(s) // those would ask for something to print
		}
	}
	return "panic"
}

func (w *writer) binary(i *ssa.BinOp) {
	if w.n.vals[i] && w.n.flow[w.x.f].steady[i] {
		w.p("firm = true;")
		defer w.p("firm = false;")
	}
	l, r := w.v(i.X), w.v(i.Y)
	if n := w.whole(i.X.Type()); n != 0 {
		is := fmt.Sprintf("lacks(%d)", n)
		if n > 0 {
			is = fmt.Sprintf("equal(%s, %s, %d)", l, r, n)
		}
		if i.Op == token.NEQ {
			is = "not(" + is + ")"
		}
		w.set(i, "%s", is)
		return
	}
	if _, unsigned := size(i.X.Type()); unsigned {
		if op := i.Op; isZero(i.Y) && (op == token.GEQ || op == token.LSS) {
			w.set(i, "bool1(%v)", op == token.GEQ)
			return
		} else if isZero(i.X) && (op == token.LEQ || op == token.GTR) {
			w.set(i, "bool1(%v)", op == token.LEQ)
			return
		}
	}
	switch i.Op {
	case token.EQL:
		w.set(i, "eq(%s, %s)", l, r)
	case token.NEQ:
		w.set(i, "not(eq(%s, %s))", l, r)
	case token.LSS:
		w.set(i, "bin(4, %s, %s)", l, r)
	case token.LEQ:
		w.set(i, "bin(5, %s, %s)", l, r)
	case token.GTR:
		w.set(i, "bin(4, %s, %s)", r, l)
	case token.GEQ:
		w.set(i, "bin(5, %s, %s)", r, l)
	default:
		op := map[token.Token]int{token.ADD: 1, token.SUB: 2, token.MUL: 3, token.REM: 6, token.QUO: 7, token.SHR: 8, token.SHL: 9}[i.Op]
		if !isInt(i.Type()) || op == 0 {
			w.set(i, "mixed(%s, %s)", l, r)
			return
		}
		if bits, unsigned := size(i.Type()); bits < 32 || unsigned && op == 2 {
			w.set(i, "sized(bin(%d, %s, %s), %d, %v)", op, l, r, bits, unsigned)
			return
		}
		w.set(i, "bin(%d, %s, %s)", op, l, r)
	}
}

func (w *writer) slice(i *ssa.Slice) {
	lo, hi := zero, zero
	if i.Low != nil {
		lo = w.v(i.Low)
	}
	if i.High != nil {
		hi = w.v(i.High)
	}
	switch t := under(i.X.Type()).(type) {
	case *types.Pointer:
		a := under(t.Elem()).(*types.Array)
		w.set(i, "part(list(%s, num(%d)), %s, %s, %v, %d)", w.v(i.X), a.Len(), lo, hi, i.High == nil, max(1, w.elemSize(a.Elem())))
	case *types.Slice:
		cut := fmt.Sprintf("part(%s, %s, %s, %v, %d)", w.v(i.X), lo, hi, i.High == nil, max(1, w.elemSize(t.Elem())))
		if w.n.shares[w.n.id(t.Elem())] {
			most := "num(-1)"
			if i.Max != nil {
				most = w.v(i.Max)
			}
			cut = fmt.Sprintf("cut(%s, %s, %s, %s)", cut, w.v(i.X), lo, most)
		}
		w.set(i, "%s", cut)
	default:
		w.set(i, "some()")
	}
}

// target passes the arguments and says which function is called.
func (w *writer) target(i ssa.CallInstruction) string {
	c := i.Common()
	if c.IsInvoke() {
		v := w.v(c.Value)
		key := fmt.Sprintf("method_%d_%s", w.n.id(under(c.Method.Signature().Recv().Type())), c.Method.Name())
		w.asked[key] = c.Method
		w.p("arg(inside(%s));", v)
		w.args(c.Args)
		return fmt.Sprintf("%s(%s)", key, v)
	}
	w.args(c.Args)
	if builtin(c) == "close" {
		return closes
	}
	if f := w.callee(c); f != nil {
		if _, closure := c.Value.(*ssa.MakeClosure); !closure {
			return w.v(f)
		}
	}
	f := w.v(c.Value)
	if _, closure := c.Value.(*ssa.MakeClosure); !closure {
		is := fmt.Sprintf("%s.k != 1 && %s.k != 3", f, f)
		for _, g := range w.c.of(i).fns {
			is += fmt.Sprintf(" || codeOf(%s) == %d", f, w.fn(g).id)
		}
		w.p("if (!(%s)) { lost(%q); }", is, "which function is called")
	}
	return f
}

// methodTables are which of the program's methods a call through an interface reaches, by the type in it.
func (g *gen) methodTables(p func(string, ...any)) {
	for _, key := range slices.Sorted(maps.Keys(g.asked)) {
		m := g.asked[key]
		it := under(m.Signature().Recv().Type()).(*types.Interface)
		p("  fun %s(b: tVal): tVal {\n    var t: int;\n    b = found(b);\n    if (b.k == 0) { return b; }\n    t = typeOf(b);", key)
		for i, t := range g.types {
			if f := g.method(t, it, m); g.byFn[f] != nil {
				p("    if (t == %d) { return (k = 3, v = %d, o = 0); }", i+1, g.byFn[f].id)
			} else if f != nil && g.n.alive[f] {
				p("    if (t == %d) { lost(%q); return unheard(); }", i+1, "what "+m.Name()+" is called of")
			} else if f != nil {
				p("    if (t == %d) { return unheard(); }", i+1)
			}
		}
		p("    if (b.k == 4) { return b; }\n    return outer();\n  }")
	}
	g.shapes(p)
	p("  fun wraps(f: tVal, i: tVal): tVal {\n    if (f.k != 0 && f.k != 6 || i.k != 0) { return dunno(); }")
	for _, s := range slices.Sorted(maps.Keys(g.strs)) {
		if at := wrapped(s); len(at) > 0 && s[0] == '"' {
			for _, j := range at {
				p("    if (f.v == %d && i.v == %d) { return num(1); }", g.strs[s], j)
			}
		}
	}
	p("    return num(0);\n  }")
	p("  fun parts(t: int): int {") // of a struct in an interface, see whole
	for i, t := range g.types {
		if n := g.whole(t); n != 0 {
			p("    if (t == %d) { return %d; }", i+1, n)
		}
	}
	p("    return 0;\n  }")
	for k, it := range g.ifaces {
		p("  fun has_%d(t: int): bool {", k)
		for i, t := range g.types {
			if !types.IsInterface(t) && types.Implements(t, under(it).(*types.Interface)) {
				p("    if (t == %d) { return true; }", i+1)
			}
		}
		p("    return false;\n  }")
	}
}

func (w *writer) deferred(i *ssa.Defer) {
	if name := builtin(i.Common()); name == "close" {
		w.p("%s", w.later(i, w.target(i)))
	} else if name != "" {
		w.p("lost(%q);", "a deferred "+name)
	} else {
		w.starts(i, func(f string) string { return w.later(i, f) })
	}
}

// starts passes the arguments of a go or defer statement, and do says what becomes of the function called.
func (w *writer) starts(i ssa.CallInstruction, do func(f string) string) {
	o := w.c.of(i)
	for _, f := range o.fns {
		if w.n.alive[f] {
			w.fn(f)
		}
	}
	switch {
	case !o.outside || !w.n.actsOutside(i):
		w.p("%s", do(w.target(i)))
	case len(o.fns) == 0:
		args, f := w.apart(i)
		w.p("%s%s", args, do(f))
	default:
		args, f := w.apart(i)
		w.either(w.target(i), args+do(f), do("callee"))
	}
}

// either does the one if f is a library's function, and the other, to callee, if it is the program's.
func (w *writer) either(f, theirs, ours string) {
	w.p("callee = %s; if (callee.k == 2 && callee != unheard()) { args = default(seq[tVal]); %s } else { %s } callee = default(tVal);", f, theirs, ours)
}

// apart makes the library call i a function of its own in the model: what passes the values it needs, and its name.
func (w *writer) apart(i ssa.CallInstruction) (args, f string) {
	x := &fn{f: w.x.f, regs: map[ssa.Value]int{}}
	start := w.step("")
	w.where[start] = i.Pos()
	in := &writer{gen: w.gen, x: x, b: w.b, pc: start}
	in.library(i)
	in.p("ret(default(seq[tVal]));")
	in.end(0)
	all := x.all()
	for n := start; n < len(w.steps); n++ {
		w.lives[n] = all
		if _, waits := w.lives[n+waitStep]; waits {
			w.lives[n+waitStep] = all
		}
	}
	for _, v := range slices.SortedFunc(maps.Keys(x.regs), func(a, b ssa.Value) int { return x.regs[a] - x.regs[b] }) {
		for part := range width(v) {
			args += fmt.Sprintf("arg(r(%d)); ", w.x.reg(v)+part)
		}
	}
	w.aparts = append(w.aparts, start)
	return args, fmt.Sprintf("(k = 3, v = %d, o = 0)", apartID(len(w.aparts)-1))
}

// apartID is the number of the nth of those functions.
func apartID(n int) int { return -3 - n }

// later defers a call of f; one in the body of a loop over a function runs when the function around that ends.
func (w *writer) later(i *ssa.Defer, f string) string {
	if i.DeferStack != nil {
		return fmt.Sprintf("laterIn(%s, %s);", w.v(i.DeferStack), f)
	}
	return fmt.Sprintf("later(%s);", f)
}

// call writes a call; false if nothing follows it.
func (w *writer) call(i *ssa.Call) bool {
	c := &i.Call
	if name := builtin(c); name != "" {
		w.builtin(i, name)
		return true
	}
	if name := w.coreCall(c); name != "" {
		a := func(j int) string { return w.v(unboxed(c.Args[j])) }
		switch name {
		case "Goexit":
			w.p("goexit();")
			return false
		case "Under", "Ended", "Armed", "Known", "Owned", "Forgotten", "Like":
			w.set(i, "%s(%s)", strings.ToLower(name), a(0))
		case "Some":
			w.set(i, "some()")
		case "Cancel":
			w.run(i, "cancel(%s)", a(0))
		case "Came":
			w.p("came(%s);", a(0))
		case "Settled":
			w.p("settled(%s);", a(0))
		case "Maybe":
			w.set(i, "outer()")
		case "Comes":
			w.set(i, "comes()")
		case "Requests":
			w.set(i, "num(%d)", w.requests)
		case "Raised":
			w.set(i, "num(%d)", map[bool]int{true: 1}[w.most > goroutines])
		case "Meets":
			w.set(i, "num(%d)", map[bool]int{true: 1}[w.c.meets()])
		case "Few":
			w.p("few();")
		case "Returns":
		case "Guess":
			w.p("rests();")
		case "Arm":
			w.p("arm(%s, %s);", a(0), a(1))
		case "Fill":
			w.fill(i)
		case "Wraps":
			w.set(i, "wraps(%s, %s)", a(0), a(1))
		case "Swap":
			w.p("swap(%s, %d, %s, %s);", a(0), w.boxed(unboxed(c.Args[0])), a(1), a(2))
		case "Len":
			if w.boxed(unboxed(c.Args[0])) == 0 {
				w.set(i, "len(inside(%s))", a(0))
			} else {
				w.set(i, "len(%s)", a(0))
			}
		default:
			w.p("lost(%q);", name)
		}
		w.fails(i)
		return true
	}
	o := w.c.of(i)
	if len(o.fns) == 0 {
		w.library(i)
		return true
	}
	for _, f := range o.fns {
		if w.n.alive[f] || w.n.vals[i] {
			w.fn(f)
		}
	}
	f := w.target(i)
	n := w.next(i, false)
	w.returnsTo(i, n)
	d, wide := -1, 0
	if w.n.vals[i] {
		d, wide = w.x.reg(i), width(i)
	}
	if x := w.n.fails[i]; x != nil {
		w.p("hard = %s;", x.when())
	}
	if o.outside && w.n.actsOutside(i) {
		m := w.within(i)
		w.either(f, fmt.Sprintf("fr.pc = %s;", to(m)), fmt.Sprintf("call(callee, %d, %d, %s, false);", d, wide, to(n)))
		w.end(m)
		w.library(i)
		w.p("fr.pc = %s;", to(n))
	} else {
		w.p("call(%s, %d, %d, %s, false);", f, d, wide, to(n))
	}
	w.end(n)
	return true
}

// library is a call of what isn't translated. It returns, once a context it is given ends if that is the program's to end;
// what it is given to call it may call at any time.
func (w *writer) library(i ssa.CallInstruction) {
	c := i.Common()
	name := "a function from outside"
	if f := c.StaticCallee(); f != nil {
		name = f.String()
	} else if c.IsInvoke() {
		name = c.Method.FullName()
	}
	for _, s := range w.n.stands(i) {
		n := w.within(i)
		w.returnsTo(i, n)
		w.p("arg(%s); call(%s, -1, 0, %s, false);", w.v(s.of), w.v(s.f), to(n))
		w.end(n)
	}
	if w.n.lentLock(i) {
		w.p("lost(%q);", "what "+name+" does with a lock")
	}
	for _, f := range w.n.calledBack(i) {
		w.handedTo(i, f)
	}
	w.again(i)
	w.fill(i)
	if v := i.Value(); v != nil && w.n.vals[v] {
		came := w.n.contextOf(i)
		if _, ok := v.Type().(*types.Tuple); !ok {
			from := "some()"
			if came != nil {
				from = w.v(came)
			}
			if n, ok := atLeast[name]; ok {
				from = fmt.Sprintf("over(%d)", n)
			}
			w.p("set1(%d, %s);", w.x.reg(v), from)
			w.fails(i)
			return
		}
		for j := range width(v) {
			if d := w.dst(w.x, v, j); d >= 0 {
				if came != nil && j == w.n.contextIn(v) {
					w.p("set1(%d, %s);", d, w.v(came))
					continue
				}
				w.p("set1(%d, some());", d)
			}
		}
		w.fails(i)
	}
}

// fails is a call of the outside that may fail, or bring nothing, time after time.
func (w *writer) fails(i ssa.CallInstruction) {
	c, ok := i.(*ssa.Call)
	if !ok || w.n.fails[c] == nil {
		return
	}
	sets := ""
	for _, j := range slices.Sorted(maps.Keys(w.n.fails[c].parts)) {
		if d := w.dst(w.x, c, j); d >= 0 {
			v := zero
			if isError(c.Call.Signature().Results().At(j).Type()) {
				v = fmt.Sprintf("failure(%d, true)", w.global(c))
			} else if asksKind(c) {
				v = fmt.Sprintf("failure(%d, false)", w.global(c))
			}
			sets += fmt.Sprintf(" set1(%d, %s);", d, v)
		}
	}
	if sets != "" {
		w.p("if (fails(%s)) {%s }", w.n.fails[c].when(), sets)
	}
}

// when is where a loop comes to it that it may keep from looking whether to stop.
func (f *failing) when() string {
	if f.in {
		return "true"
	}
	return "fr.hard"
}

// fill is what i writes to what it is given.
func (w *writer) fill(i ssa.CallInstruction) {
	for _, t := range w.n.written(i) {
		w.p("fill(%s, %d, %v);", w.v(t.v), w.boxed(t.v), t.how == given)
	}
}

// boxed is the number of v's type, 0 if it is an interface.
func (w *writer) boxed(v ssa.Value) int {
	if types.IsInterface(v.Type()) {
		return 0
	}
	return w.typ(v.Type())
}

// atLeast is the smallest number some functions return.
var atLeast = map[string]int{
	"runtime.NumCPU": 1, "runtime.GOMAXPROCS": 1, "runtime.NumGoroutine": 1, "os.Getpid": 1,
	"strings.Count": 0, "bytes.Count": 0, "unicode/utf8.RuneCountInString": 0, "unicode/utf8.RuneCount": 0,
	"math/rand.Intn": 0, "math/rand.Int": 0, "math/rand.Int63": 0, "math/rand/v2.IntN": 0, "math/rand/v2.Int": 0, "math/rand/v2.N": 0,
}

// give keeps what the library may get of what ins makes.
func (w *writer) give(ins ssa.Instruction) {
	if len(w.n.givenOf(ins)) == 0 {
		return
	}
	v := ins.(ssa.Value)
	at := fmt.Sprintf("(k = 1, v = -%d, o = 0)", w.global(v))
	w.p("sto(%s, num(1)); sto(add(%s, 1), %s);", at, at, w.v(unboxed(v)))
}

func isMethod(f *ssa.Function) bool {
	return f.Signature.Recv() != nil && len(f.FreeVars) == 0 && len(f.Params) > 0
}

// again calls what the library was given before, or not.
func (w *writer) again(i ssa.CallInstruction) {
	var done []*ssa.Function
	for _, g := range w.n.given(i) {
		if slices.Contains(done, g.f) || slices.Contains(w.c.of(i).handed, g.f) {
			continue
		}
		done = append(done, g.f)
		at, next := w.gift(i, g.f), w.within(i)
		w.p("fr.pc = %s; again(%s, %d);", to(next), at, len(g.f.Params))
		w.end(next)
	}
}

// gift is f as the library has it at i.
func (w *writer) gift(i ssa.CallInstruction, f *ssa.Function) string {
	id := 0
	if w.fn(f); isMethod(f) {
		id = w.fn(f).id
	}
	at := ""
	for _, g := range w.n.givenAs(i, f) {
		if _, plain := g.from.(*ssa.Function); plain {
			return w.v(g.from)
		}
		at += fmt.Sprintf("cells += (sizeof(cells), %d); ", w.global(g.from))
	}
	w.p("%s", at)
	return fmt.Sprintf("given(%d)", id)
}

// handedTo: the library has f once i begins, as an argument or as a method of what is in one.
func (w *writer) handedTo(i ssa.CallInstruction, f *ssa.Function) {
	s := len(w.sites)
	w.sites = append(w.sites, site{i, f})
	x, at := w.fn(f), "outer()"
	if len(w.n.givenAs(i, f)) > 0 {
		at = w.gift(i, f)
	} else {
		for _, a := range i.Common().Args {
			if slices.Contains(w.c.handed(a), f) {
				at = w.v(unboxed(a))
			}
		}
		if isMethod(f) { // with what it is of
			at = fmt.Sprintf("bound(%d, %s)", x.id, at)
		}
	}
	next := w.within(i)
	w.p("fr.pc = %s; handed(%s, %d, %d);", to(next), at, len(f.Params), s)
	w.end(next)
}

func (w *writer) builtin(i *ssa.Call, name string) {
	a := i.Call.Args
	switch name {
	case "len", "cap":
		switch under(a[0].Type()).(type) {
		case *types.Map:
			w.set(i, "size(%s)", w.v(a[0]))
		case *types.Slice:
			w.set(i, "len(%s)", w.v(a[0]))
		case *types.Chan:
			w.set(i, dunno)
		default:
			w.set(i, "some()")
		}
	case "append":
		if s, ok := under(a[0].Type()).(*types.Slice); ok {
			if b, ok := under(a[1].Type()).(*types.Basic); ok && b.Info()&types.IsString != 0 {
				w.set(i, "some()")
				break
			}
			n := w.elemSize(s.Elem())
			if n > 0 && w.n.shares[w.n.id(s.Elem())] {
				w.set(i, "grown(%s, %s, %d)", w.v(a[0]), w.v(a[1]), n)
			} else {
				w.set(i, "joined(%s, %s, %d, %v)", w.v(a[0]), w.v(a[1]), n, n > 0)
			}
		}
	case "copy":
		if s, ok := under(a[0].Type()).(*types.Slice); ok {
			w.run(i, "copied(%s, %s, %d)", w.v(a[0]), w.v(a[1]), w.elemSize(s.Elem()))
		}
	case "delete":
		w.p("del(%s, %s, %d);", w.v(a[0]), w.v(a[1]), w.whole(a[1].Type()))
	case "clear":
		if s, ok := under(a[0].Type()).(*types.Slice); ok {
			w.p("zero(%s, %d);", w.v(a[0]), w.elemSize(s.Elem()))
		} else {
			w.p("empty(%s);", w.v(a[0]))
		}
	case "recover":
		w.run(i, "caught(%v)", w.n.vals[i] && w.n.asksWhat(i))
	case "ssa:wrapnilchk":
		w.set(i, "%s", w.v(a[0]))
	case "ssa:deferstack":
		w.set(i, "num(sizeof(st) + 1)")
	case "min", "max":
		w.set(i, dunno)
	default:
		w.set(i, "some()")
	}
}

func (w *writer) look(ins ssa.Instruction) string {
	val := func(v ssa.Value) string { return register.ReplaceAllString(w.v(v), "of(r, ") }
	c := func(send bool, ch ssa.Value, v ssa.Value, to int) string {
		x := zero
		if send {
			if t := v.Type(); w.n.holds(t, sentOn{w.n.id(t)}) {
				x = val(v)
			}
		}
		return fmt.Sprintf("w.cs += (sizeof(w.cs), (puts = %v, ch = %s, x = %s, dst = %d, t = %d, brief = %v, room = %v)); ", send, val(ch), x, to, w.n.chanKind(ch), justSet(ch, ins), w.toldSend(ins))
	}
	switch i := ins.(type) {
	case *ssa.Send:
		return "w.k = 1; " + c(true, i.Chan, i.X, -1)
	case *ssa.UnOp:
		s := "w.k = 1; "
		if i.CommaOk {
			if ok := w.dst(w.x, i, 1); ok >= 0 {
				s += fmt.Sprintf("w.ok = %d; ", ok)
			}
		}
		return s + c(false, i.X, nil, w.dst(w.x, i, 0))
	case *ssa.Select:
		s := fmt.Sprintf("w.k = 1; w.d = %d; w.ok = %d; w.dflt = %v; ", w.dst(w.x, i, 0), w.dst(w.x, i, 1), !i.Blocking)
		n := 2
		for _, st := range i.States {
			if st.Dir == types.SendOnly {
				s += c(true, st.Chan, st.Send, -1)
			} else {
				s += c(false, st.Chan, nil, w.dst(w.x, i, n))
				n++
			}
		}
		return s
	case *ssa.Call:
		if builtin(&i.Call) == "close" {
			return fmt.Sprintf("w.k = 5; w.a = %s; ", val(i.Call.Args[0]))
		}
		if w.n.exits(i) {
			return "w.k = 6; "
		}
		var a ssa.Value
		if len(i.Call.Args) > 0 {
			a = unboxed(i.Call.Args[0])
		}
		switch w.coreCall(&i.Call) {
		case "Await":
			return fmt.Sprintf("w.k = 2; w.a = %s; ", val(a))
		case "Ending":
			return fmt.Sprintf("w.k = 9; w.a = %s; ", val(a))
		case "Count":
			return fmt.Sprintf("w.k = 10; w.a = %s; ", val(a))
		case "Yield":
			return fmt.Sprintf("w.k = 3; w.a = %s; ", val(a))
		case "Signal":
			return "w.k = 4; "
		case "Other":
			return "w.k = 4; w.a = num(1); "
		case "Answer":
			return fmt.Sprintf("w.k = 7; w.a = %s; ", val(a))
		case "Work":
			return fmt.Sprintf("w.k = 11; w.a = %s; ", val(a))
		}
	}
	return "w.k = 6; "
}

// code is the P of all that depends on the program.
func (g *gen) code(roots []*ssa.Function) string {
	var w strings.Builder
	p := func(f string, a ...any) { fmt.Fprintf(&w, f+"\n", a...) }
	// what main runs in: the packages' variables, main, and then the process ends, though others may come first
	boot := len(g.steps)
	if len(g.sites) >= 1000 { // ghost in core.p has no room for more
		g.step(`lost("a thousand places where goroutines start");`)
	}
	for _, f := range roots {
		if x := g.byFn[f]; x != nil {
			begins := ""
			if f == g.main.Func("main") {
				begins = "begun = true; "
			}
			g.step(begins + fmt.Sprintf("call((k = 3, v = %d, o = 0), -1, 0, %s, false);", x.id, to(len(g.steps)+1)))
			g.lives[len(g.steps)] = nil
		}
	}
	g.step(fmt.Sprintf("fr.pc = %s;", to(waitStep+len(g.steps)+1)))
	g.looks[len(g.steps)] = "w.k = 6; "
	if g.work {
		g.looks[len(g.steps)] = "w.k = 12; "
	}
	g.step("ret(default(seq[tVal]));")
	shutAt := g.step(fmt.Sprintf("fr.pc = %s;", to(waitStep+len(g.steps)+1))) // a deferred close
	g.looks[shutAt+1] = "w.k = 5; w.a = of(r, 0); "
	g.lives[shutAt+1+waitStep] = []int{0}
	g.step("ret(default(seq[tVal]));")
	// a library that calls the function in 0, with as many parameters as 1 says, any number of times
	calls := g.step("")
	again := g.step("moved = true;")
	g.looks[again] = "w.k = 8; "
	g.lives[again], g.lives[again+waitStep], g.lives[calls] = []int{0, 1}, []int{0, 1}, []int{0, 1}
	g.steps[calls] = fmt.Sprintf("if (coin()) { fr.pc = %s; } else { outers(r(1).v); call(r(0), -1, 0, %s, false); }", to(g.step("ret(default(seq[tVal]));")), to(again))
	g.steps[again] = fmt.Sprintf("round(%s, %s, 1, false);", to(calls), to(again+waitStep))
	entries := map[int]bool{boot: true, shutAt: true, calls: true}
	for _, x := range g.fns {
		entries[x.heads[x.f.Blocks[0]]] = true
	}
	for n := range g.back {
		entries[n] = true
	}
	begins := map[int]int{0: boot, -1: shutAt, -2: calls}
	for n, start := range g.aparts {
		entries[start], begins[apartID(n)] = true, start
	}
	at := g.merge(entries)

	tree := func(what string, at []int, body func(int) string) { // what each number in at, sorted, comes to
		var split func(lo, hi int, in string)
		split = func(lo, hi int, in string) {
			if hi-lo <= 1 {
				if lo < hi {
					p("%sif (%s == %d) { %s", in, what, at[lo], body(at[lo]))
				}
				return
			}
			mid := (lo + hi) / 2
			p("%sif (%s < %d) {", in, what, at[mid])
			split(lo, mid, in+" ")
			p("%s} else {", in)
			split(mid, hi, in+" ")
			p("%s}", in)
		}
		split(0, len(at), "    ")
	}
	var all, ws, ls []int
	for i, s := range g.steps {
		if i > 0 && s != "" {
			all = append(all, i)
		}
	}
	for i := range g.looks {
		ws = append(ws, i+waitStep)
	}
	for i := range g.lives {
		if len(g.lives[i]) > 0 {
			ls = append(ls, i)
		}
	}
	slices.Sort(ws)
	slices.Sort(ls)
	for n := 2; n <= g.maxPhi; n++ {
		var ps, do []string
		for i := range n {
			ps, do = append(ps, fmt.Sprintf("i%d: int, v%d: tVal", i, i)), append(do, fmt.Sprintf("set1(i%d, v%d);", i, i))
		}
		p("  fun set%d(%s) { %s }", n, strings.Join(ps, ", "), strings.Join(do, " "))
	}
	p("  fun exec(pc: int) {")
	tree("pc", all, func(i int) string { return g.steps[i] + "}" + g.quoted(i) })
	p("  }\n  fun look(pc: int, r: map[int, tVal]): tWait {\n    var w: tWait;\n    w.d = -1; w.ok = -1;")
	tree("pc", ws, func(i int) string { return g.looks[i-waitStep] + "}" + g.quoted(i) })
	p("    return w;\n  }\n  fun live(pc: int): seq[int] {\n    var s: seq[int];")
	fill := func(to string, ns []int) string {
		s := ""
		for i, n := range ns {
			s += fmt.Sprintf("%s += (%d, %d); ", to, i, n)
		}
		return s
	}
	tree("pc", ls, func(i int) string { return fill("s", g.lives[i]) + "}" + g.said(i) })
	p("    return s;\n  }")
	byID := func(name string, others map[int]int, of func(*fn) int) {
		to := maps.Clone(others)
		for _, x := range g.fns {
			if n := of(x); n != 0 {
				to[x.id] = n
			}
		}
		p("  fun %s(f: int): int {", name)
		tree("f", slices.Sorted(maps.Keys(to)), func(id int) string { return fmt.Sprintf("return %d; }", to[id]) })
		p("    return 0;\n  }")
	}
	only := -1
	if g.only != nil {
		if only = slices.Index(g.sites, *g.only); only < 0 {
			only = -2
		}
	}
	p("  fun lax(): int { return %d; }", g.n.dims[ends{}])
	p("  fun once(): bool { return %v; }", g.once)
	p("  fun works(): bool { return %v; } // asked is whether main leaves others at work outside, and not whether the process ends", g.work)
	p("  fun told1(pc: int): bool {")
	for _, n := range slices.Sorted(maps.Keys(g.back)) {
		if g.back[n] {
			p("    if (pc == %d) { return true; }", n)
		}
	}
	p("    return false;\n  }")
	byID("written", map[int]int{}, func(x *fn) int { // 1: in the program, and not in lib
		if isLib(x.f) {
			return 0
		}
		return 1
	})
	p("  fun only(): int { return %d; }", only) // the one site left out to follow; -1: any, -2: none
	p("  fun most(): int { return %d; }", g.n.most)
	p("  fun texts(): int { return %d; } // 1 to that are in order", g.texts)
	byID("entryOf", begins, func(x *fn) int { return x.heads[x.f.Blocks[0]] })
	byID("captured", map[int]int{}, func(x *fn) int { return len(x.f.FreeVars) })
	byID("recovers", map[int]int{}, func(x *fn) int {
		if x.f.Recover != nil {
			return at(x.heads[x.f.Recover])
		}
		return 0
	})
	byID("lead", map[int]int{}, func(x *fn) int { return x.lead })
	byID("skeleton", map[int]int{}, func(x *fn) int {
		if x.skel == 0 {
			return 0
		}
		return at(x.skel)
	})
	p("  fun atEnd(s: int, t: int, puts: bool): bool {")
	for n, s := range g.sites {
		if !g.isJoined(s) {
			for _, e := range g.ends(s) {
				p("    if (s == %d && (t == %d || %d * t == 0) && puts == %v) { return true; }", n, e.kind, e.kind, e.puts)
			}
		}
	}
	p("    return false;\n  }\n  fun atOnce(): int { return %d; }", g.most)
	p("  fun globals(s: int): seq[int] {\n    var ids: seq[int];")
	for n, s := range g.sites {
		if g.isJoined(s) {
			continue
		}
		if ids := g.globalsOf(s); len(ids) > 0 {
			p("    if (s == %d) { %s}", n, fill("ids", ids))
		}
	}
	p("    return ids;\n  }")
	sites := func(name string, is func(site) bool) {
		p("  fun %s(s: int): bool {", name)
		for n, s := range g.sites {
			if is(s) {
				p("    if (s == %d) { return true; }%s", n, g.line(s.i.Pos()))
			}
		}
		p("    return false;\n  }")
	}
	sites("apart", func(s site) bool { return !g.isJoined(s) })
	sites("repeats", func(s site) bool { return g.c.many(s.i) })
	sites("expected", func(s site) bool { return g.near[s] })
	sites("cuts", func(s site) bool { return g.work && !g.canLose(s) })
	g.methodTables(p)
	return w.String()
}

func (g *gen) said(pc int) string {
	if pos, ok := g.where[pc%waitStep]; ok && pos.IsValid() {
		return g.line(pos)
	}
	return ""
}

// quoted is said, with the function and what the program says there.
func (g *gen) quoted(pc int) string {
	s := g.said(pc)
	if f := g.in[pc%waitStep]; s != "" && f > 0 {
		if text := g.words(g.where[pc%waitStep]); text != "" {
			s += " " + g.shown(g.fns[f-1].f) + ": " + text
		}
	}
	return s
}

func (g *gen) line(pos token.Pos) string { return " // " + g.place(pos) }
