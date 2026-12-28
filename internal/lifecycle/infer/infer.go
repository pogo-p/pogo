// Package infer reads a Go program's lifecycle from its code: from func main (the process's startup and shutdown)
// or, in a library, from each type with a Run(ctx, ...) method, the calls that leave the process (effects and outside
// calls), the ctx that reaches each call, how each can fail, and what stops an effect repeating. Nothing is declared;
// a `//pogo:guard <guard>` comment above a call only overrides an inferred guard.
package infer

import (
	"cmp"
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"time"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"

	"github.com/pogo-p/pogo/internal/term"
)

// Component is where the walk starts: func main, or in a library a type whose Run method takes a context.Context
// first.
type Component struct {
	Name      string         // "main", "(*api)"
	Pkg       string         // its package's import path
	Pos       token.Position // func main or the Run method
	Sites     []Site
	Resources []string // what the code reachable from here shares and can wait on: the database's connections
}

// Site is one call that leaves the process.
type Site struct {
	Effect   bool           // the outside world sees it; else a call whose answer the code depends on
	Call     string         // "(*sql.Tx).Commit"
	Pos      token.Position //
	Reaches  []Reach        // each way from Run to the call
	Checks   []string       // ctx.Err() checks before the call in its function
	Guard    Guard
	Fails    []string // how the call can fail
	Handling []string // what the code does about it
}

// Reach is one path from Run to a site, and the ctx the call gets along it.
type Reach struct {
	Path    []string // functions from Run to the one making the call
	Ctx     []string // where the call's ctx comes from, root first; nil: the call takes none
	Repeats []string // loops on the path that repeat the call
	Holds   []string // what the path holds while the call runs: open transactions, locked mutexes
	Guard   Guard    // a //pogo:guard comment on this path, overriding the site's inferred guard; Kind "" if none
}

// Guard is what stops an effect repeating, and why pogo thinks so.
type Guard struct {
	Kind string // none | memory | durable | external
	Why  string
}

// sink is a call that leaves the process: how it fails, where its ctx comes from, and what the code around it shows.
type sink struct {
	effect  bool
	fails   []string
	ctx     func(a *analysis, args []ssa.Value, fn *ssa.Function, path []edge) []string // nil: the call takes none
	inspect func(a *analysis, s *Site, fn *ssa.Function, args []ssa.Value)              // the site's guard and handling
}

var sinks = map[string]sink{
	"(*database/sql.Tx).Commit": {true, []string{
		"tx ctx done first: rolled back, Commit returns sql.ErrTxDone",
		"database busy or locked", "connection lost during commit: outcome unknown"},
		func(a *analysis, args []ssa.Value, fn *ssa.Function, path []edge) []string {
			if begin := callOf(args[0], "(*database/sql.DB).BeginTx"); begin != nil {
				return append(a.ctx(begin.Call.Args[1], fn, path), "BeginTx: a done ctx rolls the tx back")
			}
			return nil
		},
		func(a *analysis, s *Site, fn *ssa.Function, args []ssa.Value) { a.txGuard(s, fn, args[0]) }},
	"(*database/sql.DB).ExecContext": {true, []string{"ctx done: not applied", "constraint violation", "database busy or locked"},
		argCtx(1),
		func(_ *analysis, s *Site, _ *ssa.Function, args []ssa.Value) {
			if q, ok := constString(args[2]); ok && idempotent(q) {
				s.Guard = Guard{"external", "every statement skips what is already there (if not exists, or ignore)"}
			}
		}},
	"(*net/http.Client).Do": {true, []string{
		"dial, DNS or connection reset", "ctx deadline or cancel mid-request: outcome unknown to the server",
		"any HTTP status: the caller must check it", "body may end early (io.ErrUnexpectedEOF) when read"},
		func(a *analysis, args []ssa.Value, fn *ssa.Function, path []edge) []string {
			if nr := callOf(args[1], "net/http.NewRequestWithContext"); nr != nil {
				return a.ctx(nr.Call.Args[0], fn, path)
			}
			return nil
		},
		func(a *analysis, s *Site, fn *ssa.Function, args []ssa.Value) {
			if nr := callOf(args[1], "net/http.NewRequestWithContext"); nr != nil {
				if method, ok := constString(nr.Call.Args[1]); ok {
					s.Effect = method != "GET" && method != "HEAD"
					s.Call += " " + method
				}
			}
			a.httpHandling(s, fn)
		}},
	"os.Rename":    {true, []string{"no ctx: once started it finishes", "permission or cross-device error"}, nil, nil},
	"os.WriteFile": {true, []string{"no ctx: once started it finishes", "partial write on a full disk"}, nil, nil},
}

// argCtx: the call's ctx is its i'th argument.
func argCtx(i int) func(*analysis, []ssa.Value, *ssa.Function, []edge) []string {
	return func(a *analysis, args []ssa.Value, fn *ssa.Function, path []edge) []string {
		return a.ctx(args[i], fn, path)
	}
}

func constString(v ssa.Value) (string, bool) {
	k, ok := v.(*ssa.Const)
	if !ok || k.Value == nil || k.Value.Kind() != constant.String {
		return "", false
	}
	return constant.StringVal(k.Value), true
}

// ConstInt is v's value when it is an integer constant.
func ConstInt(v ssa.Value) (int64, bool) {
	k, ok := v.(*ssa.Const)
	if !ok || k.Value == nil || k.Value.Kind() != constant.Int {
		return 0, false
	}
	return constant.Int64Val(k.Value)
}

// fullName is fn's types.Func full name, "(*net/http.Client).Do", or its SSA name when it has no object.
func fullName(fn *ssa.Function) string {
	if obj, ok := fn.Object().(*types.Func); ok {
		return obj.FullName()
	}
	return fn.String()
}

// Mode picks the roots, as .pogo.yml's lifecycle key spells it: Auto starts from func main where a package has one,
// else from Run methods; Process always from func main; Library always from Run methods.
type Mode string

const (
	Auto    Mode = "auto"
	Process Mode = "on"
	Library Mode = "off"
)

// Load loads the packages matching patterns and infers their components.
func Load(dir string, mode Mode, patterns ...string) ([]Component, error) {
	a, spkgs, err := load(dir, patterns...)
	if err != nil {
		return nil, err
	}
	var out []Component
	for _, sp := range spkgs {
		if sp == nil {
			continue
		}
		main := sp.Func("main")
		switch {
		case mode != Library && sp.Pkg.Name() == "main" && main != nil:
			out = append(out, a.component("main", main))
		case mode == Process:
			return nil, fmt.Errorf("%s: lifecycle on, but no func main", sp.Pkg.Path())
		default:
			out = append(out, a.components(sp)...)
		}
	}
	return out, nil
}

// LoadErrors is every error found while loading pkgs and what they import.
func LoadErrors(pkgs []*packages.Package) error {
	var errs []string
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		for _, e := range p.Errors {
			errs = append(errs, term.Printable(e.Error()))
		}
	})
	if errs != nil {
		return errors.New(strings.Join(errs, "\n"))
	}
	return nil
}

// load builds the SSA of the packages matching patterns, with their //pogo: comments.
func load(dir string, patterns ...string) (*analysis, []*ssa.Package, error) {
	cfg := &packages.Config{Dir: dir, Mode: packages.LoadSyntax}
	pkgs, err := packages.Load(cfg, patterns...)
	if err != nil {
		return nil, nil, err
	}
	if err := LoadErrors(pkgs); err != nil {
		return nil, nil, err
	}
	prog, spkgs := ssautil.Packages(pkgs, ssa.InstantiateGenerics)
	prog.Build()
	a := &analysis{prog: prog, own: map[*ssa.Package]bool{}, comments: map[string]map[int]string{},
		edgesOf: map[*ssa.Function][]edge{}, cycle: map[*ssa.BasicBlock]bool{}, base: map[*ssa.Function]*ssa.MakeClosure{},
		heldAt: map[ssa.Instruction][]*ssa.Call{}}
	for i, sp := range spkgs {
		if sp == nil {
			continue
		}
		a.own[sp] = true
		for _, f := range pkgs[i].Syntax {
			if err := a.indexComments(f); err != nil {
				return nil, nil, err
			}
		}
	}
	return a, spkgs, nil
}

type analysis struct {
	prog     *ssa.Program
	own      map[*ssa.Package]bool
	comments map[string]map[int]string // file -> line -> //pogo: comment text on that line
	edgesOf  map[*ssa.Function][]edge
	cycle    map[*ssa.BasicBlock]bool
	base     map[*ssa.Function]*ssa.MakeClosure // the closure a function sets an http.Server's BaseContext to
	dbs      *dbFacts                           // the program's databases, read once
	heldAt   map[ssa.Instruction][]*ssa.Call    // the acquiring calls still held at an instruction
}

var pogoComment = regexp.MustCompile(`^//\s*pogo:(\S+)\s*(.*)$`)

// indexComments fails on a guard comment that names no guard, which override relies on.
func (a *analysis) indexComments(f *ast.File) error {
	for _, g := range f.Comments {
		for _, c := range g.List {
			if !strings.Contains(c.Text, "pogo:") {
				continue
			}
			if m := pogoComment.FindStringSubmatch(c.Text); m != nil {
				pos := a.prog.Fset.Position(c.Pos())
				word, rest := m[1], strings.TrimSpace(m[2])
				if word == "guard" && rest == "" {
					return fmt.Errorf("%s: //pogo:guard names no guard: write //pogo:guard external <why>", At(pos))
				}
				if a.comments[pos.Filename] == nil {
					a.comments[pos.Filename] = map[int]string{}
				}
				a.comments[pos.Filename][pos.Line] = word + " " + rest
			}
		}
	}
	return nil
}

// components finds the package's types with a Run(ctx, ...) method and the sites reachable from each.
func (a *analysis) components(sp *ssa.Package) []Component {
	var out []Component
	names := make([]string, 0, len(sp.Members))
	for n := range sp.Members {
		names = append(names, n)
	}
	slices.Sort(names)
	for _, n := range names {
		t, ok := sp.Members[n].(*ssa.Type)
		if !ok || types.IsInterface(t.Type()) {
			continue
		}
		obj, index, _ := types.LookupFieldOrMethod(types.NewPointer(t.Type()), false, sp.Pkg, "Run")
		f, ok := obj.(*types.Func)
		if !ok || len(index) != 1 {
			continue
		}
		fn := a.prog.FuncValue(f)
		if fn == nil || len(fn.Blocks) == 0 || !ctxFirst(fn) {
			continue
		}
		name := "(" + n + ")"
		if _, ptr := f.Signature().Recv().Type().(*types.Pointer); ptr {
			name = "(*" + n + ")"
		}
		out = append(out, a.component(name, fn))
	}
	return out
}

// ctxFirst: fn's first parameter after the receiver is a context.Context.
func ctxFirst(fn *ssa.Function) bool {
	ps := fn.Signature.Params()
	return ps.Len() > 0 && isCtx(ps.At(0).Type())
}

func isCtx(t types.Type) bool {
	n, ok := t.(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "context" && n.Obj().Name() == "Context"
}

// ctxCall: c calls method on a context.Context (ctx.Err(), ctx.Done()).
func ctxCall(c *ssa.Call, method string) bool {
	return c.Call.IsInvoke() && c.Call.Method.Name() == method && isCtx(c.Call.Value.Type())
}

// At is p as "file.go:line".
func At(p token.Position) string {
	return fmt.Sprintf("%s:%d", term.Line(filepath.Base(p.Filename)), p.Line)
}

func (a *analysis) at(pos token.Pos) string { return At(a.prog.Fset.Position(pos)) }

// edge is how one function reaches another: a call, or a function value it creates (a closure, a handler, a
// goroutine body), which runs later.
type edge struct {
	from, to *ssa.Function
	ins      ssa.Instruction
	call     *ssa.CallCommon  // nil for a function value
	closure  *ssa.MakeClosure // the closure, for its free variables
	how      string
	pos      token.Pos
}

// component walks from fn and adds what its code shares.
func (a *analysis) component(name string, fn *ssa.Function) Component {
	live, seen := a.live(fn)
	takers := a.connTakers(seen)
	return Component{Name: name, Pkg: fn.Pkg.Pkg.Path(), Pos: a.prog.Fset.Position(fn.Pos()),
		Sites: a.walk(fn, live, takers), Resources: a.resources(takers)}
}

// maxVisits bounds a paths walk: paths multiply where calls fork and rejoin.
const maxVisits = 2000

// paths calls visit on each function reached from root along edges follow accepts, once per path (a function at
// most once on it, at most 16 deep, maxVisits in all), with the edges leading there.
func (a *analysis) paths(root *ssa.Function, follow func(edge) bool, visit func(fn *ssa.Function, path []edge)) {
	onPath := map[*ssa.Function]bool{root: true}
	visits := 0
	var rec func(fn *ssa.Function, path []edge)
	rec = func(fn *ssa.Function, path []edge) {
		if len(path) > 16 || visits >= maxVisits {
			return
		}
		visits++
		visit(fn, path)
		for _, e := range a.fnEdges(fn) {
			if follow(e) && !onPath[e.to] {
				onPath[e.to] = true
				rec(e.to, append(path[:len(path):len(path)], e))
				delete(onPath, e.to)
			}
		}
	}
	rec(root, nil)
}

// walk follows every call path from root through live functions and returns the sites found, one per call, with
// every path reaching it.
func (a *analysis) walk(root *ssa.Function, live map[*ssa.Function]bool, takers []string) []Site {
	var sites []Site
	at := map[token.Pos]int{}
	a.paths(root, func(e edge) bool { return live[e.to] }, func(fn *ssa.Function, path []edge) {
		for _, e := range a.fnEdges(fn) {
			k, ok := a.sink(e)
			if !ok {
				continue
			}
			r := a.reach(k, e, path, takers)
			if i, ok := at[e.pos]; ok {
				if !slices.ContainsFunc(sites[i].Reaches, func(x Reach) bool { return sameReach(x, r) }) {
					sites[i].Reaches = append(sites[i].Reaches, r)
				}
			} else {
				at[e.pos] = len(sites)
				s := a.site(k, e)
				s.Reaches = []Reach{r}
				sites = append(sites, s)
			}
		}
	})
	slices.SortFunc(sites, func(x, y Site) int {
		if c := strings.Compare(x.Pos.Filename, y.Pos.Filename); c != 0 {
			return c
		}
		return x.Pos.Line - y.Pos.Line
	})
	return sites
}

// live are the functions reachable from root through the program's own code that reach a sink: the walk enters
// no other, so paths through code that leaves nothing aren't enumerated.
func (a *analysis) live(root *ssa.Function) (live, seen map[*ssa.Function]bool) {
	return a.reaching(root, a.ownCode, func(fn *ssa.Function) bool {
		return slices.ContainsFunc(a.fnEdges(fn), func(e edge) bool { _, ok := a.sink(e); return ok })
	})
}

// ownCode: e leads into the program's own code (a function with a body).
func (a *analysis) ownCode(e edge) bool { return a.own[e.to.Pkg] && len(e.to.Blocks) > 0 }

// reaching are the functions reached from root along edges follow accepts (seen) where hit holds or that lead to
// one (live).
func (a *analysis) reaching(root *ssa.Function, follow func(edge) bool, hit func(*ssa.Function) bool) (live, seen map[*ssa.Function]bool) {
	callers := map[*ssa.Function][]*ssa.Function{}
	live = map[*ssa.Function]bool{}
	seen = map[*ssa.Function]bool{root: true}
	var work []*ssa.Function
	for stack := []*ssa.Function{root}; len(stack) > 0; {
		fn := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if hit(fn) {
			live[fn] = true
			work = append(work, fn)
		}
		for _, e := range a.fnEdges(fn) {
			if !follow(e) {
				continue
			}
			callers[e.to] = append(callers[e.to], fn)
			if !seen[e.to] {
				seen[e.to] = true
				stack = append(stack, e.to)
			}
		}
	}
	for len(work) > 0 {
		fn := work[len(work)-1]
		work = work[:len(work)-1]
		for _, c := range callers[fn] {
			if !live[c] {
				live[c] = true
				work = append(work, c)
			}
		}
	}
	return live, seen
}

// fnEdges are fn's edges to functions, built once.
func (a *analysis) fnEdges(fn *ssa.Function) []edge {
	if es, ok := a.edgesOf[fn]; ok {
		return es
	}
	es := []edge{}
	for _, b := range fn.Blocks {
		for _, ins := range b.Instrs {
			for _, e := range a.edges(fn, ins) {
				if e.to != nil {
					es = append(es, e)
				}
			}
		}
	}
	a.edgesOf[fn] = es
	return es
}

// sameReach: two paths read the same (the same functions, ctx, loops and guard), as when one function calls the
// next from two branches.
func sameReach(a, b Reach) bool {
	return slices.Equal(a.Path, b.Path) && slices.Equal(a.Ctx, b.Ctx) && slices.Equal(a.Repeats, b.Repeats) &&
		slices.Equal(a.Holds, b.Holds) && a.Guard == b.Guard
}

// edges are the functions ins calls or creates.
func (a *analysis) edges(fn *ssa.Function, ins ssa.Instruction) []edge {
	var out []edge
	if c, ok := ins.(ssa.CallInstruction); ok {
		cc := c.Common()
		how := "calls"
		switch ins.(type) {
		case *ssa.Go:
			how = "go"
		case *ssa.Defer:
			how = "defer"
		}
		if callee := cc.StaticCallee(); callee != nil {
			e := edge{from: fn, to: a.unbound(callee), ins: ins, call: cc, how: how, pos: cc.Pos()}
			e.closure, _ = cc.Value.(*ssa.MakeClosure) // go func() { ... }(): the call binds the closure's free variables
			out = append(out, e)
		}
	}
	if mc, ok := ins.(*ssa.MakeClosure); ok && !calledOnly(mc) {
		if f, ok := mc.Fn.(*ssa.Function); ok {
			how := "closure"
			if f.Synthetic != "" {
				how = "method value"
			}
			out = append(out, edge{from: fn, to: a.unbound(f), ins: ins, closure: mc, how: how, pos: mc.Pos()})
		}
	}
	return out
}

// calledOnly: every use of mc calls it on the spot (func() { ... }(), go or defer), so the call edge stands for it.
func calledOnly(mc *ssa.MakeClosure) bool {
	for _, r := range *mc.Referrers() {
		if c, ok := r.(ssa.CallInstruction); !ok || c.Common().Value != mc {
			return false
		}
	}
	return true
}

// unbound maps a bound-method wrapper (a.transfer as a value) to the method itself.
func (a *analysis) unbound(f *ssa.Function) *ssa.Function {
	if f.Synthetic == "" {
		return f
	}
	if obj, ok := f.Object().(*types.Func); ok {
		if m := a.prog.FuncValue(obj); m != nil {
			return m
		}
	}
	return f
}

// sink is the sink e calls, if any.
func (a *analysis) sink(e edge) (sink, bool) {
	if e.call == nil {
		return sink{}, false
	}
	k, ok := sinks[fullName(e.to)]
	return k, ok
}

// site describes a sink call, apart from the paths reaching it.
func (a *analysis) site(k sink, e edge) Site {
	s := Site{Effect: k.effect, Call: Short(fullName(e.to)), Pos: a.prog.Fset.Position(e.pos), Fails: k.fails,
		Guard: Guard{"none", "nothing found that stops a repeat"}}
	if k.inspect != nil {
		k.inspect(a, &s, e.from, e.call.Args)
	}
	s.Checks = a.ctxChecks(e)
	return s
}

// reach describes one path to a sink call: the functions on it, the ctx the call gets, the loops, a guard comment.
func (a *analysis) reach(k sink, e edge, path []edge, takers []string) Reach {
	var r Reach
	r.Path = []string{name(rootOf(e.from, path))}
	for _, p := range path {
		step := name(p.to)
		if p.how != "calls" {
			step += " (" + p.how + ")"
		}
		r.Path = append(r.Path, step)
	}
	if k.ctx != nil {
		r.Ctx = k.ctx(a, e.call.Args, e.from, path)
	}
	full := slices.Concat(path, []edge{e})
	r.Repeats = a.loops(full)
	r.Holds = a.holds(full, takers)
	r.Guard = a.override(full)
	return r
}

func rootOf(fn *ssa.Function, path []edge) *ssa.Function {
	if len(path) > 0 {
		return path[0].from
	}
	return fn
}

// resolve sees through a local variable that a closure captured: loads of it give the value stored, when one is.
func resolve(v ssa.Value) ssa.Value {
	ld, ok := v.(*ssa.UnOp)
	if !ok || ld.Op != token.MUL {
		return v
	}
	al, ok := ld.X.(*ssa.Alloc)
	if !ok {
		return v
	}
	var val ssa.Value
	for _, r := range *al.Referrers() {
		if st, ok := r.(*ssa.Store); ok && st.Addr == al {
			if val != nil {
				return v // stored twice: no single value
			}
			val = st.Val
		}
	}
	if val == nil {
		return v
	}
	return val
}

// callOf is the call v comes from (directly or as one result of it) when that call is to the named function.
func callOf(v ssa.Value, name string) *ssa.Call {
	v = resolve(v)
	if ex, ok := v.(*ssa.Extract); ok {
		v = ex.Tuple
	}
	c, ok := v.(*ssa.Call)
	if !ok {
		return nil
	}
	if f := c.Call.StaticCallee(); f != nil && fullName(f) == name {
		return c
	}
	return nil
}

// ctx describes where v, a context.Context in fn, comes from: root first.
func (a *analysis) ctx(v ssa.Value, fn *ssa.Function, path []edge) []string {
	for range 32 {
		switch x := v.(type) {
		case *ssa.Extract:
			v = x.Tuple
			continue
		case *ssa.Call:
			callee := x.Call.StaticCallee()
			if callee == nil {
				return []string{"ctx from a dynamic call"}
			}
			full := fullName(callee)
			switch {
			case full == "context.Background" || full == "context.TODO":
				return []string{full + " (never cancelled)"}
			case full == "(*net/http.Request).Context":
				if base := a.baseContext(path); base != nil {
					return append(base, "request ctx (http.Server BaseContext; also cancelled when the client goes)")
				}
				return []string{"request ctx (cancelled when the client goes or the server closes)"}
			case full == "os/signal.NotifyContext":
				return append(a.ctx(x.Call.Args[0], fn, path), notifyStep+signalText(x.Call.Args))
			case full == "context.WithoutCancel":
				return append(a.ctx(x.Call.Args[0], fn, path), "WithoutCancel: detached, a stop no longer reaches it")
			case full == "context.WithValue":
				v = x.Call.Args[0]
				continue
			case strings.HasPrefix(full, "context.With"):
				step := strings.TrimPrefix(full, "context.")
				if len(x.Call.Args) > 1 {
					step += " " + hint(x.Call.Args[1])
				}
				return append(a.ctx(x.Call.Args[0], fn, path), step)
			}
			return []string{"ctx returned by " + Short(full)}
		case *ssa.Parameter:
			idx := slices.Index(fn.Params, x)
			if len(path) == 0 {
				return []string{"Run ctx (cancelled at stop)"}
			}
			last := path[len(path)-1]
			if last.call == nil || idx < 0 || idx >= len(last.call.Args) {
				return []string{"ctx passed to " + name(fn) + " by its caller"}
			}
			v, fn, path = last.call.Args[idx], last.from, path[:len(path)-1]
			continue
		case *ssa.FreeVar:
			var ok bool
			if v, fn, path, ok = binding(x, fn, path); !ok {
				return []string{"ctx captured by a closure"}
			}
			continue
		case *ssa.Phi:
			return append(a.ctx(x.Edges[0], fn, path), "(one of several ctxs)")
		case *ssa.UnOp: // a variable a closure captured
			if x.Op != token.MUL {
				break
			}
			if fv, ok := x.X.(*ssa.FreeVar); ok {
				var b ssa.Value
				if b, fn, path, ok = binding(fv, fn, path); !ok {
					return []string{"ctx captured by a closure"}
				}
				v = &ssa.UnOp{Op: token.MUL, X: b}
			}
			if r := resolve(v); r != v {
				v = r
				continue
			}
		}
		return []string{"ctx from " + v.String()}
	}
	return []string{"ctx: too deep"}
}

// binding is the value the closure creating fn bound fv to, in the creator, one step back along path.
func binding(fv *ssa.FreeVar, fn *ssa.Function, path []edge) (ssa.Value, *ssa.Function, []edge, bool) {
	idx := slices.Index(fn.FreeVars, fv)
	if len(path) == 0 || path[len(path)-1].closure == nil || idx < 0 {
		return nil, fn, path, false
	}
	last := path[len(path)-1]
	return last.closure.Bindings[idx], last.from, path[:len(path)-1], true
}

// baseContext describes the ctx an http.Server's BaseContext returns, when a function on path sets it to a closure.
func (a *analysis) baseContext(path []edge) []string {
	for i := len(path) - 1; i >= 0; i-- {
		fn := path[i].from
		mc := a.baseClosure(fn)
		if mc == nil {
			continue
		}
		body := mc.Fn.(*ssa.Function)
		for _, bb := range body.Blocks {
			if ret, ok := bb.Instrs[len(bb.Instrs)-1].(*ssa.Return); ok && len(ret.Results) == 1 {
				e := edge{from: fn, to: body, closure: mc, how: "closure"}
				return a.ctx(ret.Results[0], body, append(path[:i:i], e))
			}
		}
	}
	return nil
}

// baseClosure is the closure fn stores in a BaseContext field, found once per function.
func (a *analysis) baseClosure(fn *ssa.Function) *ssa.MakeClosure {
	if mc, ok := a.base[fn]; ok {
		return mc
	}
	var found *ssa.MakeClosure
	for _, b := range fn.Blocks {
		for _, ins := range b.Instrs {
			if st, ok := ins.(*ssa.Store); ok {
				if fa, ok := st.Addr.(*ssa.FieldAddr); ok && FieldName(fa) == "BaseContext" {
					if mc, ok := st.Val.(*ssa.MakeClosure); ok {
						found = mc
					}
				}
			}
		}
	}
	a.base[fn] = found
	return found
}

func joinInts(ns []int) string {
	parts := make([]string, len(ns))
	for i, n := range ns {
		parts[i] = fmt.Sprint(n)
	}
	return strings.Join(parts, ", ")
}

// notifyStep starts the ctx step signal.NotifyContext adds.
const notifyStep = "signal.NotifyContext: cancelled on "

var sigNames = map[int64]string{1: "SIGHUP", 2: "SIGINT", 3: "SIGQUIT", 9: "SIGKILL", 10: "SIGUSR1", 12: "SIGUSR2", 15: "SIGTERM"}

// signalText reads the signals a NotifyContext call lists.
func signalText(args []ssa.Value) string {
	switch sigs := Signals(args); {
	case len(args) < 2:
		return "any signal"
	case sigs == nil:
		return "its signals"
	default:
		return strings.Join(sigs, ", ")
	}
}

// Signals names the signals a Notify or NotifyContext call lists (its variadic slice); nil when it lists none, which
// catches every one, or passes a slice made elsewhere.
func Signals(args []ssa.Value) []string {
	var out []string
	if len(args) < 2 {
		return nil
	}
	sl, ok := args[1].(*ssa.Slice)
	if !ok {
		return nil
	}
	for _, r := range *sl.X.Referrers() {
		ia, ok := r.(*ssa.IndexAddr)
		if !ok {
			continue
		}
		for _, rr := range *ia.Referrers() {
			st, ok := rr.(*ssa.Store)
			if !ok {
				continue
			}
			if n, ok := Signal(st.Val); ok {
				out = append(out, cmp.Or(sigNames[n], fmt.Sprintf("signal %d", n)))
			}
		}
	}
	return out
}

// Signal is the number of the signal v is, a constant or one of package os's.
func Signal(v ssa.Value) (int64, bool) {
	if mi, ok := v.(*ssa.MakeInterface); ok {
		v = mi.X
	}
	switch x := v.(type) {
	case *ssa.Const:
		return ConstInt(x)
	case *ssa.UnOp:
		if g, ok := x.X.(*ssa.Global); ok && g.Pkg.Pkg.Path() == "os" {
			switch g.Name() {
			case "Interrupt":
				return 2, true
			case "Kill":
				return 9, true
			}
		}
	}
	return 0, false
}

// hint is a short reading of a timeout or deadline argument.
func hint(v ssa.Value) string {
	switch x := v.(type) {
	case *ssa.Const:
		if d, ok := ConstInt(x); ok {
			return time.Duration(d).String()
		}
	case *ssa.UnOp:
		if fa, ok := x.X.(*ssa.FieldAddr); ok {
			return "from field " + FieldName(fa)
		}
	case *ssa.Call:
		var parts []string
		for _, arg := range x.Call.Args {
			if h := hint(arg); h != "" {
				parts = append(parts, h)
			}
		}
		if f := x.Call.StaticCallee(); f != nil {
			return f.Name() + "(" + strings.Join(parts, ", ") + ")"
		}
	case *ssa.Field:
		st := x.X.Type().Underlying().(*types.Struct)
		return "field " + st.Field(x.Field).Name()
	}
	return ""
}

// FieldName is the name of the field fa is on.
func FieldName(fa *ssa.FieldAddr) string {
	st := fa.X.Type().Underlying().(*types.Pointer).Elem().Underlying().(*types.Struct)
	return st.Field(fa.Field).Name()
}

// skipInsert: an insert that skips a row whose key is already there.
const skipInsert = `on\s+conflict\s*(\([^)]*\))?\s*do\s+nothing|insert\s+or\s+ignore`

var (
	stmtSkips = regexp.MustCompile(`(?is)^\s*(create\s+\w+\s+if\s+not\s+exists|insert\b.*(` + skipInsert + `)|insert\s+or\s+ignore)`)
	conflict  = regexp.MustCompile(`(?is)` + skipInsert)
)

// idempotent: each statement in q leaves the database as it is when run again.
func idempotent(q string) bool {
	n := 0
	for st := range strings.SplitSeq(q, ";") {
		if strings.TrimSpace(st) == "" {
			continue
		}
		if !stmtSkips.MatchString(st) {
			return false
		}
		n++
	}
	return n > 0
}

// txGuard: an insert that skips an existing key, in the same transaction as the commit, makes the commit happen once
// per key.
func (a *analysis) txGuard(s *Site, fn *ssa.Function, tx ssa.Value) {
	tx = resolve(tx)
	for _, b := range fn.Blocks {
		for _, ins := range b.Instrs {
			c, ok := ins.(*ssa.Call)
			if !ok || len(c.Call.Args) == 0 || resolve(c.Call.Args[0]) != tx {
				continue
			}
			f := c.Call.StaticCallee()
			if f == nil {
				continue
			}
			qi, ok := txExec[fullName(f)]
			if !ok {
				continue
			}
			q, ok := constString(c.Call.Args[qi])
			if !ok {
				continue
			}
			m := conflict.FindString(q)
			if m == "" {
				continue
			}
			why := fmt.Sprintf("insert %s skips a key already there, in the same transaction (line %d)",
				strings.Join(strings.Fields(m), " "), a.prog.Fset.Position(c.Pos()).Line)
			if usesRowsAffected(c) {
				why += ", and the code stops when it does"
			}
			s.Guard = Guard{"external", why}
			return
		}
	}
}

// txExec: a transaction's statement calls and the argument holding the query.
var txExec = map[string]int{"(*database/sql.Tx).ExecContext": 2, "(*database/sql.Tx).Exec": 1}

// usesRowsAffected: the Exec's result reaches a RowsAffected call.
func usesRowsAffected(exec *ssa.Call) bool {
	for _, r := range *exec.Referrers() {
		ex, ok := r.(*ssa.Extract)
		if !ok || ex.Index != 0 {
			continue
		}
		for _, rr := range *ex.Referrers() {
			if c, ok := rr.(*ssa.Call); ok && c.Call.IsInvoke() && c.Call.Method.Name() == "RowsAffected" {
				return true
			}
		}
	}
	return false
}

// httpHandling lists what the code does with the response: status checks, Idempotency-Key.
func (a *analysis) httpHandling(s *Site, fn *ssa.Function) {
	var lines []int
	idemKey := false
	for _, b := range fn.Blocks {
		for _, ins := range b.Instrs {
			switch x := ins.(type) {
			case *ssa.FieldAddr:
				if FieldName(x) == "StatusCode" && strings.Contains(x.X.Type().String(), "net/http.Response") &&
					x.Pos() != token.NoPos {
					lines = append(lines, a.prog.Fset.Position(x.Pos()).Line)
				}
			case *ssa.Call:
				f := x.Call.StaticCallee()
				if f == nil || f.Name() != "Set" || len(x.Call.Args) < 2 {
					continue
				}
				if k, ok := constString(x.Call.Args[1]); ok && strings.EqualFold(k, "Idempotency-Key") {
					idemKey = true
				}
			}
		}
	}
	if len(lines) > 0 {
		slices.Sort(lines)
		s.Handling = append(s.Handling, "checks the status at line "+joinInts(slices.Compact(lines)))
	}
	switch {
	case idemKey:
		s.Guard.Why = "sends an Idempotency-Key; pogo can't see the server honour it: add //pogo:guard external if it does"
	case s.Effect && s.Guard.Kind == "none":
		s.Guard.Why = "whether the server drops a repeat is on its side: add //pogo:guard external if it does"
	}
}

// ctxChecks are the ctx.Err() calls in the site's function that run before it on every path.
func (a *analysis) ctxChecks(e edge) []string {
	var out []string
	for _, b := range e.from.Blocks {
		for _, ins := range b.Instrs {
			if c, ok := ins.(*ssa.Call); ok && ctxCall(c, "Err") && Before(c, e.ins) {
				out = append(out, fmt.Sprintf("ctx.Err() at line %d", a.prog.Fset.Position(c.Pos()).Line))
			}
		}
	}
	return out
}

// Before: a runs before b on every way to b.
func Before(a, b ssa.Instruction) bool {
	if a.Block() != b.Block() {
		return a.Parent() == b.Parent() && a.Block().Dominates(b.Block())
	}
	return slices.Index(a.Block().Instrs, a) < slices.Index(b.Block().Instrs, b)
}

// loops: calls on the path made from inside a loop, which retry or repeat what follows.
func (a *analysis) loops(path []edge) []string {
	var out []string
	for _, e := range path {
		if e.call != nil && a.inCycle(e.ins.Block()) {
			out = append(out, fmt.Sprintf("%s, line %d", name(e.from), a.prog.Fset.Position(e.pos).Line))
		}
	}
	return out
}

// inCycle: start lies on a loop of its function's blocks.
func (a *analysis) inCycle(start *ssa.BasicBlock) bool {
	if c, ok := a.cycle[start]; ok {
		return c
	}
	seen := map[*ssa.BasicBlock]bool{}
	stack := slices.Clone(start.Succs)
	found := false
	for len(stack) > 0 && !found {
		b := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		found = b == start
		if !seen[b] {
			seen[b] = true
			stack = append(stack, b.Succs...)
		}
	}
	a.cycle[start] = found
	return found
}

// override is the //pogo:guard comment on the line above the site or above a call on its path, the nearest first.
func (a *analysis) override(path []edge) Guard {
	for i := len(path) - 1; i >= 0; i-- {
		p := a.prog.Fset.Position(path[i].pos)
		c := a.comments[p.Filename][p.Line-1]
		if g, ok := strings.CutPrefix(c, "guard "); ok {
			p.Line--
			return Guard{strings.Fields(g)[0], "//pogo:guard at " + At(p)}
		}
	}
	return Guard{}
}

var pkgPath = regexp.MustCompile(`[\w.-]+/`)

// Short drops import paths: (*net/http.Client).Do -> (*http.Client).Do.
func Short(full string) string { return pkgPath.ReplaceAllString(full, "") }

func name(fn *ssa.Function) string {
	if fn.Parent() != nil {
		return name(fn.Parent()) + " closure"
	}
	if r := fn.Signature.Recv(); r != nil {
		t, star := r.Type(), ""
		if p, ok := t.(*types.Pointer); ok {
			t, star = p.Elem(), "*"
		}
		if n, ok := t.(*types.Named); ok {
			return "(" + star + n.Obj().Name() + ")." + fn.Name()
		}
	}
	return fn.Name()
}
