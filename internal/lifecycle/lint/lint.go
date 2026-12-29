// Package lint holds the analyzers `pogo lint` runs: contexts flow from main, goroutines can be stopped, and only
// func main owns signals and exit.
package lint

import (
	"go/ast"
	"go/token"
	"go/types"
	"iter"
	"regexp"
	"strings"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
	"golang.org/x/tools/go/types/typeutil"
)

// Analyzers is every rule, in the order they report.
var Analyzers = []*analysis.Analyzer{CtxRoot, GoCtx, Sleep, Shutdown, CtxFirst, CtxField, ReplyErr}

var CtxRoot = &analysis.Analyzer{
	Name:     "ctxroot",
	Doc:      "context.Background and context.TODO only in main or tests: every other ctx comes from main's",
	Requires: []*analysis.Analyzer{inspect.Analyzer},
	Run: calls(func(p *analysis.Pass, c inspector.Cursor, fn string, in place) {
		if (fn == "context.Background" || fn == "context.TODO") && in < firstCtx && !cleansUp(p, c) && !argumentOf(p, c, measure) {
			report(p, c.Node().Pos(), hasCtx(p, c) && !argumentOf(p, c, ownEnd), fn+" outside func main: a shutdown can't reach what uses it; take the ctx from the caller")
		}
	}),
}

var Sleep = &analysis.Analyzer{
	Name:     "sleep",
	Doc:      "no time.Sleep outside tests: it ignores cancellation, so a stop waits it out",
	Requires: []*analysis.Analyzer{inspect.Analyzer},
	Run: calls(func(p *analysis.Pass, c inspector.Cursor, fn string, _ place) {
		if fn == "time.Sleep" {
			report(p, c.Node().Pos(), hasCtx(p, c), "time.Sleep ignores ctx: a shutdown waits until it is over; wait for ctx.Done() or a time.Timer in a select")
		}
	}),
}

var Shutdown = &analysis.Analyzer{
	Name:     "shutdown",
	Doc:      "signal handling only in main; os.Exit and log.Fatal only in func main itself",
	Requires: []*analysis.Analyzer{inspect.Analyzer},
	Run: calls(func(p *analysis.Pass, c inspector.Cursor, fn string, in place) {
		if o, ok := mainOnly[fn]; ok && in < o.in {
			p.Reportf(c.Node().Pos(), "%s", o.why)
		}
	}),
}

// mainOnly are the calls Shutdown allows only in a place this near to func main, and why.
var mainOnly = map[string]struct {
	in  place
	why string
}{
	"os/signal.Notify":        {mainPart, signaled},
	"os/signal.NotifyContext": {mainPart, signaled},
	"os.Exit":                 {inMain, "os.Exit" + exits},
	"log.Fatal":               {inMain, "log.Fatal" + exits},
	"log.Fatalf":              {inMain, "log.Fatalf" + exits},
	"log.Fatalln":             {inMain, "log.Fatalln" + exits},
}

const (
	signaled = "signal handling outside func main: the rest of the program doesn't hear of the signal; let main turn it into a cancelled ctx"
	exits    = " outside func main: the program ends without its defers and clean-up; return an error, and let main exit"
)

var GoCtx = &analysis.Analyzer{
	Name:     "goctx",
	Doc:      "every go statement passes or captures a context.Context, so the goroutine can be stopped",
	Requires: []*analysis.Analyzer{inspect.Analyzer},
	Run: nodes(false, func(p *analysis.Pass, c inspector.Cursor, g *ast.GoStmt) {
		if !mentionsCtx(p, g.Call) && !shutDown(p, g.Call) && !waitedFor(p, c) {
			report(p, g.Pos(), endless(p, g.Call), "goroutine without a context.Context: a shutdown can't tell it to end; pass it a ctx, and return when that is done")
		}
	}),
}

var (
	serves    = regexp.MustCompile(`^\(\*net/http\.Server\)\.(ListenAnd)?Serve(TLS)?$`)
	shutsDown = regexp.MustCompile(`^\(\*net/http\.Server\)\.(Shutdown|Close)$`)
)

// shutDown: the goroutine runs an http.Server, and the package has a Shutdown or Close for one, not only in tests.
func shutDown(p *analysis.Pass, goes *ast.CallExpr) bool {
	if !callsTo(p, goes, serves) {
		return false
	}
	for f := range files(p, false) {
		if callsTo(p, f.Node(), shutsDown) {
			return true
		}
	}
	return false
}

// endless: the goroutine certainly comes to a loop that it can't leave; any other may end by what another one does, such as
// closing its connection.
func endless(p *analysis.Pass, goes *ast.CallExpr) bool {
	return contains(bodyOf(p, goes), func(n ast.Node) bool {
		loop, ok := n.(*ast.ForStmt)
		return ok && loop.Cond == nil && !contains(loop.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.ReturnStmt:
				return true
			case *ast.BranchStmt: // `continue outer` leaves too
				return n.Tok != token.CONTINUE || n.Label != nil
			}
			return false
		})
	})
}

// bodyOf is the code that call runs, when it is a literal or a function of the package; else the call itself.
func bodyOf(p *analysis.Pass, call *ast.CallExpr) ast.Node {
	fn := typeutil.StaticCallee(p.TypesInfo, call)
	if fn == nil {
		return call
	}
	for f := range files(p, false) {
		for _, d := range f.Node().(*ast.File).Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Body != nil && p.TypesInfo.Defs[fd.Name] == fn.Origin() {
				return fd.Body
			}
		}
	}
	return call
}

// waitedFor: the function that starts goroutine c waits for its sync.WaitGroup, as if it called the work itself.
func waitedFor(p *analysis.Pass, c inspector.Cursor) bool {
	starter := innermost(c)
	for call := range starter.Preorder((*ast.CallExpr)(nil)) {
		wg := groupOf(p, call.Node(), "Wait")
		if wg != nil && innermost(call) == starter && contains(c.Node(), func(n ast.Node) bool { return groupOf(p, n, "Done") == wg }) {
			return true
		}
	}
	return false
}

// innermost is the function declaration or literal around c.
func innermost(c inspector.Cursor) inspector.Cursor {
	for f := range c.Enclosing((*ast.FuncDecl)(nil), (*ast.FuncLit)(nil)) {
		return f
	}
	return c
}

// groupOf is the sync.WaitGroup variable whose method n calls, nil when n is no such call.
func groupOf(p *analysis.Pass, n ast.Node, method string) types.Object {
	call, ok := n.(*ast.CallExpr)
	if !ok || fullName(p, call) != "(*sync.WaitGroup)."+method {
		return nil
	}
	if sel, ok := call.Fun.(*ast.SelectorExpr); ok {
		if wg, ok := sel.X.(*ast.Ident); ok {
			return p.TypesInfo.Uses[wg]
		}
	}
	return nil
}

var CtxFirst = &analysis.Analyzer{
	Name:     "ctxfirst",
	Doc:      "a context.Context parameter comes first",
	Requires: []*analysis.Analyzer{inspect.Analyzer},
	Run: nodes(true, func(p *analysis.Pass, c inspector.Cursor, ft *ast.FuncType) {
		for i, fld := range ft.Params.List {
			if i > 0 && isCtx(p.TypesInfo.TypeOf(fld.Type)) && (i > 1 || !ofMethod(p, c, ft)) {
				p.Reportf(fld.Pos(), "context.Context must be the first parameter: that is where Go code expects it; move it to the front")
			}
		}
	}),
}

// ofMethod: ft may be the type of a method expression, such as (*Client).Get, whose receiver comes before its ctx.
func ofMethod(p *analysis.Pass, c inspector.Cursor, ft *ast.FuncType) bool {
	switch c.Parent().Node().(type) {
	case *ast.FuncDecl, *ast.FuncLit:
		return false
	}
	for m := range types.NewMethodSet(p.TypesInfo.TypeOf(ft.Params.List[0].Type)).Methods() {
		if params := m.Obj().(*types.Func).Signature().Params(); params.Len() > 0 && isCtx(params.At(0).Type()) {
			return true
		}
	}
	return false
}

var CtxField = &analysis.Analyzer{
	Name:     "ctxfield",
	Doc:      "no context.Context in struct fields: pass it to each call, so a stop reaches the work in flight",
	Requires: []*analysis.Analyzer{inspect.Analyzer},
	Run: nodes(true, func(p *analysis.Pass, _ inspector.Cursor, st *ast.StructType) {
		for _, fld := range st.Fields.List {
			if isCtx(p.TypesInfo.TypeOf(fld.Type)) {
				report(p, fld.Pos(), false, "context.Context stored in a struct: calls that use it don't end with their own caller's ctx; pass it to each as the first argument")
			}
		}
	}),
}

// Unsure is the category of a diagnostic about code that may be right for a reason the rule can't see.
const Unsure = "unsure"

func report(p *analysis.Pass, at token.Pos, sure bool, msg string) {
	d := analysis.Diagnostic{Pos: at, Message: msg}
	if !sure {
		d.Category = Unsure
	}
	p.Report(d)
}

// nodes visits every T in the package's hand-written files, those of tests too if tests is set.
func nodes[T ast.Node](tests bool, visit func(p *analysis.Pass, c inspector.Cursor, n T)) func(*analysis.Pass) (any, error) {
	return func(p *analysis.Pass) (any, error) {
		var zero T
		for f := range files(p, tests) {
			for c := range f.Preorder(zero) {
				visit(p, c, c.Node().(T))
			}
		}
		return nil, nil
	}
}

// calls visits every static call in hand-written non-test files, with the function as "importpath.Name" and the call's place.
func calls(visit func(p *analysis.Pass, c inspector.Cursor, fn string, in place)) func(*analysis.Pass) (any, error) {
	return func(p *analysis.Pass) (any, error) {
		in := places(p)
		for f := range files(p, false) {
			for c := range f.Preorder((*ast.CallExpr)(nil)) {
				fn := typeutil.StaticCallee(p.TypesInfo, c.Node().(*ast.CallExpr))
				if fn == nil || fn.Pkg() == nil { // methods count too: (*log.Logger).Fatal exits like log.Fatal
					continue
				}
				visit(p, c, fn.Pkg().Path()+"."+fn.Name(), in[enclosing(p, c)])
			}
		}
		return nil, nil
	}
}

var (
	measure = regexp.MustCompile(`^\(go\.opentelemetry\.io/otel/metric\.\w+\)\.(Add|Record)$`) // has nothing to stop
	ownEnd  = regexp.MustCompile(`^context\.With(Cancel|Timeout|Deadline)(Cause)?$`)           // gives a ctx that ends without the caller's
)

// hasCtx: the code at c could use a ctx in scope, or that of an *http.Request.
func hasCtx(p *analysis.Pass, c inspector.Cursor) bool {
	at := c.Node().Pos()
	for s := p.Pkg.Scope().Innermost(at); s != nil && s != p.Pkg.Scope(); s = s.Parent() {
		for _, name := range s.Names() {
			_, o := s.LookupParent(name, at) // nil when it is declared after at
			if v, ok := o.(*types.Var); ok && (isCtx(v.Type()) || v.Type().String() == "*net/http.Request") {
				return true
			}
		}
	}
	return false
}

// argumentOf: c is an argument of a call of a function whose full name matches.
func argumentOf(p *analysis.Pass, c inspector.Cursor, name *regexp.Regexp) bool {
	call, ok := c.Parent().Node().(*ast.CallExpr)
	return ok && name.MatchString(fullName(p, call))
}

// cleansUp: c runs in a defer or after a `<-ctx.Done()`, where the caller's ctx may have ended and the work needs one of its own.
func cleansUp(p *analysis.Pass, c inspector.Cursor) bool {
	for at := range c.Enclosing() {
		if _, ok := at.Node().(*ast.DeferStmt); ok {
			return true
		}
		for ok := true; ok; at, ok = at.PrevSibling() { // a select's case comes before its body
			if s, isExpr := at.Node().(*ast.ExprStmt); isExpr && waitsForStop(p, s.X) {
				return true
			}
		}
	}
	return false
}

// waitsForStop: e is `<-ctx.Done()`.
func waitsForStop(p *analysis.Pass, e ast.Expr) bool {
	u, ok := e.(*ast.UnaryExpr)
	if !ok || u.Op != token.ARROW {
		return false
	}
	call, ok := u.X.(*ast.CallExpr)
	return ok && fullName(p, call) == "(context.Context).Done"
}

// files yields the cursors of the package's files, skipping generated ones (their authors can't follow a finding)
// and, unless tests, _test.go files.
func files(p *analysis.Pass, tests bool) iter.Seq[inspector.Cursor] {
	return func(yield func(inspector.Cursor) bool) {
		for c := range p.ResultOf[inspect.Analyzer].(*inspector.Inspector).Root().Children() {
			f := c.Node().(*ast.File)
			if ast.IsGenerated(f) || !tests && strings.HasSuffix(p.Fset.File(f.Pos()).Name(), "_test.go") {
				continue
			}
			if !yield(c) {
				return
			}
		}
	}
}

func isCtx(t types.Type) bool {
	n, ok := t.(*types.Named)
	if !ok {
		return false
	}
	o := n.Obj()
	return o.Pkg() != nil && o.Pkg().Path() == "context" && o.Name() == "Context"
}

// fullName names what call calls, "" when that isn't known.
func fullName(p *analysis.Pass, call *ast.CallExpr) string {
	if fn, ok := typeutil.Callee(p.TypesInfo, call).(*types.Func); ok {
		return fn.FullName()
	}
	return ""
}

// callsTo: somewhere in n is a call of a function whose full name matches.
func callsTo(p *analysis.Pass, n ast.Node, name *regexp.Regexp) bool {
	return contains(n, func(n ast.Node) bool {
		call, ok := n.(*ast.CallExpr)
		return ok && name.MatchString(fullName(p, call))
	})
}

// mentionsCtx: the call passes a ctx, or its func literal uses one.
func mentionsCtx(p *analysis.Pass, call *ast.CallExpr) bool {
	return contains(call, func(n ast.Node) bool {
		e, ok := n.(ast.Expr)
		return ok && isCtx(p.TypesInfo.TypeOf(e))
	})
}

// contains: n or something in it is what is asked for.
func contains(n ast.Node, is func(ast.Node) bool) bool {
	found := false
	ast.Inspect(n, func(n ast.Node) bool {
		found = found || is(n)
		return !found
	})
	return found
}
