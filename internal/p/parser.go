package p

import (
	"strconv"
	"strings"
)

type parser struct {
	toks  []token
	i     int
	prog  *Program
	depth int // nesting of expressions, types and statements, for deeper

	plain bool // in a test's assume, before the test's name: no rule goes there, so started and waiting are names

	// Analysing only, see noteSyntax.
	noted   int // the syntax errors so far
	badLine int // the last one's line
	clashes int // the program's clashes before this file
}

// parse parses one file into prog. A syntax error after a keyword name in the same file is dropped: it may only be
// that name misread, and the clash is reported.
func parse(file, src string, prog *Program) (err error) {
	ps := &parser{prog: prog, clashes: len(prog.clashes)}
	defer func() {
		if len(prog.clashes) > ps.clashes {
			err = nil
		}
	}()
	defer catch(&err)
	ps.toks = lex(file, src, ps.noteSyntax)
	for ps.peek().kind != tEOF {
		ps.item(atTop, ps.topDecl)
	}
	return nil
}

// ---- token helpers; syntax errors panic with *Error and parse recovers them ----

func (ps *parser) peek() token { return ps.toks[ps.i] }
func (ps *parser) peekAt(n int) token {
	if ps.i+n < len(ps.toks) {
		return ps.toks[ps.i+n]
	}
	return ps.toks[len(ps.toks)-1]
}
func (ps *parser) next() token { t := ps.toks[ps.i]; ps.i++; return t }

// last is where the last token read ends.
func (ps *parser) last() Pos { return ps.toks[ps.i-1].end() }

func (ps *parser) is(text string) bool {
	t := ps.peek()
	return (t.kind == tPunct || t.kind == tIdent) && t.text == text
}

func (ps *parser) accept(text string) bool {
	if ps.is(text) {
		ps.i++
		return true
	}
	return false
}

func (ps *parser) expect(text string) token {
	if !ps.is(text) {
		return ps.missing(text, errAt(ps.peek().pos, "expected %q, found %s", text, describe(ps.peek())))
	}
	return ps.next()
}

func (ps *parser) ident() (string, Pos) {
	t := ps.peek()
	if t.kind != tIdent {
		ps.fail("expected a name, found %s", describe(t))
	}
	ps.i++
	return t.text, t.pos
}

// name reads the name a declaration introduces, which P's keywords can't be; a clash is noted and parsing goes on.
func (ps *parser) name() (string, Pos) {
	n, pos := ps.ident()
	if keywords[n] {
		ps.prog.clashes = append(ps.prog.clashes, errAt(pos, "%s is a P keyword, so it can't be a name; rename it, e.g. to %s", n, rename(n)))
	}
	return n, pos
}

// rename suggests a name for keyword k: a common one for the keywords translations reach for, else k_.
func rename(k string) string {
	if r, ok := renames[k]; ok {
		return r
	}
	return k + "_"
}

var renames = map[string]string{"data": "payload", "start": "first", "keys": "owned", "values": "vals",
	"sent": "outbox", "send": "doSend", "on": "isOn", "to": "dest", "state": "st", "type": "kind", "new": "fresh",
	"this": "self", "set": "items", "seq": "list", "map": "table", "test": "trial", "spec": "model", "event": "ev"}

// keywords are P's reserved words (PLexer.g4), which P rejects as names.
var keywords = wordSet(`announce any as assert assume axiom bool break case choose cold compose continue
	creates data default defer do else ensures entry enum event eventset except exists exit false float forall
	foreach format fun goto halt hidee hidei hot if ignore implementation in inflight int interface invariant is
	keys Lemma machine main map module new null observes on pairwise param paramtest print Proof prove pure raise
	receive receives refines rename requires return safe scenario send sends sent seq set sizeof spec start state
	string targets test Theorem this to true type union using values var while wise with`)

// wordSet is the set of the words in s.
func wordSet(s string) map[string]bool {
	m := map[string]bool{}
	for w := range strings.FieldsSeq(s) {
		m[w] = true
	}
	return m
}

func (ps *parser) fail(format string, args ...any) {
	panic(errAt(ps.peek().pos, format, args...))
}

func describe(t token) string {
	switch t.kind {
	case tEOF:
		return "end of file"
	default:
		return strconv.Quote(t.text)
	}
}

// define adds name to m, failing if it is already there.
func define[V any](prog *Program, m map[string]V, kind, name string, pos Pos, v V) {
	if _, ok := m[name]; ok {
		prog.note(errAt(pos, "%s %s declared twice", kind, name))
		return
	}
	m[name] = v
}

// list parses comma-separated items up to and including end.
func (ps *parser) list(end string, item func()) {
	for !ps.accept(end) {
		item()
		if !ps.accept(",") {
			ps.expect(end)
			return
		}
	}
}

// ---- declarations ----

func (ps *parser) topDecl() {
	t := ps.peek()
	switch {
	case ps.accept("type"):
		name, pos := ps.name()
		var typ Type = &ForeignType{Pos: pos, Name: name}
		if ps.accept("=") {
			typ = ps.typ()
		}
		ps.expect(";")
		if _, ok := ps.prog.Types[name]; !ok {
			ps.prog.typeAt[name] = pos
		}
		define(ps.prog, ps.prog.Types, "type", name, pos, typ)
	case ps.accept("enum"):
		ps.enumDecl()
	case ps.accept("event"):
		for {
			name, pos := ps.name()
			ev := &EventDecl{Pos: pos, Name: name}
			if ps.accept(":") {
				ev.Payload = ps.typ()
			}
			define(ps.prog, ps.prog.Events, "event", name, pos, ev)
			if !ps.accept(",") {
				break
			}
		}
		ps.expect(";")
	case ps.accept("fun"):
		f := ps.funDecl("")
		define(ps.prog, ps.prog.Funs, "function", f.Name, f.Pos, f)
	case ps.is("machine") || ps.is("spec") || ps.is("scenario"):
		ps.machineDecl()
	case ps.accept("interface"):
		ps.interfaceDecl()
	case ps.accept("param"):
		names, at := ps.names(ps.name)
		ps.expect(":")
		typ := ps.typ()
		ps.expect(";")
		for i, n := range names {
			define(ps.prog, ps.prog.Params, "param", n, at[i], &ParamDecl{Pos: at[i], Name: n, Type: typ, Index: len(ps.prog.Params)})
		}
	case ps.accept("module"):
		name, pos := ps.name()
		ps.expect("=")
		m := &ModuleDecl{Pos: pos, Name: name}
		m.Binds, m.Asserts = ps.moduleExpr()
		ps.expect(";")
		define(ps.prog, ps.prog.Modules, "module", name, pos, m)
	case ps.accept("test"):
		ps.testDecl(false)
	case ps.accept("implementation"):
		ps.testDecl(true)
	case ps.proofDecl():
	default:
		panic(errAt(t.pos, "expected a declaration (type enum event fun machine spec scenario interface param module test implementation pure invariant measure axiom init-condition Lemma Theorem Proof), found %s", describe(t)))
	}
}

// proofDecl parses a declaration of the proof language, reporting whether there was one.
func (ps *parser) proofDecl() bool {
	pr := &ps.prog.Proofs
	pos := ps.peek().pos
	switch {
	case ps.accept("pure"):
		name, npos := ps.name()
		d := &PureDecl{Pos: npos, Name: name, Params: ps.params()}
		ps.expect(":")
		d.Ret = ps.typ()
		if ps.accept("=") {
			d.Body = ps.expr()
		}
		ps.expect(";")
		define(ps.prog, pr.Pures, "pure function", name, npos, d)
	case ps.is("invariant"):
		ps.invariant("")
	case ps.accept("measure"): // no keyword: no other declaration begins with a name
		ps.measure()
	case ps.accept("axiom"):
		pr.Axioms = append(pr.Axioms, ps.expr())
		ps.expect(";")
	case ps.is("init") && ps.peekAt(1).text == "-" && ps.peekAt(2).text == "condition":
		ps.i += 3
		pr.Inits = append(pr.Inits, ps.expr())
		ps.expect(";")
	case ps.accept("Lemma") || ps.accept("Theorem"):
		name, npos := ps.name()
		g := &InvGroup{Pos: npos, Name: name}
		ps.expect("{")
		ps.items(inMachine, func() { g.Invs = append(g.Invs, ps.invariant(name)) })
		define(ps.prog, pr.Groups, "invariant group", name, npos, g)
	case ps.accept("Proof"):
		b := &ProofBlock{Pos: pos}
		if !ps.is("{") {
			b.Name, b.NameAt = ps.name()
		}
		ps.expect("{")
		ps.items(inMachine, func() { b.Cmds = append(b.Cmds, ps.prove()) })
		b.End = ps.last()
		pr.Blocks = append(pr.Blocks, b)
	default:
		return false
	}
	return true
}

// invariant parses `invariant name: expr;`, named group_name inside a group.
func (ps *parser) invariant(group string) *Invariant {
	ps.expect("invariant")
	name, pos := ps.name()
	if group != "" {
		name = group + "_" + name
	}
	ps.expect(":")
	inv := &Invariant{Pos: pos, Name: name, Body: ps.expr()}
	ps.expect(";")
	ps.declare(inv)
	return inv
}

func (ps *parser) declare(inv *Invariant) {
	pr := &ps.prog.Proofs
	define(ps.prog, pr.InvByName, "invariant", inv.Name, inv.Pos, inv)
	pr.Invariants = append(pr.Invariants, inv)
}

// prove parses `prove (goals | * | default) [using (premises | *)] [except invariants];`.
func (ps *parser) prove() *ProveCmd {
	c := &ProveCmd{Pos: ps.expect("prove").pos}
	exprs := func() []Expr {
		out := []Expr{ps.expr()}
		for ps.accept(",") {
			out = append(out, ps.expr())
		}
		return out
	}
	switch {
	case ps.accept("*"):
		c.AllGoals = true
	case ps.accept("default"):
		c.Default = true
	default:
		c.Targets = exprs()
	}
	if ps.accept("using") {
		if c.AllUsing = ps.accept("*"); !c.AllUsing {
			c.Using = exprs()
		}
	}
	if ps.accept("except") {
		c.Except = exprs()
	}
	ps.expect(";")
	return c
}

func (ps *parser) enumDecl() {
	name, pos := ps.name()
	e := &EnumDecl{Pos: pos, Name: name}
	ps.expect("{")
	next := int64(0)
	ps.list("}", func() {
		elem, epos := ps.name()
		if ps.accept("=") {
			next = ps.intLit("enum value must be an integer")
		}
		define(ps.prog, ps.prog.EnumElem, "enum element", elem, epos, e)
		e.Elems, e.At = append(e.Elems, elem), append(e.At, epos)
		e.Values = append(e.Values, next)
		next++
	})
	define(ps.prog, ps.prog.Enums, "enum", name, pos, e)
}

// funDecl parses a function; owner is the enclosing machine's name, or "" at the top level.
func (ps *parser) funDecl(owner string) *FunDecl {
	name, pos := ps.name()
	f := &FunDecl{Pos: pos, Name: name, Params: ps.params()}
	if ps.accept(":") {
		f.Ret = ps.typ()
	}
	f.End = ps.last()
	contract := ps.is("return") || ps.is("requires") || ps.is("ensures")
	if contract || ps.accept(";") { // foreign: implemented in Go
		f.Foreign = name
		if owner != "" {
			f.Foreign = owner + "." + name
		}
		if contract {
			ps.contract(f)
			f.End = ps.last()
		}
		return f
	}
	f.Body = ps.block()
	f.End = ps.last()
	return f
}

// contract parses a foreign function's `return (x: T); requires e; ensures e;` clauses.
func (ps *parser) contract(f *FunDecl) {
	if ps.accept("return") {
		ps.expect("(")
		f.RetName, f.RetAt = ps.name()
		ps.expect(":")
		f.Ret = ps.typ()
		ps.expect(")")
		ps.expect(";")
	}
	for ps.accept("requires") {
		f.Requires = append(f.Requires, ps.expr())
		ps.expect(";")
	}
	for ps.accept("ensures") {
		f.Ensures = append(f.Ensures, ps.expr())
		ps.expect(";")
	}
}

func (ps *parser) params() []Param {
	ps.expect("(")
	var out []Param
	ps.list(")", func() {
		name, pos := ps.name()
		ps.expect(":")
		out = append(out, Param{At: pos, Name: name, Type: ps.typ()})
	})
	return out
}

// interfaceDecl parses after "interface": `I(T) receives e, ...;` (the payload type and receives list are optional).
func (ps *parser) interfaceDecl() {
	name, pos := ps.name()
	d := &InterfaceDecl{Pos: pos, Name: name}
	ps.expect("(")
	if !ps.accept(")") {
		d.Payload = ps.typ()
		ps.expect(")")
	}
	if ps.accept("receives") {
		d.Receives = []string{}
		if !ps.is(";") {
			d.Receives, d.ReceivesAt = ps.names(ps.ident)
		}
	}
	ps.expect(";")
	define(ps.prog, ps.prog.Interfaces, "interface", name, pos, d)
}

func (ps *parser) machineDecl() {
	kind := ps.next().text
	spec := kind != "machine"
	name, pos := ps.name()
	m := &MachineDecl{Pos: pos, Name: name, Spec: spec, Scenario: kind == "scenario", Funs: map[string]*FunDecl{}, StateByName: map[string]*StateDecl{}}
	if spec {
		ps.expect("observes")
		m.Observes, m.ObservesAt = ps.names(ps.ident)
	}
	for ps.is("receives") || ps.is("sends") { // sends is documentation only; receives types the machine's references
		recv := ps.next().text == "receives"
		if recv && m.Receives == nil {
			m.Receives = []string{}
		}
		if !ps.is(";") {
			names, at := ps.names(ps.name)
			if recv {
				m.Receives, m.ReceivesAt = append(m.Receives, names...), append(m.ReceivesAt, at...)
			}
		}
		ps.expect(";")
	}
	ps.expect("{")
	ps.items(inMachine, func() { ps.member(m) })
	m.End = ps.last()
	define(ps.prog, ps.prog.MachineByID, "machine", name, pos, m)
	ps.prog.Machines = append(ps.prog.Machines, m)
}

// member parses a variable, function or state of m.
func (ps *parser) member(m *MachineDecl) {
	switch {
	case ps.is("var"):
		v := ps.varStmt()
		m.Vars, m.fields = append(m.Vars, v), append(m.fields, v.Names...)
	case ps.accept("fun"):
		f := ps.funDecl(m.Name)
		define(ps.prog, m.Funs, "function", f.Name, f.Pos, f)
	default:
		ps.stateDecl(m)
	}
}

// names reads a comma list of names, each with read: name for declarations, ident for references.
func (ps *parser) names(read func() (string, Pos)) (names []string, at []Pos) {
	for {
		n, pos := read()
		names, at = append(names, n), append(at, pos)
		if !ps.accept(",") {
			return names, at
		}
	}
}

func (ps *parser) nameList(read func() (string, Pos)) []string {
	names, _ := ps.names(read)
	return names
}

func (ps *parser) stateDecl(m *MachineDecl) {
	start := ps.accept("start")
	s := &StateDecl{On: map[string]*Trans{}, OnAt: map[string]Pos{}}
	if ps.accept("hot") {
		s.Hot = true
	} else if ps.accept("cold") {
		s.Cold = true
	}
	ps.expect("state")
	s.Name, s.Pos = ps.name()
	define(ps.prog, m.StateByName, "state", s.Name, s.Pos, s)
	m.States = append(m.States, s)
	if start {
		if m.Start != nil {
			ps.prog.note(errAt(s.Pos, "machine %s has two start states", m.Name))
		}
		m.Start = s
	}
	ps.expect("{")
	ps.items(inState, func() { ps.stateItem(s) })
	s.End = ps.last()
}

// stateItem parses a handler of s.
func (ps *parser) stateItem(s *StateDecl) {
	pos := ps.peek().pos
	switch {
	case ps.accept("entry"):
		if s.Entry != nil {
			ps.prog.note(errAt(pos, "state %s has two entry handlers", s.Name))
		}
		s.Entry = ps.handler()
	case ps.accept("exit"):
		if s.Exit != nil {
			ps.prog.note(errAt(pos, "state %s has two exit handlers", s.Name))
		}
		s.Exit = ps.handler()
	case ps.accept("defer"):
		ps.trans(s, &Trans{Pos: pos, Kind: Defer})
		ps.expect(";")
	case ps.accept("ignore"):
		ps.trans(s, &Trans{Pos: pos, Kind: Ignore})
		ps.expect(";")
	case ps.accept("on"):
		t := &Trans{Pos: pos}
		ps.trans(s, t)
		if ps.accept("goto") {
			t.Kind = Goto
			t.Goto, t.GotoAt = ps.ident()
			if ps.accept("with") {
				t.Fun = ps.handler()
			} else {
				ps.expect(";")
			}
		} else {
			ps.expect("do")
			t.Kind = Do
			t.Fun = ps.handler()
		}
	default:
		ps.fail("expected entry, exit, on, defer or ignore in state %s, found %s", s.Name, describe(ps.peek()))
	}
}

// trans reads the events that s handles with t.
func (ps *parser) trans(s *StateDecl, t *Trans) {
	events, at := ps.names(ps.ident)
	for i, e := range events {
		if _, ok := s.On[e]; ok {
			ps.prog.note(errAt(at[i], "state %s handles event %s twice", s.Name, e))
			continue
		}
		s.On[e], s.OnAt[e] = t, at[i]
	}
}

// handler is `Name;` (a declared function) or `[(param: T)] { body }`.
func (ps *parser) handler() *FunDecl {
	pos := ps.peek().pos
	if ps.peek().kind == tIdent && ps.peekAt(1).text == ";" {
		name, _ := ps.ident()
		ps.expect(";")
		return &FunDecl{Pos: pos, Name: name}
	}
	f := &FunDecl{Pos: pos}
	if ps.is("(") {
		f.Params = ps.params()
	}
	f.Body = ps.block()
	f.End = ps.last()
	return f
}

// moduleExpr collects the machines (with interface bindings), module names and asserted specs of a module
// expression. Composition, hiding and main only matter to P's module type checks, so they just pass bindings through.
func (ps *parser) moduleExpr() (binds []Bind, asserts []string) {
	switch {
	case ps.accept("("):
		binds, asserts = ps.moduleExpr()
		ps.expect(")")
	case ps.accept("{"):
		ps.list("}", func() {
			b := Bind{}
			b.Name, _ = ps.ident()
			if ps.accept("-") {
				ps.expect(">")
				b.Iface, _ = ps.ident()
			}
			binds = append(binds, b)
		})
	case ps.accept("union"), ps.accept("compose"):
		for {
			b, a := ps.moduleExpr()
			binds, asserts = append(binds, b...), append(asserts, a...)
			if !ps.accept(",") {
				break
			}
		}
	case ps.accept("assert"):
		asserts = ps.nameList(ps.ident)
		ps.expect("in")
		b, a := ps.moduleExpr()
		binds, asserts = b, append(asserts, a...)
	case ps.accept("hidee"), ps.accept("hidei"):
		ps.nameList(ps.ident)
		ps.expect("in")
		binds, asserts = ps.moduleExpr()
	case ps.accept("main"):
		ps.ident()
		ps.expect("in")
		binds, asserts = ps.moduleExpr()
	case ps.accept("rename"):
		old, _ := ps.ident()
		ps.expect("to")
		name, _ := ps.ident()
		ps.expect("in")
		binds, asserts = ps.moduleExpr()
		for i, b := range binds { // `new name` now creates what `new old` did
			if b.Iface == old || b.Iface == "" && b.Name == old {
				binds[i].Iface = name
			}
		}
	default:
		n, _ := ps.ident()
		binds = []Bind{{Name: n, Bare: true}}
	}
	return binds, asserts
}

// testDecl parses after "test" (impl false) or "implementation", which takes no params or asserts:
// [param (x in [v, ...], ...)] [assume expr] [pairwise | (N wise)] name [main=M] : [assert specs in] modExpr ;
func (ps *parser) testDecl(impl bool) {
	t := &TestDecl{}
	if !impl && ps.accept("param") {
		pt := &ParamTest{}
		ps.expect("(")
		ps.list(")", func() {
			d := ParamDomain{}
			d.Name, _ = ps.ident()
			ps.expect("in")
			ps.expect("[")
			ps.list("]", func() { d.Values = append(d.Values, ps.paramValue()) })
			pt.Domain = append(pt.Domain, d)
		})
		if ps.accept("assume") {
			ps.plain = true
			pt.Assume = ps.expr()
			ps.plain = false
		}
		if ps.accept("pairwise") {
			pt.Twise = 2
		} else if ps.is("(") && ps.peekAt(2).text == "wise" {
			ps.next()
			num := ps.next()
			n, err := strconv.Atoi(num.text)
			if err != nil || n < 1 || n > len(pt.Domain) {
				panic(errAt(num.pos, "twise number must be in 1..%d", len(pt.Domain)))
			}
			pt.Twise = n
			ps.expect("wise")
			ps.expect(")")
		}
		t.Param = pt
	}
	name, pos := ps.name()
	t.Name, t.Pos = name, pos
	ps.expect("[")
	ps.expect("main")
	ps.expect("=")
	t.Main, _ = ps.ident()
	ps.expect("]")
	ps.expect(":")
	t.Binds, t.Asserts = ps.moduleExpr()
	if impl && len(t.Asserts) > 0 {
		ps.prog.note(errAt(t.Pos, "implementation %s can't assert specs", t.Name))
	}
	ps.expect(";")
	ps.prog.Tests = append(ps.prog.Tests, t)
}

// paramValue is a test parameter's value: a bool or a (possibly negative) int literal.
func (ps *parser) paramValue() Value {
	switch {
	case ps.accept("true"):
		return BoolV(true)
	case ps.accept("false"):
		return BoolV(false)
	}
	return IntV(ps.intLit("a test parameter value must be a bool or int literal"))
}

// intLit parses an int literal, possibly negative.
func (ps *parser) intLit(msg string) int64 {
	neg := ps.accept("-")
	t := ps.peek()
	v, err := strconv.ParseInt(t.text, 10, 64)
	if t.kind != tInt || err != nil {
		ps.fail("%s", msg)
	}
	ps.i++
	if neg {
		v = -v
	}
	return v
}

// ---- types ----

func (ps *parser) typ() Type { return deeper(&ps.depth, ps.typAt) }

func (ps *parser) typAt() Type {
	pos := ps.peek().pos
	switch {
	case ps.accept("seq"):
		ps.expect("[")
		t := &SeqType{Pos: pos, Elem: ps.typ()}
		ps.expect("]")
		return t
	case ps.accept("set"):
		ps.expect("[")
		t := &SetType{Pos: pos, Elem: ps.typ()}
		ps.expect("]")
		return t
	case ps.accept("map"):
		ps.expect("[")
		k := ps.typ()
		ps.expect(",")
		t := &MapType{Pos: pos, Key: k, Val: ps.typ()}
		ps.expect("]")
		return t
	case ps.accept("("):
		t := &TupleType{Pos: pos}
		named := ps.peek().kind == tIdent && ps.peekAt(1).text == ":"
		if named {
			t.Names = []string{}
		}
		for {
			if named {
				n, npos := ps.name()
				ps.expect(":")
				t.Names, t.At = append(t.Names, n), append(t.At, npos)
			}
			t.Elems = append(t.Elems, ps.typ())
			if !ps.accept(",") || ps.is(")") {
				break
			}
		}
		ps.expect(")")
		return t
	}
	name, _ := ps.ident()
	return &NamedType{Pos: pos, Name: name}
}

// ---- statements ----

func (ps *parser) block() *Block {
	b := &Block{Pos: ps.expect("{").pos}
	ps.items(inBody, func() { b.Stmts = append(b.Stmts, ps.stmt()) })
	return b
}

func (ps *parser) varStmt() *VarStmt {
	pos := ps.expect("var").pos
	v := &VarStmt{Pos: pos}
	v.Names, v.At = ps.names(ps.name)
	ps.expect(":")
	v.Type = ps.typ()
	ps.expect(";")
	return v
}

func (ps *parser) stmt() Stmt { return deeper(&ps.depth, ps.stmtAt) }

func (ps *parser) stmtAt() Stmt {
	pos := ps.peek().pos
	switch {
	case ps.accept(";"):
		return &Block{Pos: pos} // empty statement
	case ps.is("{"):
		return ps.block()
	case ps.is("var"):
		return ps.varStmt()
	case ps.accept("if"):
		ps.expect("(")
		s := &IfStmt{Pos: pos, Cond: ps.expr()}
		ps.expect(")")
		s.Then = ps.stmt()
		if ps.accept("else") {
			s.Else = ps.stmt()
		}
		return s
	case ps.accept("while"):
		ps.expect("(")
		s := &WhileStmt{Pos: pos, Cond: ps.expr()}
		ps.expect(")")
		s.Body = ps.stmt()
		return s
	case ps.accept("foreach"):
		ps.expect("(")
		v, vpos := ps.ident()
		ps.expect("in")
		s := &ForeachStmt{Pos: pos, Item: &IdentExpr{Pos: vpos, Name: v}, Coll: ps.expr()}
		ps.expect(")")
		for ps.accept("invariant") {
			s.Invariants = append(s.Invariants, ps.expr())
			ps.expect(";")
		}
		s.Body = ps.stmt()
		return s
	case ps.accept("break"):
		ps.expect(";")
		return &BreakStmt{Pos: pos}
	case ps.accept("continue"):
		ps.expect(";")
		return &ContinueStmt{Pos: pos}
	case ps.accept("return"):
		s := &ReturnStmt{Pos: pos}
		if !ps.is(";") {
			s.X = ps.expr()
		}
		ps.expect(";")
		return s
	case ps.accept("assert"):
		s := &AssertStmt{Pos: pos, Cond: ps.expr()}
		if ps.accept(",") {
			s.Msg = ps.expr()
		}
		ps.expect(";")
		return s
	case ps.accept("assume"):
		s := &AssumeStmt{Pos: pos, Cond: ps.expr()}
		if ps.accept(",") {
			s.Msg = ps.expr()
		}
		ps.expect(";")
		return s
	case ps.accept("print"):
		s := &PrintStmt{Pos: pos, X: ps.expr()}
		ps.expect(";")
		return s
	case ps.accept("send"):
		s := &SendStmt{Pos: pos, Target: ps.expr()}
		ps.expect(",")
		s.Event = ps.expr()
		s.Payload = ps.payload()
		ps.expect(";")
		return s
	case ps.accept("announce"):
		s := &AnnounceStmt{Pos: pos, Event: ps.expr()}
		s.Payload = ps.payload()
		ps.expect(";")
		return s
	case ps.accept("raise"):
		s := &RaiseStmt{Pos: pos, Event: ps.expr()}
		s.Payload = ps.payload()
		ps.expect(";")
		return s
	case ps.accept("goto"):
		s := &GotoStmt{Pos: pos}
		s.State, s.StateAt = ps.ident()
		s.Payload = ps.payload()
		ps.expect(";")
		return s
	case ps.accept("receive"):
		s := &ReceiveStmt{Pos: pos}
		ps.expect("{")
		for !ps.accept("}") {
			ps.expect("case")
			c := RecvCase{}
			c.Events, c.At = ps.names(ps.ident)
			ps.expect(":")
			c.Fun = ps.handler()
			s.Cases = append(s.Cases, c)
		}
		return s
	}
	x := ps.expr()
	switch {
	case ps.accept("="):
		s := &AssignStmt{Pos: pos, LHS: x, RHS: ps.expr()}
		ps.expect(";")
		return s
	case ps.accept("+="):
		ps.expect("(")
		args := ps.exprList(")")
		var s *InsertStmt
		switch len(args) {
		case 1:
			s = &InsertStmt{Pos: pos, Coll: x, Key: args[0]}
		case 2:
			s = &InsertStmt{Pos: pos, Coll: x, Key: args[0], Val: args[1]}
		default:
			panic(errAt(pos, "+= takes (element) or (index or key, value)"))
		}
		ps.expect(";")
		return s
	case ps.accept("-="):
		s := &RemoveStmt{Pos: pos, Coll: x, Key: ps.expr()}
		ps.expect(";")
		return s
	}
	ps.expect(";")
	switch x.(type) {
	case *CallExpr, *NewExpr:
	default:
		ps.noteSyntax(errAt(pos, "expression statement must be a call or new"))
	}
	return &ExprStmt{Pos: pos, X: x}
}

// payload parses `, a[, b...]` after an event or state: one argument as itself, several as an unnamed tuple.
func (ps *parser) payload() Expr {
	if !ps.accept(",") {
		return nil
	}
	pos := ps.peek().pos
	args := []Expr{ps.expr()}
	for ps.accept(",") {
		args = append(args, ps.expr())
	}
	return pack(pos, args)
}

func pack(pos Pos, args []Expr) Expr {
	switch len(args) {
	case 0:
		return nil
	case 1:
		return args[0]
	}
	return &TupleExpr{Pos: pos, Elems: args, Packed: true}
}

// exprList parses comma-separated expressions up to and including end.
func (ps *parser) exprList(end string) []Expr {
	var out []Expr
	ps.list(end, func() { out = append(out, ps.expr()) })
	return out
}

// ---- expressions, lowest precedence first ----

// Binary operator levels, lowest precedence first; casts bind between the two groups.
var (
	logical    = [][]string{{"<==>"}, {"==>"}, {"||"}, {"&&"}, {"==", "!="}, {"<", ">", "<=", ">=", "in"}}
	arithmetic = [][]string{{"+", "-"}, {"*", "/", "%"}}
	unaryOps   = []string{"!", "-"}
)

func (ps *parser) expr() Expr { return ps.binary(logical, ps.cast) }

// binary parses left-associative operators of levels over operand.
func (ps *parser) binary(levels [][]string, operand func() Expr) Expr {
	if len(levels) == 0 {
		return operand()
	}
	x := ps.binary(levels[1:], operand)
	for n := 0; ; n++ {
		op, ok := ps.anyOf(levels[0])
		if !ok {
			return x
		}
		pos := ps.toks[ps.i-1].pos
		if op == "==>" && n > 0 { // x is this loop's own ==>, never a parenthesized one
			ps.prog.Warnings = append(ps.prog.Warnings, Warning{Pos: pos, Msg: "a ==> b ==> c reads as (a ==> b) ==> c, as in P; parenthesize it"})
		}
		x = &BinaryExpr{Pos: pos, Op: op, X: x, Y: ps.binary(levels[1:], operand)}
	}
}

func (ps *parser) anyOf(ops []string) (string, bool) {
	for _, op := range ops {
		if ps.accept(op) {
			return op, true
		}
	}
	return "", false
}

func (ps *parser) cast() Expr {
	x := ps.binary(arithmetic, ps.unary)
	for ps.is("as") || ps.is("to") {
		t := ps.next()
		x = &CastExpr{Pos: t.pos, X: x, T: ps.typ(), To: t.text == "to"}
	}
	return x
}

func (ps *parser) unary() Expr { return deeper(&ps.depth, ps.unaryAt) }

func (ps *parser) unaryAt() Expr { // every nested expression passes through here
	pos := ps.peek().pos
	if op, ok := ps.anyOf(unaryOps); ok {
		return &UnaryExpr{Pos: pos, Op: op, X: ps.unary()}
	}
	if sent := ps.is("sent"); sent || ps.is("inflight") {
		ps.i++
		return &FlyingExpr{Pos: pos, X: ps.postfix(), Sent: sent}
	}
	if ps.applied("started") {
		return &StartedExpr{Pos: pos, X: ps.postfix()}
	}
	if ps.applied("waiting") {
		e := &WaitingExpr{Pos: pos, X: ps.postfix()}
		if ps.accept("for") {
			e.Event, e.EventAt = ps.ident()
		}
		return e
	}
	return ps.postfix()
}

// applied accepts word before a name. It isn't a keyword: a name called word stays one, as two names in a row are no other expression.
func (ps *parser) applied(word string) bool {
	next := ps.peekAt(1)
	return !ps.plain && next.kind == tIdent && !afterOperand[next.text] && ps.accept(word)
}

// afterOperand are the words that may follow an operand: operators, and a prove command's clauses.
var afterOperand = map[string]bool{"in": true, "is": true, "as": true, "to": true, "targets": true, "using": true, "except": true}

func (ps *parser) postfix() Expr {
	x := ps.primary()
	for {
		pos := ps.peek().pos
		switch {
		case ps.accept("."):
			t := ps.peek()
			switch t.kind {
			case tIdent:
				x = &FieldExpr{Pos: pos, X: x, Name: t.text}
			case tInt:
				n, _ := strconv.Atoi(t.text)
				x = &TupleIdxExpr{Pos: pos, X: x, Idx: n}
			default:
				ps.fail("expected a field name or tuple index after .")
			}
			ps.i++
		case ps.accept("["):
			x = &IndexExpr{Pos: pos, X: x, Idx: ps.expr()}
			ps.expect("]")
		case ps.accept("is"):
			name, at := ps.ident()
			x = &TestExpr{Pos: pos, X: x, Name: name, NameAt: at}
		case ps.accept("targets"):
			x = &TargetsExpr{Pos: pos, X: x, Target: ps.postfix()}
		case !ps.plain && ps.accept("before"): // no keyword: after an operand only a test's name could be called so
			x = &BeforeExpr{Pos: pos, X: x, Y: ps.postfix()}
		default:
			return x
		}
	}
}

const (
	builtinChoose = "choose"
	builtinFormat = "format"
	builtinKeys   = "keys"
	builtinSizeof = "sizeof"
	builtinValues = "values"
	loopVisited   = "visited" // in a foreach invariant, unless a variable has the name
	loopOld       = "old"     // old(x) in a foreach invariant, unless a function has the name
)

var builtins = map[string]bool{builtinSizeof: true, builtinKeys: true, builtinValues: true, builtinChoose: true, builtinFormat: true}

func (ps *parser) primary() Expr {
	t := ps.peek()
	pos := t.pos
	switch t.kind {
	case tInt:
		ps.i++
		n, err := strconv.ParseInt(t.text, 10, 64)
		if err != nil {
			panic(errAt(pos, "bad integer %s", t.text))
		}
		return &LitExpr{Pos: pos, V: IntV(n)}
	case tFloat:
		ps.i++
		f, err := strconv.ParseFloat(t.text, 64)
		if err != nil {
			panic(errAt(pos, "bad float %s", t.text))
		}
		return &LitExpr{Pos: pos, V: FloatV(f)}
	case tString:
		ps.i++
		return &LitExpr{Pos: pos, V: StrV(t.text)}
	case tEOF:
		ps.fail("unexpected end of file")
	case tPunct:
		switch {
		case ps.accept("$"):
			return &NondetExpr{Pos: pos}
		case ps.accept("$$"):
			return &NondetExpr{Pos: pos, Fair: true}
		case ps.accept("("):
			return ps.parenOrTuple(pos)
		}
		ps.fail("unexpected %s", describe(t))
	case tIdent: // keywords and names, below
	}
	switch {
	case ps.accept("true"):
		return &LitExpr{Pos: pos, V: BoolV(true)}
	case ps.accept("false"):
		return &LitExpr{Pos: pos, V: BoolV(false)}
	case ps.accept("null"):
		return &LitExpr{Pos: pos, V: Null}
	case ps.accept("this"):
		return &ThisExpr{Pos: pos}
	case ps.accept("default"):
		ps.expect("(")
		d := &DefaultExpr{Pos: pos, T: ps.typ()}
		ps.expect(")")
		return d
	case ps.is("forall") || ps.is("exists"):
		q := &QuantExpr{Pos: pos, Exists: ps.next().text == "exists", New: ps.accept("new")}
		q.Bound = ps.params()
		ps.expect("::")
		q.Body = ps.expr()
		return q
	case ps.accept("new"):
		name, at := ps.ident()
		ps.expect("(")
		return &NewExpr{Pos: pos, Machine: name, NameAt: at, Payload: pack(pos, ps.exprList(")"))}
	}
	name, _ := ps.ident()
	if ps.accept("(") {
		return &CallExpr{Pos: pos, Name: name, Args: ps.exprList(")")}
	}
	return &IdentExpr{Pos: pos, Name: name}
}

// parenOrTuple parses after "(": (x), (x,), (a, b), (name = x, ...).
func (ps *parser) parenOrTuple(pos Pos) Expr {
	if ps.peek().kind == tIdent && ps.peekAt(1).text == "=" {
		t := &TupleExpr{Pos: pos, Names: []string{}}
		ps.list(")", func() {
			n, npos := ps.name()
			ps.expect("=")
			t.Names, t.At = append(t.Names, n), append(t.At, npos)
			t.Elems = append(t.Elems, ps.expr())
		})
		return t
	}
	x := ps.expr()
	if ps.accept(")") {
		return x
	}
	t := &TupleExpr{Pos: pos, Elems: []Expr{x}}
	for ps.accept(",") && !ps.is(")") {
		t.Elems = append(t.Elems, ps.expr())
	}
	ps.expect(")")
	return t
}
