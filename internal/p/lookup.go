package p

import (
	"cmp"
	"fmt"
	"slices"
	"strings"
)

// Definition is the declaration of the name at pos; nil if there is none.
func (a *Analysis) Definition(pos Pos) *Symbol {
	if f := a.files[pos.File]; f != nil {
		if i := f.name(pos); i >= 0 {
			return a.symbol(f, i)
		}
	}
	return nil
}

// Hover says what the name at pos, which goes from from to to, stands for: how it is declared, as code with the
// comments beside it. It is "" when there is no name, or nothing is known of it.
func (a *Analysis) Hover(pos Pos) (code string, from, to Pos) {
	f := a.files[pos.File]
	if f == nil {
		return "", pos, pos
	}
	i := f.name(pos)
	if i < 0 {
		return "", pos, pos
	}
	t := f.toks[i]
	if s := a.symbol(f, i); s != nil {
		code = a.code(s)
	} else if doc := words[t.text]; doc != "" {
		code = "// " + doc
	}
	return code, t.pos, t.end()
}

// name is the index of the name at pos, or that ends there; -1 for none.
func (f *file) name(pos Pos) int {
	i := f.at(pos)
	if i > 0 && f.toks[i].kind != tIdent && f.toks[i].pos == pos { // between a name and a sign
		if f.toks[i-1].end() == pos {
			i--
		}
	}
	if i < 0 || f.toks[i].kind != tIdent {
		return -1
	}
	return i
}

func (f *file) text(i int) string {
	if i < 0 || i >= len(f.toks) || f.toks[i].kind != tIdent && f.toks[i].kind != tPunct {
		return ""
	}
	return f.toks[i].text
}

// before is the word before the name at i, or before the comma list that i is in.
func (f *file) before(i int) string {
	for f.text(i-1) == "," && i > 1 && f.toks[i-2].kind == tIdent {
		i -= 2
	}
	return f.text(i - 1)
}

// The words that a list of events, or of invariants, comes after.
var beforeEvents, beforeGoals = wordSet("on defer ignore case observes receives sends"), wordSet("prove using except")

// within says that pos is in what begins at from and ends at to.
func within(pos, from, to Pos) bool {
	return pos.File == from.File && from.compare(pos) <= 0 && pos.compare(to) <= 0
}

func (n *declared) machineAt(pos Pos) *MachineDecl {
	for _, m := range n.prog.Machines {
		if within(pos, m.Pos, m.End) {
			return m
		}
	}
	return nil
}

func (n *declared) stateAt(m *MachineDecl, pos Pos) *StateDecl {
	for _, s := range m.States {
		if within(pos, s.Pos, s.End) {
			return s
		}
	}
	return nil
}

// funsAt are the functions around pos, the innermost first.
func (n *declared) funsAt(pos Pos) (out []*FunDecl) {
	for _, f := range n.funs {
		if within(pos, f.Pos, f.End) {
			out = append(out, f)
		}
	}
	slices.SortFunc(out, func(a, b *FunDecl) int { return b.compare(a.Pos) })
	return out
}

// locals are the variables and parameters of the functions around pos, the innermost function's first.
func (n *declared) locals(pos Pos) []*Symbol {
	var out []*Symbol
	for _, f := range n.funsAt(pos) {
		for _, p := range f.Params {
			out = append(out, n.sites[p.At])
		}
		if f.RetName != "" {
			out = append(out, n.sites[f.RetAt])
		}
		if f.Body != nil {
			eachVar(f.Body, func(v *VarStmt) {
				for _, at := range v.At {
					out = append(out, n.sites[at])
				}
			})
		}
	}
	return out
}

// spot is what may go at a place that takes only some names: declarations of the program's, and of the machine around
// it, and P's own words.
type spot struct {
	top, member []Kind
	words       []string
}

// spot is what goes at token i, by the tokens before it; nil if that is a value, or the start of something.
func (f *file) spot(i int) *spot {
	switch prev := f.text(i - 1); prev {
	case "goto":
		return &spot{member: []Kind{KindState}}
	case "new":
		return &spot{top: []Kind{KindMachine, KindInterface}}
	case "for":
		if f.text(i-3) == "measure" {
			return &spot{top: []Kind{KindSpec}}
		}
		return &spot{top: []Kind{KindEvent}} // waiting m for eX
	case "entry", "exit", "do", "with":
		return &spot{top: []Kind{KindFunction}, member: []Kind{KindFunction}}
	case "=":
		if f.text(i-2) == "main" {
			return &spot{top: []Kind{KindMachine}}
		}
	}
	switch before := f.before(i); {
	case beforeEvents[before]:
		return &spot{top: []Kind{KindEvent}, words: []string{haltEvent, nullEvent}}
	case beforeGoals[before]:
		return &spot{top: []Kind{KindInvariant, KindLemma}, words: []string{"default"}}
	case f.isType(i):
		return &spot{top: []Kind{KindType, KindEnum, KindMachine, KindSpec, KindEvent, KindInterface},
			words: []string{typeInt, typeBool, typeString, typeFloat, typeEvent, typeMachine, "seq", "set", "map", "any", "data"}}
	}
	return nil
}

// named is the first of ss called name that is of one of kinds, an earlier one of these first.
func named(ss []*Symbol, name string, kinds ...Kind) *Symbol {
	for _, k := range kinds {
		if i := slices.IndexFunc(ss, func(s *Symbol) bool { return s.Kind == k && s.Name == name }); i >= 0 {
			return ss[i]
		}
	}
	return nil
}

// symbol is what token i of f, a name, stands for; nil if that isn't known.
func (a *Analysis) symbol(f *file, i int) *Symbol {
	t := f.toks[i]
	if at, ok := a.inits[t.pos]; ok {
		return a.sites[at]
	}
	if s := cmp.Or(a.sites[t.pos], a.bound[t.pos]); s != nil {
		return s
	}
	members := a.members(a.machineAt(t.pos))
	switch f.text(i - 1) {
	case ".":
		return named(a.fieldsAt(f.toks[i-1].pos), t.text, KindField, KindVariable)
	case "is":
		if e := a.tests[f.toks[i-1].pos]; e != nil && e.State != nil {
			return a.sites[e.State.Pos]
		}
		return cmp.Or(named(a.top, t.text, KindMachine, KindSpec, KindEvent), a.anyState(t.text))
	}
	if at := f.spot(i); at != nil {
		if s := cmp.Or(named(members, t.text, at.member...), named(a.top, t.text, at.top...)); s != nil {
			return s
		}
		if inv := a.prog.Proofs.InvByName[t.text]; inv != nil && beforeGoals[f.before(i)] { // group_name
			return a.sites[inv.Pos]
		}
		return nil
	}
	if f.text(i+1) == "(" {
		return cmp.Or(named(members, t.text, KindFunction), named(a.top, t.text, KindFunction, KindPure))
	}
	return cmp.Or(named(a.locals(t.pos), t.text, KindVariable, KindParameter), named(members, t.text, KindVariable), named(a.top, t.text, KindParam),
		a.element(t.text), named(a.top, t.text, KindEvent, KindMachine, KindSpec, KindType, KindEnum, KindInterface, KindModule,
			KindInvariant, KindLemma, KindPure, KindFunction, KindTest), named(members, t.text, KindState))
}

// isType says that a type goes at token i.
func (f *file) isType(i int) bool {
	switch f.text(i - 1) {
	case ":":
		for j := i - 2; j >= 0 && f.toks[j].pos.Line == f.toks[i].pos.Line; j-- { // a receive's `case e: Handler;`
			if f.text(j) == "case" {
				return false
			}
		}
		return f.text(i-3) != "invariant" && f.text(i-3) != "for" // a name's, before what it says, and a measure's numbers
	case "as", "to":
		return true
	case "[":
		w := f.text(i - 2)
		return w == "seq" || w == "set" || w == "map"
	case "(":
		return f.text(i-2) == "default"
	case "=":
		return f.text(i-3) == "type"
	case ",": // map[K, V], or a tuple type's next element
		depth := 0
		for j := i - 2; j > 0; j-- {
			switch f.text(j) {
			case "]", ")":
				depth++
			case "[", "(":
				if depth--; depth < 0 {
					return f.isType(j) || f.text(j-1) == "map"
				}
			case ";", "{", "}":
				return false
			}
		}
	}
	return false
}

// members are what m declares.
func (n *declared) members(m *MachineDecl) []*Symbol {
	if m == nil || n.sites[m.Pos] == nil {
		return nil
	}
	return n.sites[m.Pos].Children
}

func (n *declared) element(name string) *Symbol {
	if e := n.prog.EnumElem[name]; e != nil {
		if i := slices.Index(e.Elems, name); i >= 0 {
			return n.sites[e.At[i]]
		}
	}
	return nil
}

func (n *declared) anyState(name string) *Symbol {
	for _, m := range n.prog.Machines {
		if s := m.StateByName[name]; s != nil {
			return n.sites[s.Pos]
		}
	}
	return nil
}

// fieldsAt are what may follow the dot at pos: a named tuple's fields, a machine's or spec's variables in a proof.
func (a *Analysis) fieldsAt(dot Pos) []*Symbol {
	e := a.fields[dot]
	if e == nil {
		return nil
	}
	if id, ok := e.X.(*IdentExpr); ok && id.Kind == SpecRef {
		return a.varsOf(a.prog.MachineByID[id.Name])
	}
	t := a.prog.tys[e.X]
	if t == nil {
		return nil
	}
	if t.kind == kEvent && a.prog.Events[t.name] != nil {
		if d, ok := underlying(a.prog.Events[t.name].Payload).(*TupleType); ok {
			return a.fieldsOf(d)
		}
		return nil
	}
	if t.kind == kPerm {
		return a.varsOf(a.prog.MachineByID[t.name])
	}
	return a.fieldsOf(t.decl)
}

func (a *Analysis) fieldsOf(t *TupleType) (out []*Symbol) {
	if t != nil {
		for _, at := range t.At {
			out = append(out, a.sites[at])
		}
	}
	return out
}

func (a *Analysis) varsOf(m *MachineDecl) (out []*Symbol) {
	if m != nil {
		for _, v := range m.Vars {
			for _, at := range v.At {
				out = append(out, a.sites[at])
			}
		}
	}
	return out
}

// ---- what a declaration looks like ----

// maxLines is how much of a long declaration is shown.
const maxLines = 15

// code is s's declaration, with the comments above and beside it.
func (a *Analysis) code(s *Symbol) string {
	f := a.files[s.File]
	i := f.at(s.Pos)
	if i < 0 {
		return s.Name
	}
	doc, beside := f.comments(i)
	out := doc + a.declaration(f, i, s) + beside
	if s.Kind != KindType && s.typ != nil { // what its type is short for
		if n, ok := s.typ.(*NamedType); ok && (n.Alias != nil || n.Enum != nil) {
			if j := slices.IndexFunc(a.top, func(t *Symbol) bool {
				return (t.Kind == KindType || t.Kind == KindEnum) && t.Name == n.Name
			}); j >= 0 {
				t := a.top[j]
				tf := a.files[t.File]
				out += "\n" + a.declaration(tf, tf.at(t.Pos), t)
			}
		}
	}
	if lines := strings.Split(out, "\n"); len(lines) > maxLines {
		out = strings.Join(lines[:maxLines], "\n") + "\n…"
	}
	return out
}

func (a *Analysis) declaration(f *file, i int, s *Symbol) string {
	switch s.Kind {
	case KindEvent, KindParam:
		word := map[Kind]string{KindEvent: "event ", KindParam: "param "}[s.Kind]
		return word + s.Name + a.typed(s) + ";"
	case KindVariable:
		return "var " + s.Name + a.typed(s) + ";"
	case KindParameter, KindField:
		return s.Name + a.typed(s)
	case KindElement:
		e := a.prog.EnumElem[s.Name]
		if e == nil {
			return s.Name
		}
		return fmt.Sprintf("%s = %d // enum %s", s.Name, e.Values[slices.Index(e.Elems, s.Name)], e.Name)
	case KindState:
		for i > 0 && slices.Contains([]string{"state", "hot", "cold", "start"}, f.text(i-1)) {
			i--
		}
		return f.upTo(i, "{") + " // of " + s.of.Name
	case KindMachine:
		out := f.upTo(i-1, "{")
		if st := s.of.Start; st != nil && st.Entry != nil && len(st.Entry.Params) > 0 {
			p := st.Entry.Params[0]
			out += "\n// new " + s.Name + "(" + p.Name + ": " + a.written(p.Type) + ")"
		}
		return out
	case KindSpec:
		return f.upTo(i-1, "{")
	case KindFunction:
		if s.fun.Body != nil {
			return "fun " + f.upTo(i, "{")
		}
		return "fun " + f.upTo(i, ";")
	case KindEnum:
		return "enum " + f.source(s.Pos, f.toks[f.next(i, "}")].end())
	case KindLemma:
		return f.upTo(i-1, "{")
	default:
		return f.text(i-1) + " " + f.upTo(i, ";") + ";"
	}
}

func (a *Analysis) typed(s *Symbol) string {
	if s.typ == nil {
		return ""
	}
	return ": " + a.written(s.typ)
}

// written is t as the program writes it.
func (a *Analysis) written(t Type) string {
	f := a.files[t.pos().File]
	i := f.at(t.pos())
	if i < 0 {
		return ""
	}
	from, depth := i, 0
	for ; i < len(f.toks); i++ {
		switch f.text(i) {
		case "(", "[":
			depth++
		case ")", "]":
			depth--
		}
		if next := f.text(i + 1); depth == 0 && next != "[" || depth < 0 {
			break
		}
	}
	return f.source(f.toks[from].pos, f.toks[min(i, len(f.toks)-1)].end())
}

// upTo is the code from token i up to the next sign outside parentheses, without it.
func (f *file) upTo(i int, sign string) string {
	i = max(i, 0)
	return f.source(f.toks[i].pos, f.toks[max(i, f.next(i, sign)-1)].end())
}

// next is the index of the first sign from token i on that is outside parentheses, or of the end of the file.
func (f *file) next(i int, sign string) int {
	for depth := 0; i < len(f.toks)-1; i++ {
		switch w := f.text(i); w {
		case sign:
			if depth <= 0 {
				return i
			}
		case "(", "[":
			depth++
		case ")", "]":
			depth--
		}
	}
	return i
}

// offset is where pos is in the file's text.
func (f *file) offset(pos Pos) int {
	if pos.Line > len(f.starts) {
		return len(f.Text)
	}
	return min(f.starts[pos.Line-1]+pos.Col-1, len(f.Text))
}

func (f *file) source(from, to Pos) string {
	return f.Text[f.offset(from):max(f.offset(from), f.offset(to))]
}

// comments are those on the lines right above the declaration whose name is token i, and the one that ends its line.
func (f *file) comments(i int) (above, beside string) {
	for j := i - 1; j >= 0 && f.toks[j].pos.Line == f.toks[i].pos.Line; j-- {
		if w := f.text(j); w == "(" || w == "{" || w == ";" { // the line's comments are about more than this
			return "", ""
		}
	}
	lines := strings.Split(f.Text, "\n")
	n := f.toks[i].pos.Line - 1
	last := i
	for last+1 < len(f.toks)-1 && f.toks[last+1].pos.Line == f.toks[i].pos.Line {
		last++
	}
	if rest := lines[n][min(f.toks[last].end().Col-1, len(lines[n])):]; strings.HasPrefix(strings.TrimSpace(rest), "//") {
		beside = " " + strings.TrimSpace(rest)
	}
	from := n
	for from > 0 && strings.HasPrefix(strings.TrimSpace(lines[from-1]), "//") {
		from--
	}
	for _, l := range lines[from:n] {
		above += strings.TrimSpace(l) + "\n"
	}
	return above, beside
}

// words says what P's own words mean, for those that don't speak for themselves.
var words = map[string]string{
	builtinSizeof: "sizeof(c): how many elements a seq, set or map has",
	builtinKeys:   "keys(m): the keys of a map, as a seq",
	builtinValues: "values(m): the values of a map, as a seq",
	builtinChoose: "choose(n): any int from 0 to n-1; choose(c): any element of c, or key of a map; choose(): true or false",
	builtinFormat: `format("{0} ... {1}", a, b): a string with the values in it`,
	haltEvent:     "halt: the event that stops the machine it is sent to, or that raises it",
	"default":     "default(T): the value a variable of type T starts with",
	"announce":    "announce e, x: tell the specs of an event without sending it",
	"defer":       "defer e: leave e in the inbox until a state that handles it",
	"ignore":      "ignore e: drop e when it arrives",
	"hot":         "hot: a run may not end, or stay forever, in this state",
	"cold":        "cold: a state that isn't hot, or in a scenario one that satisfies it",
	"observes":    "observes: the events this spec sees when they are sent or announced",
	"receives":    "receives: the events that may be sent to this machine",
	"sent":        "sent e: e was sent, received or not",
	"inflight":    "inflight e: e was sent and not received yet",
	"targets":     "e targets m: e was sent to m",
	"started":     "started m: the entry of m's start state has run",
	"waiting":     "waiting m: m is in a receive; waiting m for eX: in one that takes eX",
	"before":      "e before f: e is in flight, and was sent before f, in flight too; e before m: before all that m sends from now on",
	"pure":        "pure: a function without side effects, for proofs and code; without a body, any function of that type",
	"measure":     "measure n for S: (numbers) by (e: event) :: picks: every step lowers the numbers until spec S is in a cold state, or leaves a message that does",
	"axiom":       "axiom: taken as true without a proof",
	"prove":       "prove goals using premises except others: prove each goal for every step, taking the premises as true",
	loopVisited:   "visited: what the foreach has gone through so far",
	loopOld:       "old(x): x as the foreach began",
}

// ---- outline and tests ----

// Outline is what file declares.
func (a *Analysis) Outline(name string) []*Symbol {
	f := a.files[name]
	var out []*Symbol
	for _, s := range a.top {
		if s.File == name {
			out = append(out, f.whole(s))
		}
	}
	return out
}

// whole is s with its end, and its children's, past the sign that ends it.
func (f *file) whole(s *Symbol) *Symbol {
	c := *s
	c.Children = nil
	for _, k := range s.Children {
		c.Children = append(c.Children, f.whole(k))
	}
	if s.End != s.NameEnd || s.Kind == KindElement {
		return &c
	}
	end := ";"
	if s.Kind == KindEnum || s.Kind == KindLemma {
		end = "}"
	}
	c.End = f.toks[f.next(f.after(s.Pos), end)].end()
	return &c
}

// Test is a test that can be run by its name.
type Test struct {
	Pos
	Name string
}

// Tests are the program's tests, or the machine Main when it declares none and runs that.
func (a *Analysis) Tests() []Test {
	var out []Test
	for _, t := range a.prog.Tests {
		out = append(out, Test{t.Pos, t.Name})
	}
	if t := a.prog.dflt; t != nil {
		out = append(out, Test{a.prog.MachineByID[t.Main].Pos, t.Name})
	}
	return out
}
