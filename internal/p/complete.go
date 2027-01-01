package p

import (
	"maps"
	"slices"
	"strings"
)

// Completion is a word that may go where the cursor is.
type Completion struct {
	Label  string
	Kind   Kind
	Detail string // how it is declared, on one line; "" for a word of P's own
}

// cursorName stands in for the word being typed, so that the code around it parses.
const cursorName = "pogoCursor"

// Complete lists what may go at a place in srcs, for the editor to pick from by what is already typed there.
func Complete(at Pos, srcs ...Source) []Completion {
	srcs = slices.Clone(srcs)
	n := slices.IndexFunc(srcs, func(s Source) bool { return s.Name == at.File })
	if n < 0 {
		return nil
	}
	f := newFile(srcs[n])
	insert := cursorName
	last := f.wordStart(at) - 1
	if open := f.open(last); open >= 0 && f.text(open+2) == "=" && f.text(last) == "," {
		insert += " = 0"
	}
	cut := f.offset(at)
	srcs[n].Text = f.Text[:cut] + insert + f.Text[cut:]

	prog, _ := tolerate(srcs)
	c := &completer{a: &Analysis{files: filesOf(srcs), declared: index(prog)}, seen: map[string]bool{}}
	c.f = c.a.files[at.File]
	c.i = c.f.at(at)
	if c.i < 0 || c.f.toks[c.i].kind != tIdent || !strings.Contains(c.f.toks[c.i].text, cursorName) {
		return nil // in a comment, a string or a number
	}
	c.complete()
	return c.out
}

// wordStart is the index of the token that a word typed at pos is, or will be.
func (f *file) wordStart(pos Pos) int {
	if i := f.name(pos); i >= 0 {
		return i
	}
	i := f.after(pos)
	if i > 0 && f.toks[i-1].pos == pos {
		return i - 1
	}
	return i
}

// open is the index of the ( that token i is in; -1 for none in its statement.
func (f *file) open(i int) int {
	for depth := 0; i >= 0; i-- {
		switch f.text(i) {
		case ")":
			depth++
		case "(":
			if depth--; depth < 0 {
				return i
			}
		case ";", "{", "}":
			return -1
		}
	}
	return -1
}

type completer struct {
	a    *Analysis
	f    *file
	i    int // the token at the cursor
	out  []Completion
	seen map[string]bool
}

func (c *completer) words(ws ...string) {
	for _, w := range ws {
		if !c.seen[w] {
			c.seen[w] = true
			c.out = append(c.out, Completion{Label: w, Kind: KindKeyword})
		}
	}
}

func (c *completer) symbols(ss ...*Symbol) {
	for _, s := range ss {
		if s == nil || c.seen[s.Name] || strings.Contains(s.Name, cursorName) {
			continue
		}
		c.seen[s.Name] = true
		f := c.a.files[s.File]
		line, _, _ := strings.Cut(c.a.declaration(f, f.at(s.Pos), s), "\n")
		c.out = append(c.out, Completion{s.Name, s.Kind, line})
	}
}

func (c *completer) top(kinds ...Kind) {
	for _, s := range c.a.top {
		if slices.Contains(kinds, s.Kind) {
			c.symbols(s)
		}
	}
}

func (c *completer) members(m *MachineDecl, kinds ...Kind) {
	for _, s := range c.a.members(m) {
		if slices.Contains(kinds, s.Kind) {
			c.symbols(s)
		}
	}
}

func (c *completer) elements() {
	for _, s := range c.a.top {
		if s.Kind == KindEnum {
			c.symbols(s.Children...)
		}
	}
}

func (c *completer) complete() {
	a, f, i := c.a, c.f, c.i
	pos := f.toks[i].pos
	m := a.machineAt(pos)
	prev := f.text(i - 1)
	switch prev {
	case ".":
		c.dot(m != nil)
		return
	case "is":
		c.top(KindMachine, KindSpec, KindEvent)
		for _, m := range a.prog.Machines {
			c.members(m, KindState)
		}
		return
	}
	if at := f.spot(i); at != nil {
		c.members(m, at.member...)
		c.top(at.top...)
		c.words(at.words...)
		return
	}
	if c.fields(prev) {
		return
	}
	switch prev {
	case "", "{", "}", ";", "else":
		c.start(m, pos)
		return
	}
	if t := f.toks[i-1]; prev == ")" || prev == "]" || t.kind == tInt || t.kind == tIdent && !beforeOperand[prev] {
		c.words("in", "is", "as", "to", "targets", "before")
		if f.text(f.begin(i)) == "measure" {
			c.words("for", "by")
		}
		if prev != ")" { // which may end an if's condition
			return
		}
		c.start(m, pos)
	}
	c.operands(m, pos)
}

// beforeOperand are the words a value may follow.
var beforeOperand = wordSet(`return assert assume print send announce raise in to as if while invariant axiom requires
	ensures inflight sent targets started waiting before foreach condition compose union module`)

// dot completes after a dot.
func (c *completer) dot(code bool) {
	dot := c.f.toks[c.i-1].pos
	if e := c.a.fields[dot]; e != nil {
		if t := c.a.prog.tys[e.X]; t != nil && t.kind == kPerm && code && !c.inProof() {
			return // code can't read another machine's variables
		}
	}
	c.symbols(c.a.fieldsAt(dot)...)
}

// proofWords begin what only a proof reads.
var proofWords = wordSet("assert assume invariant measure axiom init pure requires ensures")

// inProof says that the cursor is in what only a proof reads, a loop's invariant too.
func (c *completer) inProof() bool {
	begin := c.f.begin(c.i)
	return proofWords[c.f.text(begin)] || c.f.text(begin) == "foreach" &&
		slices.ContainsFunc(c.f.toks[begin:c.i], func(t token) bool { return t.kind == tIdent && t.text == "invariant" })
}

// begin is the index of the first token of the statement or declaration that token i is in.
func (f *file) begin(i int) int {
	for ; i > 0; i-- {
		switch f.text(i - 1) {
		case ";", "{", "}":
			return i
		}
	}
	return i
}

// fields completes the names in a named tuple, where its type is known.
func (c *completer) fields(prev string) bool {
	open := c.f.open(c.i - 1)
	if open < 0 || prev != "(" && prev != "," {
		return false
	}
	wants := c.a.prog.tol.wants
	t := wants[c.f.toks[open].pos]
	if t == nil && prev == "(" {
		t = wants[c.f.toks[c.i].pos]
	}
	if t == nil {
		return false
	}
	for j := open + 1; j < c.i; j++ {
		if c.f.text(j+1) == "=" {
			c.seen[c.f.text(j)] = true // given already
		}
	}
	c.symbols(c.a.fieldsOf(t)...)
	return prev == ","
}

// start completes at the start of a declaration, a handler or a statement.
func (c *completer) start(m *MachineDecl, pos Pos) {
	switch {
	case len(c.a.funsAt(pos)) > 0:
		c.words(wordsAt(inBody)...)
		c.words("else", "new", "case")
		c.operands(m, pos)
	case m == nil && c.f.before(c.i) == "{" && c.f.text(c.f.begin(c.i-1)) == "Proof":
		c.words("prove")
	case m == nil:
		c.seen["init"] = true // half of init-condition
		c.words(slices.Sorted(maps.Keys(declarations))...)
		c.words("init-condition", "prove")
		c.moduleParts()
	case c.a.stateAt(m, pos) != nil:
		c.words(wordsAt(inState)...)
	default:
		c.words(wordsAt(inMachine)...)
		c.words("var")
	}
}

// moduleParts completes in a test's or a module's list of machines.
func (c *completer) moduleParts() {
	for j := c.i - 1; j >= 0 && c.f.text(j) != ";"; j-- {
		if w := c.f.text(j); w == "test" || w == "module" || w == "implementation" {
			c.top(KindMachine, KindSpec, KindModule)
			c.words("assert", "in", "union", "compose", "main")
			return
		}
	}
}

// bound completes the quantified variables and the pure function's parameters whose scope the cursor is in.
func (c *completer) bound() {
	depth, ended := 0, false // a comma or the next invariant ends the quantifiers before it, up to the ( around them
	for j, begin := c.i-1, c.f.begin(c.i); j > begin; j-- {
		switch w := c.f.text(j); {
		case w == ")" || w == "]":
			depth++
		case (w == "(" || w == "[") && depth > 0:
			depth--
		case w == "(" || w == "[":
			ended = false
		case depth == 0 && (w == "," || w == "invariant"):
			ended = true
		case depth == 1 && !ended && c.f.text(j+1) == ":": // in the list before the body that the cursor is in
			c.symbols(c.a.sites[c.f.toks[j].pos])
		}
	}
}

// operands completes a value.
func (c *completer) operands(m *MachineDecl, pos Pos) {
	proof := c.inProof()
	if proof {
		c.bound()
	}
	c.symbols(c.a.locals(pos)...)
	c.members(m, KindVariable, KindFunction)
	c.top(KindFunction, KindPure, KindParam)
	c.elements()
	c.top(KindEvent)
	c.words("true", "false", "null", "this", "new", "default", haltEvent)
	c.words(slices.Sorted(maps.Keys(builtins))...)
	if proof {
		c.words("forall", "exists", "inflight", "sent", "started", "waiting")
		c.top(KindSpec, KindMachine)
	}
	if m == nil {
		c.moduleParts()
	}
}
