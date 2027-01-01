package p

import (
	"errors"
	"slices"
)

// tolerance is what an analysis adds to parsing and checking (see Analyze): an error is noted, what it is about left
// out, and the rest goes on. Without one, the first error ends the work.
type tolerance struct {
	errs   []*Error
	syntax bool // some of the program wasn't read, so what resolve and typecheck miss may be there
	bad    map[Node]bool
	wants  map[Pos]*TupleType // by where a value is: the named tuple type it is written for
}

// errHidden ends the check of what an error already noted is about; it is never shown.
var errHidden = &Error{Msg: "follows from another error"}

func (tol *tolerance) add(e *Error) {
	same := func(o *Error) bool { return o.Pos == e.Pos && o.Msg == e.Msg }
	if e != errHidden && !slices.ContainsFunc(tol.errs, same) {
		tol.errs = append(tol.errs, e)
	}
}

// note reports an error that needn't stop the work: it returns when analysing.
func (prog *Program) note(e *Error) {
	if prog.tol == nil {
		panic(e)
	}
	prog.tol.add(e)
}

// try runs f, which is about n, and says whether it came to its end. When analysing, an error in f marks n as bad.
func (prog *Program) try(n Node, f func()) bool {
	if prog.tol == nil {
		f()
		return true
	}
	e := caught(f)
	if e != nil {
		prog.tol.add(e)
		prog.tol.bad[n] = true
	}
	return e == nil
}

// caught is the error f panicked with, or nil.
func caught(f func()) *Error {
	var err error
	func() {
		defer catch(&err)
		f()
	}()
	e, _ := errors.AsType[*Error](err)
	return e
}

// isBad says that an error was noted about n.
func (prog *Program) isBad(n Node) bool { return prog.tol != nil && prog.tol.bad[n] }

// hide ends the check of code that names something bad or missing; in a program without errors it does nothing.
func (prog *Program) hide(missing bool) {
	if missing && prog.tol != nil {
		panic(errHidden)
	}
}

// ---- the parser's part ----

// nesting is how deep in a program something is written.
type nesting int

const (
	atTop nesting = iota
	inMachine
	inState
	inBody
	nowhere
)

var starters = func() map[string]nesting {
	m := map[string]nesting{}
	for l, words := range map[nesting]string{
		inMachine: "state start hot cold fun",
		inState:   "entry exit on defer ignore",
		inBody:    "var if while foreach break continue return assert assume print send announce raise goto receive",
	} {
		for w := range wordSet(words) {
			m[w] = l
		}
	}
	return m
}()

// wordsAt are the words that begin something at level l, sorted.
func wordsAt(l nesting) (out []string) {
	for w, at := range starters {
		if at == l {
			out = append(out, w)
		}
	}
	slices.Sort(out)
	return out
}

var declarations = wordSet(`type enum event fun machine spec scenario interface param module test implementation pure
	invariant measure axiom init Lemma Theorem Proof`)

// starts guesses the level of what begins at the next token, by its word at the start of a line.
func (ps *parser) starts() nesting {
	t := ps.peek()
	if t.kind != tIdent || ps.i > 0 && ps.toks[ps.i-1].pos.Line == t.pos.Line {
		return nowhere
	}
	if t.pos.Col == 1 && declarations[t.text] {
		return atTop
	}
	if l, ok := starters[t.text]; ok {
		return l
	}
	return nowhere
}

// items parses, with f, things at level l one after the other, up to and including the closing brace.
func (ps *parser) items(l nesting, f func()) {
	for !ps.accept("}") {
		if !ps.item(l, f) {
			return
		}
	}
}

// item parses one thing at level l with f. False says that no more follow, as a closing brace is missing: that is only
// known when analysing, where an error in f skips to the next thing.
func (ps *parser) item(l nesting, f func()) bool {
	if ps.prog.tol == nil {
		f()
		return true
	}
	at, noted := ps.i, ps.noted
	outer := ps.starts() < l
	depth := ps.depth
	err := caught(f)
	ps.depth = depth
	if err != nil {
		ps.noteSyntax(err)
	}
	switch {
	case ps.noted == noted:
		return true
	case outer: // read again by the list it belongs to
		ps.i = at
		return false
	case err != nil:
		ps.skip(l, at)
	}
	return ps.peek().kind != tEOF && ps.starts() >= l
}

// skip goes past what is left of a thing at level l that began at token at.
func (ps *parser) skip(l nesting, at int) {
	goesOn := func() bool { // the next word can't begin a thing at level l
		next := ps.peekAt(1).text
		return next == "else" || next == "invariant" && l == inBody
	}
	for depth := 0; ps.peek().kind != tEOF; ps.i++ {
		s := ps.starts()
		switch {
		case ps.i > at && (s == atTop || depth == 0 && s <= l):
			return
		case ps.is("{"):
			depth++
		case ps.is("}") && depth == 0:
			if l == atTop {
				ps.i++
			}
			return
		case ps.is("}"):
			if depth--; depth == 0 && !goesOn() {
				ps.i++
				return
			}
		case ps.is(";") && depth == 0 && !goesOn():
			ps.i++
			return
		}
	}
}

// noteSyntax notes a syntax error. It returns only when analysing: one a line is kept, as the next ones often follow from it, and none after a
// keyword used as a name, which may be that name misread.
func (ps *parser) noteSyntax(e *Error) {
	if ps.prog.tol == nil {
		panic(e)
	}
	ps.noted++
	ps.prog.tol.syntax = true
	if e.Pos.Line == ps.badLine || len(ps.prog.clashes) > ps.clashes {
		return
	}
	ps.badLine = e.Pos.Line
	ps.prog.tol.add(e)
}

// missing carries on as if the sign that e misses were there, when analysing: one that closes something, or a { at a
// line's end.
func (ps *parser) missing(sign string, e *Error) token {
	pos := ps.peek().pos
	sameLine := ps.i > 0 && ps.toks[ps.i-1].pos.Line == pos.Line
	if ps.prog.tol == nil || sign != ";" && sign != ")" && sign != "]" && (sign != "{" || sameLine) {
		panic(e)
	}
	ps.noteSyntax(e)
	if sign == ";" && sameLine {
		ps.skip(inBody, ps.i)
	}
	return token{pos: pos}
}
