package smt

import (
	"bufio"
	"errors"
	"fmt"
	"io"
	"maps"
	"strings"
)

// Sexp is one SMT-LIB s-expression: an atom (symbol, keyword, numeral or string literal, quotes kept) or a list.
type Sexp struct {
	Atom   string
	List   []Sexp
	IsList bool
}

func (s Sexp) String() string {
	if !s.IsList {
		return s.Atom
	}
	var b strings.Builder
	s.write(&b)
	return b.String()
}

func (s Sexp) write(b *strings.Builder) {
	if !s.IsList {
		b.WriteString(s.Atom)
		return
	}
	b.WriteByte('(')
	for i, e := range s.List {
		if i > 0 {
			b.WriteByte(' ')
		}
		e.write(b)
	}
	b.WriteByte(')')
}

// reader reads s-expressions one at a time; nesting uses an explicit stack, so depth is bounded by memory only.
type reader struct{ r *bufio.Reader }

func newReader(r io.Reader, size int) *reader { return &reader{bufio.NewReaderSize(r, size)} }

// next returns the next complete s-expression, io.EOF at a clean end of input.
func (rd *reader) next() (Sexp, error) {
	var stack [][]Sexp
	for {
		c, err := rd.skip()
		if err != nil {
			if errors.Is(err, io.EOF) && len(stack) > 0 {
				err = io.ErrUnexpectedEOF
			}
			return Sexp{}, err
		}
		var s Sexp
		switch c {
		case '(':
			stack = append(stack, []Sexp{})
			continue
		case ')':
			if len(stack) == 0 {
				return Sexp{}, errors.New("unbalanced )")
			}
			s = Sexp{List: stack[len(stack)-1], IsList: true}
			stack = stack[:len(stack)-1]
		default:
			if s.Atom, err = rd.atom(c); err != nil {
				return Sexp{}, err
			}
		}
		if len(stack) == 0 {
			return s, nil
		}
		stack[len(stack)-1] = append(stack[len(stack)-1], s)
	}
}

// skip passes whitespace and ; comments and returns the next byte.
func (rd *reader) skip() (byte, error) {
	for {
		c, err := rd.r.ReadByte()
		if err != nil {
			return 0, err
		}
		switch {
		case c == ';':
			if _, err := rd.r.ReadString('\n'); err != nil {
				return 0, err
			}
		case c > ' ':
			return c, nil
		}
	}
}

func (rd *reader) atom(first byte) (string, error) {
	var b strings.Builder
	b.WriteByte(first)
	switch first {
	case '"': // "" is an escaped quote
		for {
			s, err := rd.r.ReadString('"')
			b.WriteString(s)
			if err != nil {
				return "", fmt.Errorf("unterminated string: %w", unexpected(err))
			}
			if c, err := rd.r.ReadByte(); err != nil || c != '"' {
				if err == nil {
					_ = rd.r.UnreadByte()
				}
				return b.String(), nil
			}
			b.WriteByte('"')
		}
	case '|':
		s, err := rd.r.ReadString('|')
		if err != nil {
			return "", fmt.Errorf("unterminated |symbol|: %w", unexpected(err))
		}
		b.WriteString(s)
		return b.String(), nil
	}
	for {
		c, err := rd.r.ReadByte()
		if errors.Is(err, io.EOF) {
			return b.String(), nil
		}
		if err != nil {
			return "", err
		}
		if c <= ' ' || c == '(' || c == ')' || c == '"' || c == ';' || c == '|' {
			_ = rd.r.UnreadByte()
			return b.String(), nil
		}
		b.WriteByte(c)
	}
}

// unexpected turns the end of input inside a token into an error, not a clean end.
func unexpected(err error) error {
	if errors.Is(err, io.EOF) {
		return io.ErrUnexpectedEOF
	}
	return err
}

// Parse reads every s-expression in text, e.g. the commands of an .smt2 script.
func Parse(text string) ([]Sexp, error) {
	rd := newReader(strings.NewReader(text), min(len(text), 1<<16)) // every command sent is parsed: no bigger buffer
	var out []Sexp
	for {
		s, err := rd.next()
		if errors.Is(err, io.EOF) {
			return out, nil
		}
		if err != nil {
			return nil, err
		}
		out = append(out, s)
	}
}

// unlet expands let bindings, which solvers use in model values for repeated terms.
func unlet(s Sexp, env map[string]Sexp) Sexp {
	if !s.IsList {
		if v, ok := env[s.Atom]; ok {
			return v
		}
		return s
	}
	if len(s.List) == 3 && s.List[0].Atom == "let" && s.List[1].IsList {
		inner := map[string]Sexp{}
		maps.Copy(inner, env)
		for _, b := range s.List[1].List {
			if b.IsList && len(b.List) == 2 {
				inner[b.List[0].Atom] = unlet(b.List[1], env) // let binds in parallel
			}
		}
		return unlet(s.List[2], inner)
	}
	out := Sexp{IsList: true, List: make([]Sexp, len(s.List))}
	for i, e := range s.List {
		out.List[i] = unlet(e, env)
	}
	return out
}
