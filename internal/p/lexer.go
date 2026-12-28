// Package p parses and runs programs in the P language (https://p-org.github.io/P/) without .NET or Java:
// the checker interprets the parsed program directly.
package p

import (
	"fmt"
	"strconv"
	"strings"
	"unicode"
)

type tokKind int

const (
	tEOF tokKind = iota
	tIdent
	tInt
	tFloat
	tString
	tPunct // operators and punctuation; text holds the exact symbol
)

type Pos struct {
	File      string
	Line, Col int
}

func (p Pos) String() string { return fmt.Sprintf("%s:%d:%d", p.File, p.Line, p.Col) }

type token struct {
	kind tokKind
	text string
	pos  Pos
	n    int // its length in the source, in bytes: no token spans lines
}

// Error is a syntax, type or runtime error at a position in a .p file.
type Error struct {
	Pos      Pos
	Msg      string
	Internal bool   // pogo's own mistake, not the program's
	code     string // see excerpt; Shown adds it, not Error
}

func (e *Error) Error() string {
	if e.Pos.Line == 0 { // not at a place in the source
		return e.Msg
	}
	return e.Pos.String() + ": " + e.Msg
}

// catch, deferred, turns a panicked *Error into *err; other panics go on.
func catch(err *error) {
	if r := recover(); r != nil {
		e, ok := r.(*Error)
		if !ok {
			panic(r)
		}
		*err = e
	}
}

func errAt(p Pos, format string, args ...any) *Error {
	return &Error{Pos: p, Msg: fmt.Sprintf(format, args...)}
}

func internalAt(p Pos, format string, args ...any) *Error {
	return &Error{Pos: p, Msg: "internal error: " + fmt.Sprintf(format, args...), Internal: true}
}

// puncts, longest first so "==" wins over "=".
var puncts = []string{
	"<==>", "==>", "::", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=", "$$",
	"{", "}", "(", ")", "[", "]", ";", ",", ".", ":", "=", "<", ">", "+", "-", "*", "/", "%", "!", "$",
}

// lex splits src into tokens. An error goes to fail; when that returns, what it is about is skipped.
func lex(file, src string, fail func(*Error)) []token {
	src = strings.TrimPrefix(src, "\ufeff") // the byte order mark some editors write
	toks := make([]token, 0, len(src)/3)
	line, col := 1, 1
	i := 0
	adv := func(n int) {
		for k := 0; k < n; k++ {
			if src[i] == '\n' {
				line++
				col = 1
			} else {
				col++
			}
			i++
		}
	}
	for i < len(src) {
		c := src[i]
		switch {
		case c == '\n' || c == ' ' || c == '\t' || c == '\r':
			adv(1)
			continue
		case strings.HasPrefix(src[i:], "//"):
			for i < len(src) && src[i] != '\n' {
				adv(1)
			}
			continue
		case strings.HasPrefix(src[i:], "/*"):
			start := Pos{file, line, col}
			end := strings.Index(src[i+2:], "*/")
			if end < 0 {
				fail(errAt(start, "unterminated comment"))
				end = len(src) - i - 4
			}
			adv(end + 4)
			continue
		}
		pos := Pos{file, line, col}
		switch {
		case c == '_' || unicode.IsLetter(rune(c)):
			j := i
			for j < len(src) && (src[j] == '_' || unicode.IsLetter(rune(src[j])) || unicode.IsDigit(rune(src[j]))) {
				j++
			}
			toks = append(toks, token{tIdent, src[i:j], pos, j - i})
			adv(j - i)
		case c == '.' && i+1 < len(src) && unicode.IsDigit(rune(src[i+1])) && !afterValue(toks):
			j := i + 1 // a float like .5
			for j < len(src) && unicode.IsDigit(rune(src[j])) {
				j++
			}
			toks = append(toks, token{tFloat, "0" + src[i:j], pos, j - i})
			adv(j - i)
		case unicode.IsDigit(rune(c)):
			j := i
			for j < len(src) && unicode.IsDigit(rune(src[j])) {
				j++
			}
			kind := tInt
			afterDot := len(toks) > 0 && toks[len(toks)-1].text == "." // t.0.1 is two tuple indexes
			if !afterDot && j+1 < len(src) && src[j] == '.' && unicode.IsDigit(rune(src[j+1])) {
				kind = tFloat
				j++
				for j < len(src) && unicode.IsDigit(rune(src[j])) {
					j++
				}
			}
			toks = append(toks, token{kind, src[i:j], pos, j - i})
			adv(j - i)
		case c == '"':
			var b strings.Builder
			rest := src[i+1:]
			quote := 1 // the closing one's length
			for {
				if rest == "" || rest[0] == '\n' {
					fail(errAt(pos, "unterminated string"))
					quote = 0
					break
				}
				if rest[0] == '"' {
					break
				}
				r, _, tail, err := strconv.UnquoteChar(rest, '"')
				if err != nil {
					fail(errAt(pos, "bad escape in string"))
					tail = rest[1:]
				}
				b.WriteRune(r)
				rest = tail
			}
			n := len(src) - i - len(rest) + quote
			toks = append(toks, token{tString, b.String(), pos, n})
			adv(n)
		default:
			matched := false
			for _, p := range puncts {
				if strings.HasPrefix(src[i:], p) {
					toks = append(toks, token{tPunct, p, pos, len(p)})
					adv(len(p))
					matched = true
					break
				}
			}
			if !matched {
				fail(errAt(pos, "unexpected character %q", c))
				adv(1)
			}
		}
	}
	return append(toks, token{kind: tEOF, pos: Pos{file, line, col}})
}

// afterValue: the previous token ends a value, so a following "." is field or tuple access, not a float.
func afterValue(toks []token) bool {
	if len(toks) == 0 {
		return false
	}
	t := toks[len(toks)-1]
	return t.kind == tIdent || t.kind == tInt || t.kind == tFloat || t.kind == tString || t.text == ")" || t.text == "]"
}
