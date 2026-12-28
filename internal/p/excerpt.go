package p

import (
	"errors"
	"fmt"
	"strings"
)

// excerpt is, on lines of their own, the line of code at pos and a mark under its column; "" when srcs don't have the
// line, or it is blank.
func excerpt(srcs []Source, pos Pos) string {
	for _, s := range srcs {
		if s.Name != pos.File {
			continue
		}
		lines := strings.Split(s.Text, "\n")
		if pos.Line < 1 || pos.Line > len(lines) || strings.TrimSpace(lines[pos.Line-1]) == "" {
			return ""
		}
		line := lines[pos.Line-1]
		before := strings.Map(func(r rune) rune { // tabs stay, so the mark lines up however wide they are
			if r == '\t' {
				return r
			}
			return ' '
		}, line[:min(pos.Col-1, len(line))])
		return fmt.Sprintf("\n%5d | %s\n%5s | %s^", pos.Line, strings.TrimRight(line, " \t\r"), "", before)
	}
	return ""
}

// withCode gives each *Error in err, which may be joined ones, its line of code from srcs.
func withCode(srcs []Source, err error) error {
	for _, e := range joined(err) {
		if at, ok := errors.AsType[*Error](e); ok {
			at.code = excerpt(srcs, at.Pos)
		}
	}
	return err
}

// Shown is err's message for a person to read: under each error in it, the line of code it is about.
func Shown(err error) string {
	var out []string
	for _, e := range joined(err) {
		s := e.Error()
		if at, ok := errors.AsType[*Error](e); ok {
			s += at.code
		}
		out = append(out, s)
	}
	return strings.Join(out, "\n")
}

// Shown is w for a person to read, with its line of code under it.
func (prog *Program) Shown(w Warning) string { return w.String() + excerpt(prog.srcs, w.Pos) }

// joined is the errors that errors.Join put in err, or err alone.
func joined(err error) []error {
	if js, ok := err.(interface{ Unwrap() []error }); ok { //nolint:errorlint // only a join itself, not one that is wrapped
		return js.Unwrap()
	}
	if err == nil {
		return nil
	}
	return []error{err}
}
