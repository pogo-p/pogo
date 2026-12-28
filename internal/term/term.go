// Package term makes untrusted text safe to print on a terminal, or to write in a comment.
package term

import (
	"io"
	"strings"
	"unicode"
)

// Printable replaces control characters other than newline and tab, so text from a program or a solver can't move
// the cursor, retitle the window or run terminal escapes.
func Printable(s string) string {
	return strings.Map(func(r rune) rune {
		if r == '\n' || r == '\t' {
			return r
		}
		return visible(r)
	}, s)
}

// Line replaces every control character, newlines too, so text in a one-line comment can't end it.
func Line(s string) string { return strings.Map(visible, s) }

func visible(r rune) rune {
	if unicode.IsControl(r) {
		return '?'
	}
	return r
}

// Writer makes each write to w Printable. A write must hold whole characters, as fmt's and encoding/json's do.
func Writer(w io.Writer) io.Writer { return writer{w} }

type writer struct{ w io.Writer }

func (t writer) Write(b []byte) (int, error) {
	if _, err := io.WriteString(t.w, Printable(string(b))); err != nil {
		return 0, err
	}
	return len(b), nil
}
