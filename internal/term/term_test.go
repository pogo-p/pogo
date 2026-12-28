package term

import (
	"fmt"
	"strings"
	"testing"
)

const hostile = "a\x1b[2Jb\nc\x07\td\u009b"

func TestPrintable(t *testing.T) {
	const want = "a?[2Jb\nc?\td?"
	if got := Printable(hostile); got != want {
		t.Errorf("got %q", got)
	}
	var b strings.Builder
	if n, err := fmt.Fprint(Writer(&b), hostile); b.String() != want || n != len(hostile) || err != nil {
		t.Errorf("wrote %q: %d %v", b.String(), n, err)
	}
}

func TestLine(t *testing.T) {
	if got := Line(hostile); got != "a?[2Jb?c??d?" {
		t.Errorf("got %q", got)
	}
}
