// Package fmt is Errorf and the functions that read; the others only print.
package fmt

import (
	"io"
	"os"

	"github.com/pogo-p/pogo/internal/lifecycle/gen/lib/core"
	"github.com/pogo-p/pogo/internal/lifecycle/gen/lib/errors"
	short "github.com/pogo-p/pogo/internal/lifecycle/gen/lib/io"
)

func Errorf(format string, a ...any) error { return errors.New("") }

// Wrapf is Errorf with a %w: it wraps the errors that have one.
func Wrapf(format string, a ...any) error {
	var in []error
	for i, x := range a {
		if core.Wraps(format, i) {
			if e, ok := x.(error); ok {
				in = append(in, e)
			}
		}
	}
	switch len(in) {
	case 0:
		return errors.New("")
	case 1:
		return &errors.Wrap{In: in[0]}
	}
	return errors.Join(in...)
}

// scan reads till there is enough for what a points to, which nobody can tell.
func scan(r io.Reader, a []any) (int, error) {
	core.Fill(a, true)
	return short.ReadAtLeast(r, core.Some[[]byte](), core.Some[int]())
}

func Fscan(r io.Reader, a ...any) (int, error)            { return scan(r, a) }
func Fscanln(r io.Reader, a ...any) (int, error)          { return scan(r, a) }
func Fscanf(r io.Reader, _ string, a ...any) (int, error) { return scan(r, a) }
func Scan(a ...any) (int, error)                          { return scan(os.Stdin, a) }
func Scanln(a ...any) (int, error)                        { return scan(os.Stdin, a) }
func Scanf(_ string, a ...any) (int, error)               { return scan(os.Stdin, a) }
