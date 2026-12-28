// Package errors is the library's, short.
package errors

import "github.com/pogo-p/pogo/internal/lifecycle/gen/lib/core"

type plain struct{ _ int }

func (*plain) Error() string { return "" }

func New(string) error { return &plain{} }

// Wrap is fmt.Errorf with a %w.
type Wrap struct{ In error }

func (*Wrap) Error() string   { return "" }
func (w *Wrap) Unwrap() error { return w.In }

type joined struct{ in []error }

func (*joined) Error() string     { return "" }
func (j *joined) Unwrap() []error { return j.in }

func Join(errs ...error) error {
	j := &joined{}
	for _, e := range errs {
		if e != nil {
			j.in = append(j.in, e)
		}
	}
	if len(j.in) == 0 {
		return nil
	}
	return j
}

func Unwrap(err error) error {
	if core.Known(err) {
		if u, ok := err.(interface{ Unwrap() error }); ok {
			return u.Unwrap()
		}
	}
	return nil
}

func Is(err, target error) bool {
	for err != nil {
		if core.Forgotten(err) {
			return core.Like[bool](err)
		}
		if err == target {
			return true
		}
		if !core.Known(err) {
			return false
		}
		if e, ok := err.(interface{ Is(error) bool }); ok && e.Is(target) {
			return true
		}
		switch e := err.(type) {
		case interface{ Unwrap() error }:
			err = e.Unwrap()
		case interface{ Unwrap() []error }:
			for _, x := range e.Unwrap() {
				if Is(x, target) {
					return true
				}
			}
			return false
		default:
			return false
		}
	}
	return target == nil
}
