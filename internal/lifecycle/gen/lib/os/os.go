// Package os is the files a read may hang on: pipes and stdin.
package os

import (
	"io"
	real "os"
	"syscall"
	"time"

	"github.com/pogo-p/pogo/internal/lifecycle/gen/lib/core"
	short "github.com/pogo-p/pogo/internal/lifecycle/gen/lib/io"
)

type File struct {
	done       chan struct{}
	from       *File         // a pipe's other end
	data       chan struct{} // written to a pipe, and not read yet
	put        func()        // writes that. nil for a file: others can't tell when one is written
	slow, over bool
}

var (
	Interrupt real.Signal = syscall.SIGINT
	Kill      real.Signal = syscall.SIGKILL
)

var Stdin = &File{done: make(chan struct{}), slow: true}

func Pipe() (r, w *File, err error) {
	w = &File{done: make(chan struct{}), data: make(chan struct{}, 1)}
	w.put = func() {
		select {
		case w.data <- struct{}{}:
		default:
		}
	}
	return &File{done: make(chan struct{}), from: w, slow: true}, w, nil
}

func (f *File) Read(b []byte) (int, error) {
	if !core.Owned(f) || !f.slow || core.Comes() {
		core.Fill(b, true)
		return core.Some[int](), core.Some[error]()
	}
	if f.from == nil {
		<-f.done
		return 0, io.EOF
	}
	select {
	case <-f.done:
	case <-f.from.done:
	case <-f.from.data:
		if core.Maybe() { // some is left
			f.from.put()
		}
		core.Fill(b, true)
		return core.Some[int](), nil
	}
	return 0, io.EOF
}

func (f *File) Close() error {
	if !core.Owned(f) {
		return core.Some[error]()
	}
	core.Yield(f)
	if !f.over && f.done != nil {
		f.over = true
		close(f.done)
	}
	return nil
}

func (f *File) Write([]byte) (int, error) {
	core.Returns()
	if f.put != nil {
		f.put()
	}
	return core.Some[int](), core.Some[error]()
}

func (f *File) WriteString(string) (int, error) {
	core.Returns()
	if f.put != nil {
		f.put()
	}
	return core.Some[int](), core.Some[error]()
}

func (f *File) SetReadDeadline(time.Time) error { return core.Some[error]() }
func (f *File) SetDeadline(time.Time) error     { return core.Some[error]() }
func (f *File) WriteTo(w io.Writer) (int64, error) {
	return short.Copy(w, struct{ io.Reader }{f})
}
func (f *File) ReadFrom(r io.Reader) (int64, error) {
	return short.Copy(struct{ io.Writer }{f}, r)
}
