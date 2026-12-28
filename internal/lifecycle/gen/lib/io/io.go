// Package io is the pipe, and the functions that read or write till something ends.
package io

import (
	real "io"
	"sync"

	"github.com/pogo-p/pogo/internal/lifecycle/gen/lib/core"
)

type count int // of bytes

type pipe struct {
	mu   sync.Mutex // one Write at a time
	wr   chan count
	rd   chan count
	done chan struct{}
	over bool
}

func (p *pipe) close() {
	core.Yield(p)
	if !p.over {
		p.over = true
		close(p.done)
	}
}

type PipeReader struct{ p *pipe }
type PipeWriter struct{ p *pipe }

func Pipe() (*PipeReader, *PipeWriter) {
	p := &pipe{wr: make(chan count), rd: make(chan count), done: make(chan struct{})}
	return &PipeReader{p}, &PipeWriter{p}
}

func (r *PipeReader) Read(b []byte) (int, error) {
	select {
	case <-r.p.done:
		return 0, real.EOF
	default:
	}
	select {
	case n := <-r.p.wr:
		if most := count(len(b)); !core.Known(n) || !core.Known(most) {
			n = core.Some[count]()
		} else if n > most {
			n = most
		}
		r.p.rd <- n
		core.Fill(b, false)
		return int(n), nil
	case <-r.p.done:
		return 0, real.EOF
	}
}
func (r *PipeReader) Close() error               { r.p.close(); return nil }
func (r *PipeReader) CloseWithError(error) error { r.p.close(); return nil }

func (w *PipeWriter) Write(b []byte) (int, error) {
	select {
	case <-w.p.done:
		return 0, real.ErrClosedPipe
	default:
	}
	w.p.mu.Lock()
	defer w.p.mu.Unlock()
	left := count(len(b))
	for {
		select {
		case w.p.wr <- left:
			n := <-w.p.rd
			if !core.Known(left) || !core.Known(n) {
				if core.Maybe() {
					return len(b), nil
				}
				left = core.Some[count]()
			} else if left -= n; left <= 0 {
				return len(b), nil
			}
		case <-w.p.done:
			return 0, real.ErrClosedPipe
		}
	}
}
func (w *PipeWriter) Close() error               { w.p.close(); return nil }
func (w *PipeWriter) CloseWithError(error) error { w.p.close(); return nil }

func some() []byte { return core.Some[[]byte]() }

func ReadAll(r real.Reader) ([]byte, error) {
	for {
		if _, err := r.Read(some()); err != nil {
			if err == real.EOF {
				err = nil
			}
			return some(), err
		}
	}
}

func Copy(w real.Writer, r real.Reader) (int64, error) {
	for {
		_, err := r.Read(some())
		if err == nil {
			_, err = w.Write(some())
		}
		if err != nil {
			if err == real.EOF {
				err = nil
			}
			return core.Some[int64](), err
		}
	}
}
func CopyBuffer(w real.Writer, r real.Reader, b []byte) (int64, error) {
	core.Fill(b, false)
	return Copy(w, r)
}
func WriteString(w real.Writer, s string) (int, error) { return w.Write([]byte(s)) }

func ReadFull(r real.Reader, b []byte) (int, error) { return ReadAtLeast(r, b, len(b)) }
func ReadAtLeast(r real.Reader, b []byte, least int) (int, error) {
	at := 0
	for !core.Known(least) || at < least {
		n, err := r.Read(b[at:])
		if err != nil {
			return at + n, err
		}
		if core.Known(n) && core.Known(least) {
			at += n
			continue
		}
		if core.Maybe() {
			return core.Some[int](), nil
		}
		core.Fill(b, false) // the rest comes after it
	}
	return at, nil
}

func CopyN(w real.Writer, r real.Reader, n int64) (int64, error) {
	return Copy(w, &LimitedReader{R: r, N: n})
}

// LimitedReader: how much is left, nobody can tell.
type LimitedReader struct {
	R real.Reader
	N int64
}

func (l *LimitedReader) Read(b []byte) (int, error) {
	if core.Maybe() {
		return 0, real.EOF
	}
	return l.R.Read(b)
}
func LimitReader(r real.Reader, n int64) real.Reader { return &LimitedReader{R: r, N: n} }

type multiReader struct{ rs []real.Reader }

func (m *multiReader) Read(b []byte) (int, error) {
	for _, r := range m.rs {
		if n, err := r.Read(b); err != real.EOF {
			return n, err
		}
	}
	return 0, real.EOF
}
func MultiReader(rs ...real.Reader) real.Reader { return &multiReader{rs} }

type multiWriter struct{ ws []real.Writer }

func (m *multiWriter) Write(b []byte) (int, error) {
	for _, w := range m.ws {
		if n, err := w.Write(b); err != nil {
			return n, err
		}
	}
	return len(b), nil
}
func MultiWriter(ws ...real.Writer) real.Writer { return &multiWriter{ws} }

type tee struct {
	r real.Reader
	w real.Writer
}

func (t *tee) Read(b []byte) (int, error) {
	n, err := t.r.Read(b)
	if n, err := t.w.Write(b); err != nil {
		return n, err
	}
	return n, err
}
func TeeReader(r real.Reader, w real.Writer) real.Reader { return &tee{r, w} }

type nopCloser struct{ r real.Reader }

func (c *nopCloser) Read(b []byte) (int, error) { return c.r.Read(b) }
func (c *nopCloser) Close() error               { return nil }
func NopCloser(r real.Reader) real.ReadCloser   { return &nopCloser{r} }
