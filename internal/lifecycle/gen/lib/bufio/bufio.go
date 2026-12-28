// Package bufio reads and writes as what is under it does.
package bufio

import (
	"bufio"
	"io"

	"github.com/pogo-p/pogo/internal/lifecycle/gen/lib/core"
	short "github.com/pogo-p/pogo/internal/lifecycle/gen/lib/io"
)

func some() []byte { return core.Some[[]byte]() }

type Reader struct{ r io.Reader }

func NewReader(r io.Reader) *Reader            { return &Reader{r} }
func NewReaderSize(r io.Reader, _ int) *Reader { return &Reader{r} }

// more reads until there is enough with what was read before, which nobody can tell.
func (r *Reader) more() error {
	for !core.Maybe() {
		if _, err := r.r.Read(some()); err != nil {
			return err
		}
	}
	return core.Some[error]()
}
func (r *Reader) Read(b []byte) (int, error)      { core.Fill(b, true); return core.Some[int](), r.more() }
func (r *Reader) ReadByte() (byte, error)         { return core.Some[byte](), r.more() }
func (r *Reader) ReadBytes(byte) ([]byte, error)  { return some(), r.more() }
func (r *Reader) ReadLine() ([]byte, bool, error) { return some(), core.Some[bool](), r.more() }
func (r *Reader) ReadRune() (rune, int, error)    { return core.Some[rune](), core.Some[int](), r.more() }
func (r *Reader) ReadSlice(byte) ([]byte, error)  { return some(), r.more() }
func (r *Reader) ReadString(byte) (string, error) { return core.Some[string](), r.more() }
func (r *Reader) Peek(int) ([]byte, error)        { return some(), r.more() }
func (r *Reader) Discard(int) (int, error)        { return core.Some[int](), r.more() }
func (r *Reader) Reset(from io.Reader)            { r.r = from }
func (r *Reader) WriteTo(w io.Writer) (int64, error) {
	return short.Copy(w, r.r)
}

type Scanner struct {
	r     Reader
	split bufio.SplitFunc
}

func NewScanner(r io.Reader) *Scanner      { return &Scanner{r: Reader{r}} }
func (s *Scanner) Split(f bufio.SplitFunc) { s.split = f }
func (s *Scanner) Scan() bool {
	if s.split != nil {
		s.split(some(), core.Some[bool]())
	}
	return s.r.more() == nil
}

type ReadWriter struct {
	*Reader
	*Writer
}

func NewReadWriter(r *Reader, w *Writer) *ReadWriter { return &ReadWriter{r, w} }

type Writer struct{ w io.Writer }

func NewWriter(w io.Writer) *Writer            { return &Writer{w} }
func NewWriterSize(w io.Writer, _ int) *Writer { return &Writer{w} }

func (w *Writer) Flush() error { _, err := w.w.Write(some()); return err }
func (w *Writer) may() error {
	if core.Maybe() {
		return nil
	}
	return w.Flush()
}
func (w *Writer) Write([]byte) (int, error)       { return core.Some[int](), w.may() }
func (w *Writer) WriteString(string) (int, error) { return core.Some[int](), w.may() }
func (w *Writer) WriteByte(byte) error            { return w.may() }
func (w *Writer) WriteRune(rune) (int, error)     { return core.Some[int](), w.may() }
func (w *Writer) Reset(to io.Writer)              { w.w = to }
func (w *Writer) ReadFrom(r io.Reader) (int64, error) {
	return short.Copy(w.w, r)
}
