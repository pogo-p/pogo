package p

import (
	"cmp"
	"errors"
	"slices"
	"sort"
)

// Problem is an error or a warning in a program, for an editor to mark from its Pos up to End.
type Problem struct {
	Pos
	End     Pos
	Msg     string
	Warning bool
}

// Analysis is what is known of a program that may be unfinished.
type Analysis struct {
	Problems []Problem // by place
	files    map[string]*file
	declared
}

type file struct {
	Source
	toks   []token
	starts []int // where each line begins in Text
}

func newFile(s Source) *file {
	f := &file{Source: s, toks: lex(s.Name, s.Text, func(*Error) {}), starts: []int{0}}
	for i, c := range []byte(s.Text) {
		if c == '\n' {
			f.starts = append(f.starts, i+1)
		}
	}
	return f
}

// Analyze is Parse for an editor. It finds every error it can rather than the first, and knows the rest of the program
// in spite of them. Without errors it is what Parse says, warnings included.
func Analyze(srcs ...Source) *Analysis {
	a := &Analysis{files: filesOf(srcs)}
	prog, err := Parse(srcs...)
	if err == nil {
		for _, w := range prog.Warnings {
			msg := w.Msg
			if w.Hint != "" {
				msg += "; " + w.Hint
			}
			a.add(w.Pos, msg, true)
		}
	} else {
		var errs []*Error
		prog, errs = tolerate(srcs)
		for _, e := range errs {
			a.add(e.Pos, e.Msg, false)
		}
	}
	slices.SortStableFunc(a.Problems, func(x, y Problem) int { return x.compare(y.Pos) })
	a.declared = index(prog)
	return a
}

func filesOf(srcs []Source) map[string]*file {
	out := map[string]*file{}
	for _, s := range srcs {
		out[s.Name] = newFile(s)
	}
	return out
}

// compare orders places by file, line and column.
func (p Pos) compare(o Pos) int {
	return cmp.Or(cmp.Compare(p.File, o.File), cmp.Compare(p.Line, o.Line), cmp.Compare(p.Col, o.Col))
}

func (a *Analysis) add(pos Pos, msg string, warning bool) {
	end := pos
	end.Col++
	if f := a.files[pos.File]; f != nil {
		if i := f.at(pos); i >= 0 {
			if f.text(i) == "." { // about the field after it
				i = min(i+1, len(f.toks)-1)
			}
			end = f.toks[i].end()
		}
	}
	a.Problems = append(a.Problems, Problem{pos, end, msg, warning})
}

func (t token) end() Pos {
	t.pos.Col += t.n
	return t.pos
}

// at is the index of the token that pos is in, or right after if no other begins there; -1 for none.
func (f *file) at(pos Pos) int {
	i := f.after(pos) - 1
	if i < 0 || f.toks[i].pos.Line != pos.Line {
		return -1
	}
	if end := f.toks[i].end(); pos.Col > end.Col {
		return -1
	}
	return i
}

// after is the index of the first token that begins after pos.
func (f *file) after(pos Pos) int {
	return sort.Search(len(f.toks), func(i int) bool {
		t := f.toks[i].pos
		return t.Line > pos.Line || t.Line == pos.Line && t.Col > pos.Col
	})
}

// tolerate parses and checks srcs past their errors. The program is as complete as they let it be, and can't run.
func tolerate(srcs []Source) (*Program, []*Error) {
	prog := newProgram()
	tol := &tolerance{bad: map[Node]bool{}, wants: map[Pos]*TupleType{}}
	prog.tol = tol
	for _, s := range srcs {
		_ = parse(s.Name, s.Text, prog)
	}
	for _, c := range prog.clashes {
		if e, ok := errors.AsType[*Error](c); ok {
			tol.syntax = true
			tol.add(e)
		}
	}
	read := len(tol.errs)
	_ = prog.resolve()
	_ = prog.typecheck()
	if tol.syntax {
		return prog, tol.errs[:read]
	}
	return prog, tol.errs
}
