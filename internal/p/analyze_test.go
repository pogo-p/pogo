package p

import (
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"
)

// corpus is every program of the examples and testdata/pogo that parses: the files of a directory, or below one with a
// .pproj, or a file alone.
func corpus(t *testing.T) map[string][]Source {
	t.Helper()
	dirs, out := map[string][]Source{}, map[string][]Source{}
	for _, root := range []string{filepath.FromSlash("../../examples"), filepath.FromSlash("../../testdata/pogo")} {
		err := filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
			if err != nil || filepath.Ext(path) != ".p" || strings.HasPrefix(d.Name(), ".") {
				return err
			}
			dir := filepath.Dir(path)
			for up := dir; up != root; up = filepath.Dir(up) {
				if ps, _ := filepath.Glob(filepath.Join(up, "*.pproj")); len(ps) > 0 {
					dir = up
				}
			}
			text, err := os.ReadFile(path) //nolint:gosec // the repo's own programs
			dirs[dir] = append(dirs[dir], Source{path, string(text)})
			return err
		})
		if err != nil {
			t.Fatal(err)
		}
	}
	for dir, srcs := range dirs {
		if _, err := Parse(srcs...); err == nil {
			out[dir] = srcs
		} else {
			for _, s := range srcs {
				if _, err := Parse(s); err == nil {
					out[s.Name] = []Source{s}
				}
			}
		}
	}
	return out
}

// TestAnalyzeFindsWhatParseDoes breaks programs at random: an analysis finds the error Parse stops at, and none in a
// program without.
func TestAnalyzeFindsWhatParseDoes(t *testing.T) {
	progs := corpus(t)
	if len(progs) < 20 {
		t.Fatalf("only %d programs", len(progs))
	}
	tries := 60
	if testing.Short() {
		tries = 10
	}
	seed, _ := strconv.ParseUint(os.Getenv("POGO_BREAK_SEED"), 10, 64) // another one breaks them in other places
	r := rand.New(rand.NewPCG(seed, 0))                                //nolint:gosec // breaks programs, keeps no secret
	words := []string{";", "}", "{", ")", "(", ",", ":", "=", "==>", ".", "machine", "state", "on", "event", "x", "1", "\"", "/*", "goto", "invariant", "é", "this", "in", "["}
	for _, dir := range slices.Sorted(maps.Keys(progs)) {
		srcs := progs[dir]
		for try := range tries {
			broken := slices.Clone(srcs)
			for range min(try, 1+r.IntN(3)) {
				i := r.IntN(len(broken))
				toks := lex("", broken[i].Text, func(*Error) {})
				tk := toks[r.IntN(len(toks))]
				at := offset(broken[i].Text, tk.pos)
				text := broken[i].Text
				switch r.IntN(4) {
				case 0: // a word less
					text = text[:at] + text[at+tk.n:]
				case 1: // another word
					text = text[:at] + words[r.IntN(len(words))] + text[at+tk.n:]
				case 2: // a word more
					text = text[:at] + words[r.IntN(len(words))] + " " + text[at:]
				case 3: // another word of the program, so that names and types go wrong
					o := toks[r.IntN(len(toks))]
					from := offset(text, o.pos)
					text = text[:at] + text[from:from+o.n] + text[at+tk.n:]
				}
				broken[i].Text = text
			}
			agrees(t, fmt.Sprintf("%s, try %d", dir, try), broken)
		}
	}
}

func offset(text string, pos Pos) int {
	at := 0
	for range pos.Line - 1 {
		at += strings.IndexByte(text[at:], '\n') + 1
	}
	return at + pos.Col - 1
}

func agrees(t *testing.T, name string, srcs []Source) {
	t.Helper()
	defer func() {
		if r := recover(); r != nil {
			t.Errorf("%s: panic: %v\n%s", name, r, srcs[0].Text)
			panic(r)
		}
	}()
	_, err := Parse(srcs...)
	_, errs := tolerate(srcs)
	if err == nil && len(errs) > 0 {
		t.Errorf("%s: Parse finds no error, an analysis %v", name, errs[0])
	}
	for _, e := range joined(err) {
		want, ok := errors.AsType[*Error](e)
		if ok && !slices.ContainsFunc(errs, func(g *Error) bool { return g.Pos == want.Pos && g.Msg == want.Msg }) {
			var got []string
			for _, g := range errs {
				got = append(got, g.Error())
			}
			t.Errorf("%s: Parse says\n  %v\nan analysis\n  %s", name, want, strings.Join(got, "\n  "))
		}
	}
}

// TestProblems: each error of a program with many is marked where it is.
func TestProblems(t *testing.T) {
	src := `event eGo: int;
machine M {
  var x: int;
  var y: Nope;
  start state S {
    entry {
      x = tru;
      y = 1;
      send this, eGo;
      if (x) { goto T; }
      x = this.z;
      raise eGo, "a";
    }
    on eGone do { x = 2; }
  }
}
invariant a: forall (m: M) :: m.w == 0 && m is T;
invariant b: forall (m: M) :: m is S && m.y == m.x;
test t [main=N]: { M };
spec W observes eGo, eLost { start state S { on eGo, eAway do {} } }
fun out(x: int) return (r: Lost);
  ensures r == 1;
`
	var got []string
	f := newFile(Source{"a.p", src})
	for _, x := range Analyze(f.Source).Problems {
		got = append(got, fmt.Sprintf("%d %s: %s", x.Line, f.source(x.Pos, x.End), x.Msg))
	}
	want := []string{"4 Nope: unknown type Nope", "7 tru: unknown name tru", "9 eGo: missing payload of type int",
		"10 x: type mismatch: got int, want bool", "10 T: unknown state T in machine M",
		"11 .z: M has no fields: .z needs a named tuple", "12 \"a\": type mismatch: got string, want int",
		"14 eGone: unknown event eGone", "17 .w: M has no variable w", "19 t: test t: unknown main machine N",
		"20 eLost: unknown event eLost", "20 eAway: unknown event eAway", "21 Lost: unknown type Lost"}
	if !slices.Equal(got, want) {
		t.Errorf("got\n%s\nwant\n%s", strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
	// what follows from a syntax error isn't said
	got = nil
	for _, x := range Analyze(Source{"a.p", strings.Replace(src, "event eGo: int", "event eGo: ;\nvar", 1)}).Problems {
		got = append(got, x.Msg)
	}
	if len(got) != 2 || !strings.HasPrefix(got[0], "expected a name") {
		t.Errorf("%q", got)
	}
	// a spec with a measure may go to a state that isn't there yet
	hot := `event eA; measure w for W: (0); spec W observes eA { start hot state S { on eA do { goto T; } } }`
	if ps := Analyze(Source{"a.p", hot}).Problems; len(ps) != 1 || ps[0].Msg != "unknown state T in machine W" {
		t.Errorf("%+v", ps)
	}
}
