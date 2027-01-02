// Package model is what pogo check, verify and lsp read: a program, or the parts that pogo gen split a model into, which get
// one verdict together.
package model

import (
	"cmp"
	"errors"
	"fmt"
	"io"
	"iter"
	"maps"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/pogo-p/pogo/internal/lifecycle/gen"
	"github.com/pogo-p/pogo/internal/p"
	"github.com/pogo-p/pogo/internal/pload"
)

// Part is a program to check on its own: all the files, or those of one part of a model that pogo gen split.
type Part struct {
	Name string // "" for no part
	Srcs []p.Source
	Prog *p.Program
	Test *p.TestDecl // the one to run, see Checks
	of   string      // all the parts of its model, as each part's mark lists them
}

// TestName is the test's, with the part it is of.
func (pt Part) TestName() string { return pt.named(pt.Test.Name) }

// ShortName is TestName without the parameters that have only one value.
func (pt Part) ShortName() string { return pt.named(cmp.Or(pt.Test.Short, pt.Test.Name)) }

func (pt Part) named(test string) string {
	if pt.Name == "" {
		return test
	}
	return pt.Name + "." + test
}

// Story tells a failing schedule by the Go lines, when pogo gen wrote the model.
func (pt Part) Story(b *p.Bug) gen.Story {
	for _, s := range pt.Srcs {
		if filepath.Base(s.Name) == gen.ModelFile && strings.HasPrefix(s.Text, gen.Generated) {
			return gen.StoryOf(s.Text, b.Msg, b.Trace)
		}
	}
	return gen.Story{}
}

// Checks are the tests of parts.
func Checks(parts []Part) iter.Seq2[Part, error] {
	return func(yield func(Part, error) bool) {
		for _, pt := range parts {
			for t, err := range pt.Prog.Checks() {
				if pt.Test = t; !yield(pt, err) {
					return
				}
			}
		}
	}
}

// provenInPart: nothing is left open in r but schedules resting on a guess, which the part's Possible checks, and rounds left out.
func provenInPart(r p.Result) bool {
	return r.Bug == nil && r.Exhaustive && r.Complete && r.Cut == 0 && !r.Reduced && r.Satisfied(p.PastLimits) == 0
}

var partMark = regexp.MustCompile(`(?m)^` + regexp.QuoteMeta(gen.PartMark) + ` (\S+) of (\S+)$`)

// Parts groups files by the directory of a part; one group when there is none.
func Parts(srcs []p.Source) ([]Part, error) {
	var out []Part
	at := map[string]int{}
	for _, s := range srcs {
		if filepath.Base(s.Name) != gen.ModelFile {
			continue
		}
		if m := partMark.FindStringSubmatch(s.Text); m != nil {
			at[filepath.Dir(s.Name)] = len(out)
			out = append(out, Part{Name: m[1], of: m[2]})
		}
	}
	if len(out) == 0 {
		return []Part{{Srcs: srcs}}, nil
	}
	for _, s := range srcs {
		i, ok := at[filepath.Dir(s.Name)]
		if !ok {
			return nil, fmt.Errorf("%s belongs to none of the parts beside it: keep it in another directory", s.Name)
		}
		out[i].Srcs = append(out[i].Srcs, s)
	}
	have := map[string]bool{}
	for _, pt := range out {
		if pt.of != out[0].of || have[pt.Name] {
			return nil, errors.New("the parts are of different models: run pogo gen")
		}
		have[pt.Name] = true
	}
	slices.SortStableFunc(out, func(a, b Part) int { // main's first
		return strings.Compare(strings.Replace(a.Name, gen.Main, "", 1), strings.Replace(b.Name, gen.Main, "", 1))
	})
	return out, nil
}

// Read reads files as one program, or as one for each part, and prints their warnings.
func Read(files []string, stderr io.Writer) ([]Part, error) {
	srcs, err := pload.Sources(files)
	if err != nil {
		return nil, err
	}
	parts, err := Parts(srcs)
	if err != nil {
		return nil, err
	}
	for i := range parts {
		pt := &parts[i]
		if pt.Prog, err = p.Parse(pt.Srcs...); err != nil {
			return nil, err
		}
		for _, w := range pt.Prog.Warnings {
			fmt.Fprintln(stderr, "pogo:", pt.Prog.Shown(w))
		}
	}
	return parts, nil
}

// Outcome is what a check found of a process in parts: the parts' tests with a bug, and those not proven either, by part.
type Outcome struct {
	All        bool // every test of each part ran, trying every schedule
	bugs, open map[string][]string
	limited    bool // some loop is followed for some rounds only, or schedules were left at a guess and no test is about those
}

// NewOutcome is one with nothing found yet.
func NewOutcome(all bool) *Outcome {
	return &Outcome{All: all, bugs: map[string][]string{}, open: map[string][]string{}}
}

// Add notes what r, of pt's test, found.
func (o *Outcome) Add(pt Part, r p.Result) {
	switch {
	case r.Bug != nil:
		o.bugs[pt.Name] = append(o.bugs[pt.Name], pt.Test.Name)
	case !provenInPart(r):
		o.open[pt.Name] = append(o.open[pt.Name], pt.Test.Name)
	case r.Satisfied(p.SomeRounds) > 0, r.Satisfied(p.Guessed) > 0 && pt.Prog.Test(gen.PossibleTest) == nil:
		o.limited = true
	}
}

// list is "part (tests), …" of by.
func list(by map[string][]string) string {
	var out []string
	for _, name := range slices.Sorted(maps.Keys(by)) {
		out = append(out, name+" ("+strings.Join(by[name], ", ")+")")
	}
	return strings.Join(out, ", ")
}

// Verdict is what o says of the whole process.
func (o *Outcome) Verdict(parts []Part) string {
	missing := strings.Split(parts[0].of, ",")
	for _, pt := range parts {
		missing = slices.DeleteFunc(missing, func(name string) bool { return name == pt.Name })
	}
	switch {
	case len(o.bugs) > 0:
		return "not proven: " + list(o.bugs) + " failed"
	case !o.All:
		return "tested, not proven: that takes every test of each part with --exhaustive"
	case len(o.open) > 0:
		return "tested, not proven: open are " + list(o.open)
	case len(missing) > 0:
		return "not proven: " + strings.Join(missing, ", ") + " wasn't checked"
	}
	if o.limited {
		return "proven within limits, as each of its parts is"
	}
	return "proven, as each of its parts is"
}
