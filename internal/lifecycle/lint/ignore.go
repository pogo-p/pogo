package lint

import (
	"fmt"
	"go/ast"
	"go/token"
	"iter"
	"slices"
	"strings"

	"golang.org/x/tools/go/analysis"
)

// Finding is a rule's warning about a line of code.
type Finding struct {
	Pos       token.Position
	Rule, Msg string // Msg is "what is wrong[: why it matters]; how to fix it"
	Unsure    bool
}

// ignoreMark starts the comment `//pogo:ignore <rule>[,<rule>] <why>`, behind the line it is about or above it.
const ignoreMark = "//pogo:ignore"

// Unsilenced is what is left of found, the findings of the rules that ran, once the ignore comments in files are heard. What is
// wrong with such a comment is a finding too, so that none stays behind when its warning is gone.
func Unsilenced(found []Finding, ran []*analysis.Analyzer, fset *token.FileSet, files []*ast.File) []Finding {
	type site struct {
		file string
		line int
		rule string
	}
	at := func(f Finding) site { return site{f.Pos.Filename, f.Pos.Line, f.Rule} }
	silent := map[site]bool{}
	for _, f := range found {
		silent[at(f)] = false
	}
	var wrong []Finding
	for f, c := range ignores(files) {
		pos := fset.Position(c.Pos())
		warn := func(format string, args ...any) {
			wrong = append(wrong, Finding{Pos: pos, Rule: "ignore", Msg: fmt.Sprintf(format, args...)})
		}
		words := strings.Fields(c.Text)
		if len(words) < 3 {
			warn("this silences nothing without a rule and a reason; write %s <rule> <why it is wrong here>", ignoreMark)
			continue
		}
		line := lineMeant(fset, f, c)
		for rule := range strings.SplitSeq(words[1], ",") {
			named := func(a *analysis.Analyzer) bool { return a.Name == rule }
			s := site{pos.Filename, line, rule}
			if _, ok := silent[s]; ok {
				silent[s] = true
			} else if !slices.ContainsFunc(Analyzers, named) {
				warn("no rule is called %q; take one from pogo lint --help", rule)
			} else if slices.ContainsFunc(ran, named) {
				warn("%s has nothing to warn of here; remove the comment", rule)
			}
		}
	}
	return append(slices.DeleteFunc(found, func(f Finding) bool { return silent[at(f)] }), wrong...)
}

// ignores yields the ignore comments of the hand-written files.
func ignores(files []*ast.File) iter.Seq2[*ast.File, *ast.Comment] {
	return func(yield func(*ast.File, *ast.Comment) bool) {
		for _, f := range files {
			if ast.IsGenerated(f) {
				continue
			}
			for _, g := range f.Comments {
				for _, c := range g.List {
					if word, _, _ := strings.Cut(c.Text, " "); word == ignoreMark && !yield(f, c) {
						return
					}
				}
			}
		}
	}
}

// lineMeant is the line c is about: its own when there is code before it, else the next one with code.
func lineMeant(fset *token.FileSet, f *ast.File, c *ast.Comment) int {
	own, next := fset.Position(c.Pos()).Line, 0
	for n := range ast.Preorder(f) {
		switch n.(type) {
		case *ast.File, *ast.CommentGroup, *ast.Comment:
			continue
		}
		for _, pos := range []token.Pos{n.Pos(), n.End() - 1} {
			line := fset.Position(pos).Line
			if line == own && pos < c.Pos() {
				return own
			}
			if line > own && (next == 0 || line < next) {
				next = line
			}
		}
	}
	return next
}
