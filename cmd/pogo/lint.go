package main

import (
	"cmp"
	"context"
	"errors"
	"fmt"
	"go/ast"
	"go/token"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/checker"
	"golang.org/x/tools/go/packages"

	"github.com/pogo-p/pogo/internal/config"
	"github.com/pogo-p/pogo/internal/lifecycle/lint"
	"github.com/pogo-p/pogo/internal/p"
)

// lintCmd lints P files (.p arguments, or directories of them), else runs the lifecycle analyzers over Go packages;
// exit 1 when anything reports.
func lintCmd(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	fs := flags("lint", stderr)
	config.Flags(fs, false)
	fs.StringSliceP("enable", "E", nil, "Go analyzers to run (default: lint.enable, else all)")
	fs.StringSliceP("disable", "D", nil, "Go analyzers to skip (default: lint.disable)")
	fs.Bool("strict", false, "show the Go warnings that lint isn't sure about too")
	config.Bind(fs, "lint.", "enable", "disable", "strict")
	fs.Usage = withAnalyzers(fs.Usage, stderr)
	if err := fs.Parse(args); err != nil {
		return parseExit(fs, err, args, stderr)
	}
	if slices.ContainsFunc(fs.Args(), isP) {
		_, prog, err := loadProgram(fs, stderr) // prints the warnings
		switch {
		case err != nil:
			fail(stderr, err)
			return exitOf(err)
		case len(prog.Warnings) > 0:
			return exitFound
		}
		return 0
	}
	cfg, err := config.Load(".", fs)
	if err != nil {
		fail(stderr, err)
		return exitUsage
	}
	analyzers, err := pick(cfg.Lint)
	if err != nil {
		fail(stderr, err)
		return exitUsage
	}
	fset := token.NewFileSet()
	// No analyzer uses facts, so dependencies come from export data; a package's test variant holds all its files.
	pkgs, err := packages.Load(&packages.Config{Context: ctx, Mode: packages.LoadSyntax, Tests: true, Fset: fset},
		argsOr(fs.Args(), "./...")...)
	if err == nil && loadErrors(pkgs, stderr) > 0 {
		err = errors.New("packages have errors")
	}
	if err != nil {
		fail(stderr, err)
		return exitUsage
	}
	pkgs = withoutTestedTwice(pkgs)
	g, err := checker.Analyze(analyzers, pkgs, nil)
	if err != nil {
		fail(stderr, err)
		return exitUsage
	}
	var found []lint.Finding
	for act := range g.All() {
		if !act.IsRoot {
			continue
		}
		if act.Err != nil {
			fail(stderr, fmt.Errorf("%s on %s: %w", act.Analyzer.Name, act.Package.PkgPath, act.Err))
			return exitUsage
		}
		for _, d := range act.Diagnostics {
			found = append(found, lint.Finding{Pos: fset.Position(d.Pos), Rule: act.Analyzer.Name, Msg: d.Message, Unsure: d.Category == lint.Unsure})
		}
	}
	var files []*ast.File
	for _, p := range pkgs {
		files = append(files, p.Syntax...)
	}
	found = lint.Unsilenced(found, analyzers, fset, files)
	slices.SortFunc(found, func(a, b lint.Finding) int {
		return cmp.Or(strings.Compare(a.Pos.Filename, b.Pos.Filename), a.Pos.Offset-b.Pos.Offset, strings.Compare(a.Rule, b.Rule))
	})
	found = slices.Compact(found)
	wd, _ := os.Getwd()
	unsure := 0
	for _, f := range found {
		if f.Unsure && !cfg.Lint.Strict {
			unsure++
			continue
		}
		fmt.Fprintln(stdout, shown(f, wd))
	}
	if unsure > 0 {
		fmt.Fprintf(stderr, "pogo: %d more that lint isn't sure about: --strict shows them\n", unsure)
	}
	if len(found) > unsure {
		return exitFound
	}
	return 0
}

// shown is f for a person to read: what is wrong and where, relative to wd, the line of code, and under it why and the fix.
func shown(f lint.Finding, wd string) string {
	text, _ := os.ReadFile(f.Pos.Filename) // without it there is no line to show
	at := p.Pos{File: relTo(wd, f.Pos.Filename), Line: f.Pos.Line, Col: f.Pos.Column}
	what, fix, _ := strings.Cut(f.Msg, "; ")
	what, why, explained := strings.Cut(what, ": ")
	s := fmt.Sprintf("%s: warning: %s (%s)%s\n", at, what, f.Rule, p.Excerpt([]p.Source{{Name: at.File, Text: string(text)}}, at))
	if explained {
		s += "  why: " + why + "\n"
	}
	return s + "  fix: " + fix + "\n"
}

// loadErrors prints the packages' load and type errors to w and counts them (packages.PrintErrors writes to stderr,
// raw).
func loadErrors(pkgs []*packages.Package, w io.Writer) int {
	n := 0
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		for _, err := range p.Errors {
			fmt.Fprintln(w, err)
			n++
		}
	})
	return n
}

// withoutTestedTwice drops each package whose in-package test variant ("p [p.test]") is also listed.
func withoutTestedTwice(pkgs []*packages.Package) []*packages.Package {
	tested := map[string]bool{}
	for _, p := range pkgs {
		if p.ForTest == p.PkgPath {
			tested[p.PkgPath] = true
		}
	}
	return slices.DeleteFunc(pkgs, func(p *packages.Package) bool { return p.ForTest == "" && tested[p.PkgPath] })
}

// pick applies lint.enable and lint.disable (globs) to the analyzers; a glob matching none is an error.
func pick(c config.Lint) ([]*analysis.Analyzer, error) {
	names := make([]string, len(lint.Analyzers))
	for i, a := range lint.Analyzers {
		names[i] = a.Name
	}
	for _, g := range slices.Concat(c.Enable, c.Disable) {
		if !slices.ContainsFunc(names, func(n string) bool { return config.Matches([]string{g}, n) }) {
			return nil, fmt.Errorf("lint: %q matches no analyzer", g)
		}
	}
	out := slices.DeleteFunc(slices.Clone(lint.Analyzers), func(a *analysis.Analyzer) bool { return !c.Selected(a.Name) })
	if len(out) == 0 {
		return nil, errors.New("lint: every analyzer is disabled")
	}
	return out, nil
}

// withAnalyzers adds what lint checks, in P and in Go, to a flag set's help.
func withAnalyzers(usage func(), w io.Writer) func() {
	return func() {
		usage()
		fmt.Fprint(w, `
P (pogo lint shop.p, or a directory with .p files) warns of mistakes such as:
  an event that the receiver never handles
  a state that is never entered
  a handler for an event that nobody sends

Go (experimental; pogo lint ./..., the default) runs these analyzers:
`)
		for _, a := range lint.Analyzers {
			fmt.Fprintf(w, "  %-10s %s\n", a.Name, a.Doc)
		}
	}
}

// relTo is file relative to dir when it lies inside it, else file as given. The go command may name a directory by another
// path than the shell does: macOS' /var is a link to /private/var.
func relTo(dir, file string) string {
	target, _ := filepath.EvalSymlinks(dir)
	for _, d := range []string{dir, target} {
		if r, err := filepath.Rel(d, file); err == nil && filepath.IsLocal(r) {
			return r
		}
	}
	return file
}

// isP says arg is a .p file or a directory holding one, not a Go package pattern.
func isP(arg string) bool {
	if filepath.Ext(arg) == ".p" {
		return true
	}
	ps, _ := filepath.Glob(filepath.Join(arg, "*.p"))
	return len(ps) > 0
}

func argsOr(args []string, def string) []string {
	if len(args) > 0 {
		return args
	}
	return []string{def}
}
