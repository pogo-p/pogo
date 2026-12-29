package lint_test

import (
	"path/filepath"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"

	"github.com/pogo-p/pogo/internal/lifecycle/lint"
)

// fixtures holds a GOPATH-style src tree, one package per analyzer.
var fixtures, _ = filepath.Abs("../../../testdata/pogo/lint")

// TestAnalyzers runs each analyzer over its testdata package, whose `// want` comments list what it must report.
func TestAnalyzers(t *testing.T) {
	for _, a := range lint.Analyzers {
		analysistest.Run(t, fixtures, a, a.Name)
	}
	analysistest.Run(t, fixtures, lint.CtxRoot, "mainok", "cleanup", "metrics")
	analysistest.Run(t, fixtures, lint.Shutdown, "mainok")
	analysistest.Run(t, fixtures, lint.GoCtx, "servers", "neverdown", "waited")
}

// TestMainParts: a function that only main uses counts as main, except for what ends the process.
func TestMainParts(t *testing.T) {
	analysistest.Run(t, fixtures, both(lint.CtxRoot, lint.Shutdown), "mainparts")
}

// TestSure: a goroutine that may end some other way, a ctx with its own end or in a struct, and a new ctx or a sleep where there is
// no ctx to use are reported as unsure, and nothing else is.
func TestSure(t *testing.T) {
	sure := both(both(lint.CtxRoot, lint.GoCtx), both(lint.Sleep, lint.CtxField))
	all := sure.Run
	sure.Run = func(p *analysis.Pass) (any, error) {
		q := *p
		q.Report = func(d analysis.Diagnostic) {
			if d.Category != lint.Unsure {
				p.Report(d)
			}
		}
		return all(&q)
	}
	analysistest.Run(t, fixtures, sure, "sure")
}

// both is one analyzer that runs a and b, as a fixture's `// want` comments are for all that it runs.
func both(a, b *analysis.Analyzer) *analysis.Analyzer {
	return &analysis.Analyzer{Name: "both", Doc: a.Name + " and " + b.Name, Requires: a.Requires, Run: func(p *analysis.Pass) (any, error) {
		if _, err := a.Run(p); err != nil {
			return nil, err
		}
		return b.Run(p)
	}}
}
