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
	both := &analysis.Analyzer{Name: "both", Doc: "ctxroot and shutdown", Requires: lint.CtxRoot.Requires, Run: func(p *analysis.Pass) (any, error) {
		if _, err := lint.CtxRoot.Run(p); err != nil {
			return nil, err
		}
		return lint.Shutdown.Run(p)
	}}
	analysistest.Run(t, fixtures, both, "mainparts")
}
