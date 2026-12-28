package lint_test

import (
	"path/filepath"
	"testing"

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
	analysistest.Run(t, fixtures, lint.CtxRoot, "mainok")
	analysistest.Run(t, fixtures, lint.Shutdown, "mainok")
}
