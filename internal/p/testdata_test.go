package p_test

import (
	"cmp"
	"os"
	"path/filepath"
	"testing"
)

var testdataRoot = filepath.Join("..", "..", "testdata")

// testcasesRoot is a checkout of pogo-testcases: beside this one, or at POGO_TESTCASES.
var testcasesRoot = cmp.Or(os.Getenv("POGO_TESTCASES"), filepath.Join("..", "..", "..", "pogo-testcases"))

// needTestcases skips t without a checkout of pogo-testcases.
func needTestcases(t testing.TB) {
	t.Helper()
	if _, err := os.Stat(testcasesRoot); err != nil {
		t.Skipf("no checkout of pogo-testcases (POGO_TESTCASES): %v", err)
	}
}
