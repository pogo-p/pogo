package p_test

import (
	"flag"
	"fmt"
	"io/fs"
	"math/rand/v2"
	"os"
	"path/filepath"
	"regexp"
	"runtime/debug"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

var (
	damaged     = flag.Int("damaged", 10000, "programs TestDamagedPrograms makes")
	damagedFrom = flag.Uint64("damaged-from", 1, "the seed of the first")
)

var damageTokens = regexp.MustCompile(`\w+|"[^"\n]*"|//[^\n]*|\s+|[^\w\s]`)

// TestDamagedPrograms: a program with some tokens dropped, replaced or added gets errors, or runs; pogo neither panics on
// it nor hangs.
func TestDamagedPrograms(t *testing.T) {
	t.Parallel()
	var files [][]string // their tokens
	var tokens []string
	err := filepath.WalkDir(testdataRoot, func(path string, _ fs.DirEntry, err error) error {
		if err != nil || filepath.Ext(path) != ".p" {
			return err
		}
		b, err := os.ReadFile(path) //nolint:gosec // the tests' own files
		if err != nil || len(b) > 20000 {
			return err
		}
		ts := damageTokens.FindAllString(string(b), -1)
		files = append(files, ts)
		for _, w := range ts {
			if strings.TrimSpace(w) != "" && !strings.HasPrefix(w, "//") {
				tokens = append(tokens, w)
			}
		}
		return nil
	})
	if err != nil || len(files) == 0 {
		t.Fatalf("%d programs: %v", len(files), err)
	}
	compiled := 0
	for i := range *damaged {
		seed := *damagedFrom + uint64(i)            //nolint:gosec // a count
		r := picker{rand.New(rand.NewPCG(seed, 2))} //nolint:gosec // a test's programs
		src := damage(r, files[r.IntN(len(files))], tokens)
		start := time.Now()
		ok, panicked := survives(t, src, r.IntN(4) == 0)
		if ok {
			compiled++
		}
		if took := time.Since(start); panicked != "" || took > 10*time.Second {
			t.Errorf("seed %d, after %v: %s\n%s", seed, took, panicked, src)
		}
	}
	t.Logf("%d of %d compile", compiled, *damaged)
	if *damaged >= 1000 && compiled < *damaged/100 {
		t.Errorf("only %d of %d compile: the rest stop at their first error", compiled, *damaged)
	}
}

// damage is ts with one to three edits.
func damage(r picker, ts, tokens []string) string {
	ts = slices.Clone(ts)
	for range 1 + r.IntN(3) {
		at := r.IntN(len(ts))
		switch r.IntN(4) {
		case 0:
			ts[at] = ""
		case 1:
			ts[at] = tokens[r.IntN(len(tokens))]
		case 2:
			ts = slices.Insert(ts, at, " "+tokens[r.IntN(len(tokens))]+" ")
		case 3:
			ts[at] = ts[r.IntN(len(ts))]
		}
	}
	return strings.Join(ts, "")
}

// survives reads src as an editor, the compiler and, if run, check do; ok says it compiles.
func survives(t *testing.T, src string, run bool) (ok bool, panicked string) {
	t.Helper()
	defer func() {
		if r := recover(); r != nil {
			panicked = fmt.Sprintf("%v\n%s", r, debug.Stack())
		}
	}()
	internal := func(msg string) string {
		if strings.Contains(msg, "internal error") {
			return msg
		}
		return ""
	}
	p.Analyze(p.Source{Name: "damaged.p", Text: src})
	prog, err := parse(t, src)
	if err != nil {
		return false, internal(err.Error())
	}
	if !run {
		return true, ""
	}
	for tc, err := range prog.Checks() {
		if err != nil {
			return true, internal(err.Error())
		}
		r := prog.Check(t.Context(), tc, p.Options{Schedules: 2, MaxSteps: 60, Workers: 1, Timeout: 200 * time.Millisecond})
		if r.Bug != nil {
			return true, internal(r.Bug.Msg)
		}
		break
	}
	return true, ""
}
