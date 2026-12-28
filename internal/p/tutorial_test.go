package p_test

import (
	"path/filepath"
	"slices"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
	"github.com/pogo-p/pogo/internal/pload"
)

var tutorialRoot = filepath.Join(testcasesRoot, "p", "Tutorial")

// tutorials lists P's tutorials with the Common projects their .pproj files include; PriorityQueue is TestForeign.
var tutorials = []struct {
	dir     string
	include []string
}{
	{"1_ClientServer", nil},
	{"2_TwoPhaseCommit", []string{"Common/Timer", "Common/FailureInjector"}},
	{"3_EspressoMachine", nil},
	{"4_FailureDetector", []string{"Common/Timer", "Common/FailureInjector"}},
	{"5_Paxos", nil},
	{"6_Raft", nil},
	{"BasicPaxos/BasicPaxos_2026_02_23_19_03_15", nil}, // two dated copies of one project: each loads alone
	{"BasicPaxos/BasicPaxos_2026_02_23_20_05_17", nil},
	{"Common", nil},
}

// loadTutorial loads a tutorial with the Common projects it includes.
func loadTutorial(tb testing.TB, dir string, include []string) *p.Program {
	tb.Helper()
	needTestcases(tb)
	dirs := []string{filepath.Join(tutorialRoot, dir)}
	for _, d := range include {
		dirs = append(dirs, filepath.Join(tutorialRoot, d))
	}
	prog, err := pload.Load(dirs, nil)
	if err != nil {
		tb.Fatal(err)
	}
	return prog
}

// TestTutorialActivity: ClientServer's multi-client test reaches every state and handler of the six machine kinds
// it runs; the single-client one never sees a second withdrawal reach the progress spec while one is pending.
func TestTutorialActivity(t *testing.T) {
	prog, err := pload.Load([]string{filepath.Join(testdataRoot, "pogo/tutorial/1_ClientServer")}, nil)
	if err != nil {
		t.Fatal(err)
	}
	never := func(name string) []string {
		r := prog.Check(t.Context(), prog.Test(name), p.Options{Schedules: 200, Workers: 4, Activity: true})
		if r.Bug != nil || len(r.Activity) != 6 {
			t.Fatalf("%s: bug %v, %d machine kinds", name, r.Bug, len(r.Activity))
		}
		var out []string
		for _, a := range r.Activity {
			out = append(out, a.Unreached()...)
		}
		return out
	}
	if got := never("tcMultipleClients"); got != nil {
		t.Errorf("tcMultipleClients never reached %q", got)
	}
	if got, want := never("tcSingleClient"), []string{"GuaranteedWithDrawProgress.PendingReqs on eWithDrawReq goto PendingReqs"}; !slices.Equal(got, want) {
		t.Errorf("tcSingleClient never reached %q, want %q", got, want)
	}
}
