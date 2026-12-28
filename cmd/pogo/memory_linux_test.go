package main

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"
	"time"
)

// TestCheckMemory: a search stops at check.search-memory, counted over the whole process, and isn't called proven; the
// next test's search, which needs little, isn't stopped for the memory of the one before it.
func TestCheckMemory(t *testing.T) {
	t.Parallel()
	const limit, most = 150, 180 // MB; most: with the binary itself, and what's allocated while the GC runs
	two := filepath.Join(t.TempDir(), "two.p")
	write(t, two, `event ping;
machine Grows { var n: int; start state S { entry { send this, ping; } on ping do { n = 2 * n + choose(2); send this, ping; } } }
machine Small { var n: int; start state S { entry { send this, ping; } on ping do { n = 3 * n + choose(3); if (n >= 50000) { n = 0; } send this, ping; } } }
test A [main = Grows]: { Grows };
test B [main = Small]: { Small };
`)
	out, peak := measured(t, 0, set([]string{"check", "-x", "-f", "json", two}, fmt.Sprint("check.search-memory=", limit), "check.max-steps=60", "check.workers=2")...)
	if peak > most {
		t.Errorf("it took %d MB at check.search-memory=%d", peak, limit)
	}
	dec := json.NewDecoder(strings.NewReader(out))
	for _, want := range []struct {
		test    string
		stopped bool
	}{{"A", true}, {"B", false}} {
		var r struct {
			Test                string
			Proven, OutOfMemory bool
			States              int
		}
		if err := dec.Decode(&r); err != nil {
			t.Fatal(err)
		}
		if r.Test != want.test || r.OutOfMemory != want.stopped || r.OutOfMemory && r.Proven {
			t.Errorf("%+v, want %+v, and none proven that stopped", r, want)
		}
	}
}

// TestVerifyMemory: the explicit search stops at verify.search-memory, counted over the whole process but its solvers.
func TestVerifyMemory(t *testing.T) {
	t.Parallel()
	const limit, most = 300, 420 // MB, as in TestCheckMemory; without the limit it takes over 900
	grid := filepath.Join(t.TempDir(), "grid.p")
	write(t, grid, `event go;
machine G { var x: int; var y: int; var z: int; start state S { entry { x = choose(200); y = choose(200); z = choose(200); send this, go; } on go do { x = choose(200) + 1; y = y + choose(3); z = z + choose(3); send this, go; } } }
init-condition forall (g: G) :: g.x == 0 && g.y == 0 && g.z == 0;
invariant ok: forall (g: G) :: g.x <= 200000;
`)
	out, peak := measured(t, 1, set([]string{"verify", grid}, fmt.Sprint("verify.search-memory=", limit), "verify.strategy=search", "verify.workers=2",
		"verify.machines=1", "verify.depth=1", "verify.explore=2000000000", "verify.search-timeout=2s")...)
	if peak > most {
		t.Errorf("it took %d MB at verify.search-memory=%d", peak, limit)
	}
	if want := fmt.Sprintf("more than %d MB of states (verify.search-memory)", limit); !strings.Contains(out, want) {
		t.Errorf("want %q: %s", want, out)
	}
}

// buildPogo is the path of the pogo command, built without the race detector, as users run it.
func buildPogo(t *testing.T) string {
	t.Helper()
	bin := filepath.Join(t.TempDir(), "pogo")
	if out, err := exec.CommandContext(t.Context(), "go", "build", "-o", bin, ".").CombinedOutput(); err != nil { //nolint:gosec // this command
		t.Fatalf("%v: %s", err, out)
	}
	return bin
}

// measured runs a pogo of its own, which must exit with code: its output and the most memory it held, in MB. Its rusage
// won't do: that starts at this process' own size. So may its status, until it has pogo's name.
func measured(t *testing.T, code int, args ...string) (stdout string, peak int) {
	t.Helper()
	var out strings.Builder
	cmd := exec.CommandContext(t.Context(), buildPogo(t), args...) //nolint:gosec // the pogo just built
	cmd.Stdout = &out
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	held := regexp.MustCompile(`VmHWM:\s*(\d+) kB`)
	for {
		b, err := os.ReadFile(fmt.Sprintf("/proc/%d/status", cmd.Process.Pid))
		if err != nil {
			t.Fatal(err)
		}
		m := held.FindSubmatch(b)
		if m == nil { // it has ended
			break
		}
		if kb, err := strconv.Atoi(string(m[1])); err == nil && strings.HasPrefix(string(b), "Name:\tpogo\n") {
			peak = max(peak, kb>>10)
		}
		time.Sleep(10 * time.Millisecond)
	}
	if err := cmd.Wait(); cmd.ProcessState.ExitCode() != code {
		t.Fatalf("%v: exit %d, want %d\n%s", err, cmd.ProcessState.ExitCode(), code, out.String())
	}
	return out.String(), peak
}
