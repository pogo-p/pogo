package smt

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"syscall"
	"testing"
	"time"
)

// TestOrphan: a solver busy on a check dies with the process that started it, even a killed one.
func TestOrphan(t *testing.T) {
	if os.Getenv("POGO_TEST_ORPHAN") != "" { // the process to be killed
		s := start(t.Context(), t)
		if err := s.Do(pigeons(14)...); err != nil {
			t.Fatal(err)
		}
		time.AfterFunc(200*time.Millisecond, func() {
			fmt.Printf("solver %d\n", s.cmd.Process.Pid)
			_ = syscall.Kill(os.Getpid(), syscall.SIGKILL)
		})
		_, err := s.Check()
		t.Fatalf("solved before the kill: %v", err)
	}
	if _, _, err := Find(); err != nil {
		t.Skip(err)
	}
	cmd := exec.CommandContext(t.Context(), os.Args[0], "-test.run=^TestOrphan$") //nolint:gosec // this test
	cmd.Env = append(os.Environ(), "POGO_TEST_ORPHAN=1")
	out, _ := cmd.Output() // killed, so it always fails
	var pid int
	if _, err := fmt.Sscanf(string(out), "solver %d", &pid); err != nil {
		t.Fatalf("no solver: %s", out)
	}
	for range 50 {
		if errors.Is(syscall.Kill(pid, 0), syscall.ESRCH) {
			return
		}
		time.Sleep(100 * time.Millisecond)
	}
	_ = syscall.Kill(pid, syscall.SIGKILL)
	t.Errorf("solver %d outlived its process", pid)
}
