// Package memory says how much memory pogo may take, and holds it to that.
package memory

import (
	"bufio"
	"math"
	"os"
	"path/filepath"
	"runtime/debug"
	"strconv"
	"strings"
)

// Available is the memory this process may still grow into, in bytes: the system's available memory, less
// where a cgroup above it (a container, a systemd scope) caps it lower; 0 when unknown.
func Available() uint64 {
	avail := memAvailable()
	b, err := os.ReadFile("/proc/self/cgroup")
	if err != nil {
		return avail
	}
	path, ok := strings.CutPrefix(strings.TrimSpace(string(b)), "0::") // cgroup v2
	if !ok {
		return avail
	}
	for dir := filepath.Join("/sys/fs/cgroup", path); strings.HasPrefix(dir, "/sys/fs/cgroup"); dir = filepath.Dir(dir) {
		limit, ok := readUint(filepath.Join(dir, "memory.max"))
		if !ok { // "max": no limit here
			continue
		}
		if used, ok := readUint(filepath.Join(dir, "memory.current")); ok && limit > used && (avail == 0 || limit-used < avail) {
			avail = limit - used
		}
	}
	return avail
}

// memAvailable is /proc/meminfo's MemAvailable, in bytes; 0 when unknown.
func memAvailable() uint64 {
	f, err := os.Open("/proc/meminfo")
	if err != nil {
		return 0
	}
	defer func() { _ = f.Close() }()
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		if rest, ok := strings.CutPrefix(sc.Text(), "MemAvailable:"); ok {
			kb, err := strconv.ParseUint(strings.TrimSuffix(strings.TrimSpace(rest), " kB"), 10, 64)
			if err != nil {
				return 0
			}
			return kb << 10
		}
	}
	return 0
}

// readUint reads a cgroup file holding one number ("max" is no limit).
func readUint(path string) (uint64, bool) {
	b, err := os.ReadFile(path) //nolint:gosec // cgroup files under /sys/fs/cgroup
	if err != nil {
		return 0, false
	}
	n, err := strconv.ParseUint(strings.TrimSpace(string(b)), 10, 64)
	return n, err == nil
}

// Budget is a memory bound in bytes: the MB set, or, unset, one part in share of what's available.
func Budget(mb *uint64, avail func() uint64, share uint64) uint64 {
	if mb != nil {
		return *mb << 20
	}
	return avail() / share
}

// SoftLimit sets Go's memory limit (unless GOMEMLIMIT does) half again above the search's budget (0: none), so the GC
// tightens before the search stops instead of letting garbage grow it past what's available.
func SoftLimit(budget uint64) { Limit(budget / 2 * 3) }

// Limit sets Go's memory limit (0: none), unless GOMEMLIMIT does.
func Limit(limit uint64) {
	if limit > 0 && os.Getenv("GOMEMLIMIT") == "" {
		debug.SetMemoryLimit(int64(min(limit, math.MaxInt64))) //nolint:gosec // capped
	}
}
