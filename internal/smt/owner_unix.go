//go:build unix

package smt

import (
	"io/fs"
	"os"
	"syscall"
)

// mine: owned by this user and not writable by group or others.
func mine(fi fs.FileInfo) bool {
	st, ok := fi.Sys().(*syscall.Stat_t)
	return ok && int(st.Uid) == os.Getuid() && fi.Mode().Perm()&0o022 == 0
}
