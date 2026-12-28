package smt

import (
	"os/exec"
	"syscall"
)

// dieWithParent kills cmd's process when this one dies: a solver busy on a check wouldn't see its stdin close.
func dieWithParent(cmd *exec.Cmd) { cmd.SysProcAttr = &syscall.SysProcAttr{Pdeathsig: syscall.SIGKILL} }
