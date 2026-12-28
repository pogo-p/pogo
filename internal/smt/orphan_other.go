//go:build !linux

package smt

import "os/exec"

// dieWithParent does nothing here: a solver left by a killed process ends once its check does.
func dieWithParent(*exec.Cmd) {}
