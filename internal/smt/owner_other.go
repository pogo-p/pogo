//go:build !unix

package smt

import "io/fs"

// mine can't tell here (Windows reports every directory as 0777; ACLs decide), and the user's cache is private by
// default.
func mine(fs.FileInfo) bool { return true }
