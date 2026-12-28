package main

import (
	"fmt"
	"io"
	"os"
	"runtime/pprof"
)

// profile starts a CPU profile to $POGO_CPUPROFILE when it is set; the stop it returns ends it, and writes the
// allocations so far to the same path plus ".allocs".
func profile(stderr io.Writer) (stop func()) {
	path := os.Getenv("POGO_CPUPROFILE")
	if path == "" {
		return func() {}
	}
	f, err := os.Create(path) //nolint:gosec // the user's own path
	if err == nil {
		if err = pprof.StartCPUProfile(f); err != nil {
			_ = f.Close()
		}
	}
	if err != nil {
		fmt.Fprintln(stderr, "pogo: POGO_CPUPROFILE:", err)
		return func() {}
	}
	return func() {
		pprof.StopCPUProfile()
		err := f.Close()
		if a, aerr := os.Create(path + ".allocs"); aerr != nil { //nolint:gosec // the user's own path
			err = aerr
		} else if werr := pprof.Lookup("allocs").WriteTo(a, 0); werr != nil {
			_ = a.Close()
			err = werr
		} else if cerr := a.Close(); err == nil {
			err = cerr
		}
		if err != nil {
			fmt.Fprintln(stderr, "pogo: POGO_CPUPROFILE:", err)
		}
	}
}
