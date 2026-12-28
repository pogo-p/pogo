// Package runtime is what of the library's changes how goroutines run.
package runtime

import "github.com/pogo-p/pogo/internal/lifecycle/gen/lib/core"

func Goexit()  { core.Goexit() }
func Gosched() {}

// NumGoroutine is something that nobody outside decides, but that isn't followed.
func NumGoroutine() (n int) {
	core.Fill(&n, false)
	return n
}
