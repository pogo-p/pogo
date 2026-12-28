// Package time is the library's clocks, short: when they go off, nobody can tell.
package time

import (
	real "time"

	"github.com/pogo-p/pogo/internal/lifecycle/gen/lib/core"
)

func Sleep(real.Duration) {} // only takes time, as any step may

func After(real.Duration) <-chan real.Time {
	c := make(chan real.Time, 1)
	core.Arm(c, core.Once)
	return c
}
func Tick(d real.Duration) <-chan real.Time {
	c := make(chan real.Time, 1)
	core.Arm(c, core.Again)
	return c
}

type Ticker struct{ C <-chan real.Time }

func NewTicker(d real.Duration) *Ticker { return &Ticker{Tick(d)} }
func (t *Ticker) Stop()                 { core.Yield(t.C); core.Arm(t.C, core.Off) }
func (t *Ticker) Reset(d real.Duration) { core.Yield(t.C); core.Arm(t.C, core.Again) }

// Timer calls f, or a clock fills C.
type Timer struct {
	C    <-chan real.Time
	f    func()
	n    int // which setting of the timer counts
	left bool
}

func (t *Timer) set() {
	if t.f == nil {
		core.Arm(t.C, core.Once)
		return
	}
	t.left = true
	t.n++
	n := t.n
	go func() {
		core.Yield(t)
		if t.left && t.n == n {
			t.left = false
			t.f()
		}
	}()
}

// Stop: whether it still had to go off; a tick nobody received counts as that.
func (t *Timer) Stop() bool {
	core.Yield(t)
	if t.f == nil {
		was := core.Armed(t.C)
		core.Arm(t.C, core.Off)
		return was
	}
	was := t.left
	t.left = false
	return was
}
func (t *Timer) Reset(d real.Duration) bool {
	was := t.Stop()
	t.set()
	return was
}
func AfterFunc(d real.Duration, f func()) *Timer {
	t := &Timer{f: f}
	t.set()
	return t
}
func NewTimer(d real.Duration) *Timer { return &Timer{C: After(d)} }
