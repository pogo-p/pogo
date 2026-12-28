// Package context is the library's, short.
package context

import (
	real "context"
	"time"

	"github.com/pogo-p/pogo/internal/lifecycle/gen/lib/core"
)

type ctx struct {
	done chan struct{}
	up   real.Context // for its values

	cause, late error // why it was cancelled, or its time is up
}

func (c *ctx) Deadline() (time.Time, bool) { return time.Time{}, core.Maybe() }
func (c *ctx) Done() <-chan struct{}       { return c.done }

type self struct{} // the key of the nearest ctx

func (c *ctx) Value(key any) any {
	if _, ok := key.(self); ok {
		return c
	}
	if c.up == nil {
		return nil
	}
	return c.up.Value(key)
}

func (c *ctx) Err() error {
	core.Yield(c.done)
	switch core.Ended(c.done) {
	case 0:
		return nil
	case 1:
		return real.Canceled
	}
	return real.DeadlineExceeded
}

func (c *ctx) cancel(cause error) {
	core.Ending(c.done)
	if core.Ended(c.done) == 0 {
		if c.cause = cause; cause == nil {
			c.cause = real.Canceled
		}
	}
	if core.Cancel(c.done) {
		core.Yield(c.done)
		core.Settled(c.done)
	}
}

type value struct {
	real.Context
	key, val any
}

func (v *value) Value(key any) any {
	if v.key == key {
		return v.val
	}
	return v.Context.Value(key)
}

func Background() real.Context { return &ctx{} }
func TODO() real.Context       { return &ctx{} }

func child(parent real.Context) *ctx {
	return &ctx{done: core.Under(parent.Done()), up: parent}
}

func WithCancel(parent real.Context) (real.Context, real.CancelFunc) {
	c := child(parent)
	return c, func() { c.cancel(nil) }
}

func WithTimeoutCause(parent real.Context, d time.Duration, cause error) (real.Context, real.CancelFunc) {
	c := child(parent)
	if c.late = cause; cause == nil {
		c.late = real.DeadlineExceeded
	}
	core.Arm(c.done, core.Deadline)
	return c, func() { c.cancel(nil) }
}

func WithTimeout(parent real.Context, d time.Duration) (real.Context, real.CancelFunc) {
	return WithTimeoutCause(parent, 0, nil)
}

func WithDeadline(parent real.Context, d time.Time) (real.Context, real.CancelFunc) {
	return WithTimeoutCause(parent, 0, nil)
}

func WithDeadlineCause(parent real.Context, d time.Time, cause error) (real.Context, real.CancelFunc) {
	return WithTimeoutCause(parent, 0, cause)
}

func WithoutCancel(parent real.Context) real.Context           { return &ctx{up: parent} }
func WithValue(parent real.Context, key, val any) real.Context { return &value{parent, key, val} }

func WithCancelCause(parent real.Context) (real.Context, real.CancelCauseFunc) {
	c := child(parent)
	return c, c.cancel
}

// Cause is that of c, or of the nearest one it is under that has ended.
func Cause(c real.Context) error {
	err := c.Err()
	if err == nil {
		return nil
	}
	for c != nil {
		x, ok := c.Value(self{}).(*ctx)
		if !ok {
			break
		}
		if x.cause != nil {
			return x.cause
		}
		if x.late != nil && core.Ended(x.done) == 2 {
			if x.up.Err() == nil {
				return x.late
			}
			if core.Guess(); core.Maybe() { // which was first?
				return x.late
			}
		}
		c = x.up
	}
	return err
}

func AfterFunc(c real.Context, f func()) func() bool {
	quit := make(chan struct{})
	off := false
	go func() {
		select {
		case <-c.Done():
			core.Yield(&off)
			if !off {
				off = true
				f()
			}
		case <-quit:
		}
	}()
	return func() bool {
		core.Yield(&off)
		was := !off
		if was {
			off = true
			close(quit)
		}
		return was
	}
}

// Work is a call outside that is given c, where it is asked whether main waits for it.
func Work(c real.Context) {
	if c != nil {
		core.Work(c.Done())
	}
}

// AnyWork is one that nothing ends.
func AnyWork(real.Context) { core.Work(nil) }

// Call is what a call outside does that is given c: it returns, or hangs until c ends. When it returns nobody can tell.
// One from outside ends by itself.
func Call(c real.Context) {
	if c != nil && core.Owned(c) && !core.Comes() {
		core.Answer(c.Done())
	}
}
