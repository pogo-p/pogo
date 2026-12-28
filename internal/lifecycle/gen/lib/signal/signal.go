// Package signal is os/signal: one signal to stop comes, some time, and until then any number of the others that the
// program listens to.
package signal

import (
	"context"
	"os"
	"syscall"

	"github.com/pogo-p/pogo/internal/lifecycle/gen/lib/core"
)

type entry struct {
	c    chan<- os.Signal
	end  <-chan struct{}
	sigs []os.Signal // none: all
}

func (e *entry) wants(s os.Signal) bool { return len(e.sigs) == 0 || has(e.sigs, s) }

func has(sigs []os.Signal, s os.Signal) bool {
	for _, x := range sigs {
		if x == s {
			return true
		}
	}
	return false
}

var (
	all           []*entry
	on, others    bool
	noInt, noTerm bool // ignored
)

func stops(s os.Signal) bool { return s == syscall.SIGTERM || s == syscall.SIGINT }

func listen(e *entry) {
	core.Yield(&on)
	all = append(all, e)
	ignore(e, false)
	for _, s := range e.sigs {
		if !others && !stops(s) {
			others = true
			go func() {
				for {
					core.Other()
					other()
				}
			}()
		}
	}
	if on {
		return
	}
	on = true
	go func() {
		core.Signal()
		var s os.Signal = syscall.SIGTERM
		if !noInt && core.Maybe() { // who ignores it means to go on
			s = syscall.SIGINT
		}
		if !tell(s) && (s == syscall.SIGINT || !noTerm) {
			core.Exit()
		}
	}()
}

// other is that one of the others comes.
func other() {
	for _, e := range all {
		for _, s := range e.sigs {
			if !stops(s) && core.Maybe() {
				tell(s)
				return
			}
		}
	}
}

// tell: somebody listens to s, and knows.
func tell(s os.Signal) (heard bool) {
	for _, e := range all {
		if !e.wants(s) {
			continue
		}
		heard = true
		if e.c == nil {
			core.Cancel(e.end)
			continue
		}
		select {
		case e.c <- s:
		default:
			if cap(e.c) > 0 && stops(s) {
				core.Guess() // it is lost where others came just before: true, but seldom
			}
		}
	}
	return heard
}

// Kill is syscall.Kill of the program itself.
func Kill(_ int, s syscall.Signal) error {
	core.Yield(&on)
	if s == syscall.SIGKILL || !tell(s) && (s == syscall.SIGTERM && !noTerm || s == syscall.SIGINT && !noInt) {
		core.Exit()
	}
	return nil
}

// drop stops telling those of all it is true for.
func drop(off func(*entry) bool) {
	core.Yield(&on)
	var left []*entry
	for _, e := range all {
		if !off(e) {
			left = append(left, e)
		}
	}
	all = left
}

func NotifyContext(parent context.Context, sigs ...os.Signal) (context.Context, context.CancelFunc) {
	c, cancel := context.WithCancel(parent)
	e := &entry{end: c.Done(), sigs: sigs}
	if e.wants(syscall.SIGTERM) || e.wants(syscall.SIGINT) {
		core.Arm(c.Done(), core.Stop)
	}
	listen(e)
	return c, func() {
		drop(func(x *entry) bool { return x == e })
		cancel()
	}
}

func Notify(c chan<- os.Signal, sigs ...os.Signal) { listen(&entry{c: c, sigs: sigs}) }

func Stop(c chan<- os.Signal) { drop(func(e *entry) bool { return e.c == c }) }

func Reset(sigs ...os.Signal) {
	drop(func(e *entry) bool {
		if len(sigs) == 0 {
			return true
		}
		if len(e.sigs) == 0 {
			return false
		}
		var left []os.Signal
		for _, s := range e.sigs {
			if !has(sigs, s) {
				left = append(left, s)
			}
		}
		e.sigs = left
		return len(left) == 0
	})
}

func Ignore(sigs ...os.Signal) {
	Reset(sigs...)
	ignore(&entry{sigs: sigs}, true)
}

func ignore(e *entry, yes bool) {
	if e.wants(syscall.SIGINT) {
		noInt = yes
	}
	if e.wants(syscall.SIGTERM) {
		noTerm = yes
	}
}
