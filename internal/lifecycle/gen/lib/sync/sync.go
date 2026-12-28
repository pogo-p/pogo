// Package sync is the library's, short.
package sync

import (
	real "sync"

	"github.com/pogo-p/pogo/internal/lifecycle/gen/lib/core"
)

type Mutex struct{ held int }

func (m *Mutex) Lock() { core.Await(&m.held); m.held = 1 }

// Unlock has no wait of its own: what others do before it they can do after it. Not so with a TryLock about.
func (m *Mutex) Unlock() {
	if m.held == 0 {
		panic(core.Fatal("unlock of unlocked mutex"))
	}
	m.held = 0
}

// await is Lock and Unlock with nothing between.
func (m *Mutex) await() { core.Await(&m.held) }

// slip is that where whoever holds it surely lets go: what comes after can come before.
func (m *Mutex) slip() {
	if m.held != 0 {
		core.Guess()
	}
}

// slowUnlock is Unlock where a TryLock may find the mutex held.
func (m *Mutex) slowUnlock() { core.Yield(m); m.Unlock() }

func (m *Mutex) TryLock() bool {
	core.Yield(m)
	if m.held != 0 {
		return false
	}
	m.held = 1
	return true
}

type RWMutex struct{ w, r int }

func (m *RWMutex) Lock() { core.Await(&m.w); m.w = 1; core.Await(&m.r) }
func (m *RWMutex) Unlock() {
	if m.w == 0 {
		panic(core.Fatal("unlock of unlocked mutex"))
	}
	m.w = 0
}
func (m *RWMutex) RLock() { core.Await(&m.w); m.r++ }
func (m *RWMutex) RUnlock() {
	if m.r == 0 {
		panic(core.Fatal("unlock of unlocked mutex"))
	}
	m.r--
}
func (m *RWMutex) rawait()      { core.Await(&m.w) }
func (m *RWMutex) slowUnlock()  { core.Yield(m); m.Unlock() }
func (m *RWMutex) slowRUnlock() { core.Yield(m); m.RUnlock() }
func (m *RWMutex) rslip() {
	if m.w != 0 {
		core.Guess()
	}
}
func (m *RWMutex) TryLock() bool {
	core.Yield(m)
	if m.w != 0 || m.r != 0 {
		return false
	}
	m.w = 1
	return true
}
func (m *RWMutex) TryRLock() bool {
	core.Yield(m)
	if m.w != 0 {
		return false
	}
	m.r++
	return true
}
func (m *RWMutex) RLocker() real.Locker { return &reader{m} }

type reader struct{ m *RWMutex }

func (r *reader) Lock()   { r.m.RLock() }
func (r *reader) Unlock() { r.m.RUnlock() }

type WaitGroup struct {
	n, asleep int
	all       chan struct{}
}

func (g *WaitGroup) Add(d int) {
	core.Yield(g)
	g.n += d
	if g.n < 0 {
		core.Came(g)
		panic("negative WaitGroup counter")
	}
	if g.n == 0 && g.asleep > 0 {
		g.asleep = 0
		core.Cancel(g.all)
		g.all = nil
	}
}
func (g *WaitGroup) Done() { g.Add(-1) }
func (g *WaitGroup) Wait() {
	core.Count(&g.n) // going to sleep early is waking up for the first 0, and there it waits again
	if g.n == 0 {
		core.Came(g)
		return
	}
	if g.all == nil {
		g.all = make(chan struct{})
	}
	g.asleep++
	<-g.all
	core.Yield(g) // others may come between waking up and looking
	if g.n != 0 || g.asleep != 0 {
		core.Came(g)
		panic("WaitGroup is reused before previous Wait has returned")
	}
}
func (g *WaitGroup) Go(f func()) {
	g.Add(1)
	go func() {
		defer g.Done()
		f()
	}()
}

type Once struct {
	m    Mutex
	done bool
}

func (o *Once) Do(f func()) {
	o.m.Lock()
	defer o.m.Unlock()
	if !o.done {
		defer func() { o.done = true }()
		f()
	}
}

func OnceFunc(f func()) func() {
	o := &Once{}
	return func() { o.Do(f) }
}

func OnceValue[T any](f func() T) func() T {
	o := &Once{}
	var v T
	return func() T { o.Do(func() { v = f() }); return v }
}

func OnceValues[T, U any](f func() (T, U)) func() (T, U) {
	o := &Once{}
	var v T
	var u U
	return func() (T, U) { o.Do(func() { v, u = f() }); return v, u }
}

type Cond struct {
	L real.Locker
	q []chan struct{}
}

func NewCond(l real.Locker) *Cond { return &Cond{L: l} }
func (c *Cond) Wait() {
	w := make(chan struct{})
	core.Yield(c)
	c.q = append(c.q, w)
	c.L.Unlock()
	<-w
	c.L.Lock()
}
func (c *Cond) Signal() {
	core.Yield(c)
	if len(c.q) > 0 {
		w := c.q[0]
		c.q = c.q[1:]
		core.Cancel(w)
	}
}
func (c *Cond) Broadcast() {
	core.Yield(c)
	for _, w := range c.q {
		core.Cancel(w)
	}
	c.q = nil
}

type Map struct{ m map[any]any }

func (m *Map) Load(k any) (any, bool) { core.Yield(m); v, ok := m.m[k]; return v, ok }
func (m *Map) Store(k, v any)         { m.Swap(k, v) }
func (m *Map) Swap(k, v any) (any, bool) {
	core.Yield(m)
	if m.m == nil {
		m.m = map[any]any{}
	}
	old, ok := m.m[k]
	m.m[k] = v
	return old, ok
}
func (m *Map) LoadOrStore(k, v any) (any, bool) {
	core.Yield(m)
	if old, ok := m.m[k]; ok {
		return old, true
	}
	if m.m == nil {
		m.m = map[any]any{}
	}
	m.m[k] = v
	return v, false
}
func (m *Map) LoadAndDelete(k any) (any, bool) {
	core.Yield(m)
	v, ok := m.m[k]
	delete(m.m, k)
	return v, ok
}
func (m *Map) Delete(k any) { core.Yield(m); delete(m.m, k) }
func (m *Map) CompareAndSwap(k, old, v any) bool {
	core.Yield(m)
	if was, ok := m.m[k]; !ok || was != old {
		return false
	}
	m.m[k] = v
	return true
}
func (m *Map) CompareAndDelete(k, old any) bool {
	core.Yield(m)
	if was, ok := m.m[k]; !ok || was != old {
		return false
	}
	delete(m.m, k)
	return true
}
func (m *Map) Clear() { core.Yield(m); m.m = nil }
func (m *Map) Range(f func(k, v any) bool) {
	core.Yield(m)
	for k, v := range m.m {
		if !f(k, v) {
			return
		}
		core.Yield(m)
	}
}

type Pool struct {
	New  func() any
	some any
}

func (p *Pool) Get() any {
	core.Yield(p)
	if v := p.some; v != nil && core.Maybe() {
		p.some = nil
		return v
	}
	if p.New == nil {
		return nil
	}
	return p.New()
}
func (p *Pool) Put(v any) { core.Yield(p); p.some = v }
