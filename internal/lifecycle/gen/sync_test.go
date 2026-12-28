package gen

// standIns do what errgroup and semaphore of golang.org/x/sync do, without a download.
var standIns = map[string]string{
	"go.mod":                       "module small\n\ngo 1.27\n\nrequire golang.org/x/sync v0.0.0\n\nreplace golang.org/x/sync => ./xsync\n",
	"xsync/go.mod":                 "module golang.org/x/sync\n\ngo 1.27\n",
	"xsync/errgroup/errgroup.go":   errgroupGo,
	"xsync/semaphore/semaphore.go": semaphoreGo,
}

const errgroupGo = `package errgroup

import (
	"context"
	"sync"
)

type Group struct {
	cancel context.CancelFunc
	wg     sync.WaitGroup
	sem    chan struct{}
	once   sync.Once
	err    error
}

func WithContext(ctx context.Context) (*Group, context.Context) {
	ctx, cancel := context.WithCancel(ctx)
	return &Group{cancel: cancel}, ctx
}

func (g *Group) SetLimit(n int) {
	if g.sem = nil; n >= 0 {
		g.sem = make(chan struct{}, n)
	}
}

func (g *Group) Wait() error {
	g.wg.Wait()
	if g.cancel != nil {
		g.cancel()
	}
	return g.err
}

func (g *Group) Go(f func() error) {
	if g.sem != nil {
		g.sem <- struct{}{}
	}
	g.wg.Go(func() {
		defer func() {
			if g.sem != nil {
				<-g.sem
			}
		}()
		if err := f(); err != nil {
			g.once.Do(func() {
				g.err = err
				if g.cancel != nil {
					g.cancel()
				}
			})
		}
	})
}
`

const semaphoreGo = `package semaphore

import (
	"context"
	"sync"
)

type waiter struct {
	n     int64
	ready chan struct{}
}

type Weighted struct {
	free    int64
	size    int64
	mu      sync.Mutex
	waiters []waiter
}

func NewWeighted(n int64) *Weighted { return &Weighted{free: n, size: n} }

func (s *Weighted) Acquire(ctx context.Context, n int64) error {
	if ctx.Err() != nil {
		return ctx.Err()
	}
	s.mu.Lock()
	if len(s.waiters) == 0 && s.free >= n {
		s.free -= n
		s.mu.Unlock()
		return nil
	}
	w := waiter{n, make(chan struct{})}
	s.waiters = append(s.waiters, w)
	s.mu.Unlock()
	select {
	case <-w.ready:
	case <-ctx.Done():
		s.mu.Lock()
		defer s.mu.Unlock()
		for i := range s.waiters {
			if s.waiters[i].ready == w.ready {
				s.waiters = append(s.waiters[:i:i], s.waiters[i+1:]...)
				s.next()
				return ctx.Err()
			}
		}
	}
	return nil
}

func (s *Weighted) TryAcquire(n int64) bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	if len(s.waiters) > 0 || s.free < n {
		return false
	}
	s.free -= n
	return true
}

func (s *Weighted) Release(n int64) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.free += n; s.free > s.size {
		panic("semaphore: released more than held")
	}
	s.next()
}

func (s *Weighted) next() {
	for len(s.waiters) > 0 && s.free >= s.waiters[0].n {
		s.free -= s.waiters[0].n
		close(s.waiters[0].ready)
		s.waiters = s.waiters[1:]
	}
}
`
