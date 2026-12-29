package sure

import (
	"context"
	"net"
	"net/http"
	"time"
)

type server struct{ ln net.Listener }

type worker struct{ ctx context.Context }

func noCtx() {
	use(context.Background())
	time.Sleep(time.Second)
	go func() { use(context.TODO()) }()
	ctx := context.Background()
	time.Sleep(time.Second) // want `time.Sleep ignores ctx`
	use(ctx)
}

func laterCtx(w worker) {
	time.Sleep(time.Second)
	ctx := w.ctx
	use(ctx)
}

func unnamedCtx(context.Context) { time.Sleep(time.Second) }

func hasCtx(ctx context.Context) {
	time.Sleep(time.Second) // want `time.Sleep ignores ctx`
	time.AfterFunc(time.Second, func() {
		use(context.Background()) // want `context.Background outside func main`
	})
	use(ctx)
}

func handle(_ http.ResponseWriter, r *http.Request) {
	use(context.Background()) // want `context.Background outside func main`
	_ = r
}

func (s *server) accept() {
	for {
		c, err := s.ln.Accept()
		if err != nil {
			return
		}
		go func() { _, _ = c.Read(nil) }()
	}
}

func (s *server) poll() {
	for {
		_, _ = s.ln.Accept()
	}
}

func forever[T any](f func() T) {
	for {
		f()
	}
}

func start(s *server, posts chan func(), f func()) {
	go s.accept()
	go f()
	go func() {
		for post := range posts {
			post()
		}
	}()
	go func() {
		for {
			select {
			case post := <-posts:
				post()
			case <-time.After(time.Second):
				break
			}
		}
	}()
	go func() {
	outer:
		for range 3 {
			for {
				if len(posts) == 0 {
					continue outer
				}
			}
		}
	}()
	go s.poll()                             // want `goroutine without a context.Context`
	go forever(func() error { return nil }) // want `goroutine without a context.Context`
	go func() {                             // want `goroutine without a context.Context`
		for {
			if len(posts) == 0 {
				continue
			}
			f()
		}
	}()
}

func use(context.Context) {}

func ownEnd() {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	use(ctx)
	short, stop := context.WithTimeout(context.TODO(), time.Second)
	defer stop()
	use(short)
	use(context.Background())                                // want `context.Background outside func main`
	use(context.WithValue(context.Background(), ownEnd, "")) // want `context.Background outside func main`
}
