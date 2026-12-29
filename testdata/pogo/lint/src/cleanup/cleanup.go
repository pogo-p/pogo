package cleanup

import (
	"context"
	"time"
)

func use(context.Context) {}

func deferred(ctx context.Context) {
	defer use(context.Background())
	defer func() {
		sctx, cancel := context.WithTimeout(context.Background(), time.Second)
		defer cancel()
		use(sctx)
	}()
	use(context.Background()) // want `context.Background outside func main`
}

func afterStop(ctx context.Context) {
	use(context.Background()) // want `context.Background outside func main`
	<-ctx.Done()
	if ctx.Err() != nil {
		use(context.Background())
	}
}

func inSelect(ctx context.Context, work, done chan int) {
	for {
		select {
		case <-ctx.Done():
			use(context.Background())
			return
		case <-work:
			use(context.Background()) // want `context.Background outside func main`
		case <-done:
			return
		}
	}
}

type task struct{ over chan int }

func (t task) Done() chan int { return t.over }

// not a ctx that ended, and one that may not have
func other(ctx context.Context, t task) {
	<-t.Done()
	use(context.Background()) // want `context.Background outside func main`
	if ctx.Err() == nil {
		<-ctx.Done()
	} else {
		use(context.Background()) // want `context.Background outside func main`
	}
	go func() { <-ctx.Done() }()
	use(context.Background()) // want `context.Background outside func main`
}
