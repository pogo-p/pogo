package memory

import (
	"context"
	"fmt"
	"runtime/metrics"
	"time"
)

// Within is what f returns, or an error once ctx ends or the process holds more than twice limit bytes (0: any): its searches
// stop at limit, the rest of f looks at neither and then runs on until the process exits.
func Within[T any](ctx context.Context, limit uint64, setting string, f func() (T, error)) (T, error) {
	type result struct {
		v   T
		err error
	}
	var none T
	done := make(chan result, 1)
	go func() {
		v, err := f()
		done <- result{v, err}
	}()
	tick := time.NewTicker(50 * time.Millisecond)
	defer tick.Stop()
	for {
		if limit > 0 && held()/2 > limit {
			return none, fmt.Errorf("stopped at the memory limit, %d MB: --set %s=<MB> raises it", limit>>20, setting)
		}
		select {
		case r := <-done:
			return r.v, r.err
		case <-ctx.Done():
			return none, ctx.Err()
		case <-tick.C:
		}
	}
}

// held is the memory the Go runtime holds from the system, in bytes.
func held() uint64 {
	s := []metrics.Sample{{Name: "/memory/classes/total:bytes"}, {Name: "/memory/classes/heap/released:bytes"}}
	metrics.Read(s)
	return s[0].Value.Uint64() - s[1].Value.Uint64()
}
