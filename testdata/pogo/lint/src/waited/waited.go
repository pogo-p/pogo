package waited

import "sync"

func all(n int, work func(int)) {
	sem := make(chan struct{}, 4)
	var wg sync.WaitGroup
	for i := range n {
		sem <- struct{}{}
		wg.Add(1)
		go func() {
			defer func() { <-sem; wg.Done() }()
			work(i)
		}()
	}
	wg.Wait()
}

func deferred(work func()) {
	var wg sync.WaitGroup
	defer wg.Wait()
	wg.Add(1)
	go func() { defer wg.Done(); work() }()
}

func inLiteral(work func()) func() {
	return func() {
		var wg sync.WaitGroup
		wg.Add(1)
		go func() { defer wg.Done(); work() }()
		wg.Wait()
	}
}

func neverWaits(work func()) {
	var wg sync.WaitGroup
	wg.Add(1)
	go func() { defer wg.Done(); work() }() // want `goroutine without a context.Context`
}

func waitsForAnother(work func()) {
	var a, b sync.WaitGroup
	a.Add(1)
	go func() { defer a.Done(); work() }() // want `goroutine without a context.Context`
	b.Wait()
}

func anotherWaits(work func(), done chan struct{}) {
	var wg sync.WaitGroup
	wg.Add(1)
	go func() { defer wg.Done(); work() }() // want `goroutine without a context.Context`
	go func() { wg.Wait(); close(done) }()  // want `goroutine without a context.Context`
}

func notInIt(work func()) {
	var wg sync.WaitGroup
	go work() // want `goroutine without a context.Context`
	wg.Wait()
}
