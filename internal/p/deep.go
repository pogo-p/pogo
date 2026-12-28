package p

// hopEvery is how many recursion levels share one goroutine. Go caps a goroutine's stack at 1 GB, so deeper
// recursion (calls, nested statements, long operator chains) moves to a fresh goroutine: depth costs memory only.
const hopEvery = 1000

// deeper runs f one recursion level below *depth, on a fresh goroutine every hopEvery levels.
func deeper[T any](depth *int, f func() T) T {
	*depth++
	defer func() { *depth-- }()
	if *depth%hopEvery != 0 {
		return f()
	}
	return onNewStack(f)
}

// deep is deeper for a walk with no result.
func deep(depth *int, f func()) { deeper(depth, func() struct{} { f(); return struct{}{} }) }

// onNewStack runs f on a new goroutine and waits; f's panic is re-raised here, so unwinding works as before.
func onNewStack[T any](f func() T) (v T) {
	var rec any
	done := make(chan struct{})
	go func() {
		defer close(done)
		defer func() { rec = recover() }()
		v = f()
	}()
	<-done
	if rec != nil {
		panic(rec)
	}
	return v
}
