// Package iter is the library's, short: Pull runs seq beside its caller, one of the two at a time.
package iter

import real "iter"

func Pull[V any](seq real.Seq[V]) (next func() (V, bool), stop func()) {
	on, out := make(chan bool), make(chan bool)
	var v, none V
	begun, over := false, false
	run := func() {
		if <-on {
			seq(func(x V) bool {
				v = x
				out <- true
				return <-on
			})
		}
		over = true
		out <- false
	}
	next = func() (V, bool) {
		if over {
			return none, false
		}
		if !begun {
			begun = true
			go run()
		}
		on <- true
		if <-out {
			return v, true
		}
		return none, false
	}
	stop = func() {
		if over {
			return
		}
		if !begun {
			over = true
			return
		}
		on <- false
		<-out
	}
	return next, stop
}

func Pull2[K, V any](seq real.Seq2[K, V]) (next func() (K, V, bool), stop func()) {
	type both struct {
		k K
		v V
	}
	one, stop := Pull(func(yield func(both) bool) {
		seq(func(k K, v V) bool { return yield(both{k, v}) })
	})
	return func() (K, V, bool) {
		b, ok := one()
		return b.k, b.v, ok
	}, stop
}
