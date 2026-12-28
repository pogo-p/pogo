package gen

import "testing"

// TestOnce: a sync.Once is left out of the model only if nothing that may run in it matters.
func TestOnce(t *testing.T) {
	for _, tc := range []struct{ name, src, want string }{
		{"nothing runs before what matters", "var o sync.Once; o.Do(func() {}); o.Do(func() { close(c) }); <-c", Bug},
		{"the same in a struct", "s := &struct{ o sync.Once }{}; s.o.Do(func() {}); s.o.Do(func() { close(c) }); <-c", Bug},
		{"two of them", "var o, p sync.Once; o.Do(func() {}); p.Do(func() { close(c) }); <-c", Proven},
		{"by a pointer", "var o, p sync.Once; q := &p; if len(os.Args) > 1 { q = &o }; o.Do(func() {}); p.Do(func() {}); q.Do(func() { close(c) }); <-c", Bug},
		{"by a function", "var o sync.Once; do := func(o *sync.Once, f func()) { o.Do(f) }; do(&o, func() {}); do(&o, func() { close(c) }); <-c", Bug},
		{"only what nobody can tell", "var o sync.Once; n := 0; for range 3 { go o.Do(func() { n++ }) }; o.Do(func() { n++ }); <-ctx.Done()", Proven},
		{"it hangs in there", "var o sync.Once; go o.Do(func() { <-c }); <-ctx.Done(); o.Do(func() {})", Bug},
		{"in itself", "var o sync.Once; <-ctx.Done(); o.Do(func() { o.Do(func() {}) })", Bug},
		{"in itself by a function", "var o sync.Once; var f func(); n := 0; f = func() { o.Do(func() { if n++; n < 2 { f() } }) }; <-ctx.Done(); f()", Bug},
		{"OnceFunc in itself", "var f func(); f = sync.OnceFunc(func() { f() }); <-ctx.Done(); f()", Bug},
		{"one in the other", "var o, p sync.Once; go o.Do(func() { p.Do(func() {}) }); <-ctx.Done(); o.Do(func() { p.Do(func() {}) })", Proven},
		{"each in the other", "var o, p sync.Once; go func() { o.Do(func() { p.Do(func() {}) }); close(c) }(); p.Do(func() { o.Do(func() {}) }); <-c", Bug},
		{"a mutex around it and in it", "var o sync.Once; var mu sync.Mutex; go func() { mu.Lock(); o.Do(func() {}); mu.Unlock(); close(c) }(); o.Do(func() { mu.Lock(); mu.Unlock() }); <-c", Bug},
		{"a mutex only in it", "var o sync.Once; var mu sync.Mutex; go func() { o.Do(func() {}); close(c) }(); o.Do(func() { mu.Lock(); mu.Unlock() }); <-c", Proven},
		{"it goes round for ever", "var o sync.Once; <-ctx.Done(); o.Do(func() { for {} })", Bug},
		{"it ends the process", "var o sync.Once; o.Do(func() { os.Exit(0) }); <-c", Proven},
		{"it panics", "var o sync.Once; o.Do(func() { panic(1) })", Bug},
		{"an array of no locks", "type t struct { _ [0]sync.Mutex; mu sync.Mutex }; var x t; x.mu.Lock(); x = t{}; x.mu.Lock(); <-ctx.Done()", Proven},
		{"an array of one", "type t struct { mu [1]sync.Mutex }; var x t; x.mu[0].Lock(); <-ctx.Done(); x.mu[0].Lock()", Bug},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			main := "package main\n\nimport (\"context\"; \"os/signal\"; \"syscall\")\n\nfunc main() {\n\tctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)\n" +
				"\tdefer stop()\n\tc := make(chan int)\n\t_, _ = ctx, c\n\t" + tc.src + "\n}\n"
			expect(t, solve(t, program(t, importing(main, "os", "sync"))), tc.want)
		})
	}
}
