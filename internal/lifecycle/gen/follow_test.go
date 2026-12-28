package gen

import (
	"strings"
	"testing"
)

const libraryMod = "module example.org/lib\n\ngo 1.27\n"

// withLibrary is a program that uses a module of its own, with the source text lib.
func withLibrary(t *testing.T, main, lib string, more ...map[string]string) string {
	t.Helper()
	return program(t, importing(main, "example.org/lib", "sync"), append(more, map[string]string{"lib/go.mod": libraryMod, "lib/lib.go": lib,
		"go.mod": "module small\n\ngo 1.27\n\nrequire example.org/lib v0.0.0\n\nreplace example.org/lib => ./lib\n"})...)
}

// client is a library whose goroutine calls a handler; GOT is what it does with it, and QUIT what Disconnect does.
const client = `package lib

import "sync"

type Handler interface{ Got() }

type Client struct {
	h    Handler
	wg   sync.WaitGroup
	mu   sync.Mutex
	once sync.Once
	quit chan int
	msgs chan int
}

func New(h Handler) *Client { return &Client{h: h, quit: make(chan int), msgs: make(chan int, 1)} }

func (c *Client) Start() { c.wg.Go(func() { GOT }) }

func (c *Client) Disconnect() { QUIT }
`

// TestFollow: what a library waits for is seen if its module is followed, and else taken to end.
func TestFollow(t *testing.T) {
	const got, quit = "c.h.Got(); <-c.quit", "c.once.Do(func() { close(c.quit) }); c.wg.Wait()"
	for _, tc := range []struct{ name, got, quit, handler, main, without, with string }{
		{"it ends", got, quit, "", "c.Start(); <-ctx.Done(); c.Disconnect()", Proven, Proven},
		{"never started", got, quit, "", "<-ctx.Done(); c.Disconnect()", Proven, Proven},
		{"the callback disconnects", got, quit, "h.c.Disconnect()", "c.Start(); <-ctx.Done(); c.Disconnect()", Proven, Bug},
		{"a callback in the call itself", "", "c.h.Got()", "h.mu.Lock(); h.mu.Unlock()", "<-ctx.Done(); h.mu.Lock(); c.Disconnect(); h.mu.Unlock()", Possible, Bug},
		{"the callback takes the library's lock", "", "c.mu.Lock(); c.h.Got(); c.mu.Unlock()", "if h.n++; h.n < 2 { h.c.Disconnect() }", "<-ctx.Done(); c.Disconnect()", Proven, Bug},
		{"nobody tells its goroutine", got, "c.wg.Wait()", "", "c.Start(); <-ctx.Done(); c.Disconnect()", Proven, Bug},
		{"it closes twice", "", "close(c.quit)", "", "<-ctx.Done(); c.Disconnect(); c.Disconnect()", Proven, Bug},
		{"a goroutine nobody waits for", "<-c.msgs", "", "", "c.Start(); <-ctx.Done(); c.Disconnect()", Proven, Proven},
	} {
		src := strings.NewReplacer("MAIN", tc.main, "HANDLER", tc.handler).Replace(`package main

import ("context"; "os/signal"; "syscall")

type handler struct {
	c  *lib.Client
	mu sync.Mutex
	n  int
}

func (h *handler) Got() { HANDLER }

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	h := &handler{}
	c := lib.New(h)
	h.c = c
	MAIN
}
`)
		dir := withLibrary(t, src, strings.NewReplacer("GOT", tc.got, "QUIT", tc.quit).Replace(client))
		for how, want := range map[string]string{"": tc.without, "example.org/lib": tc.with} {
			t.Run(tc.name+"/"+how, func(t *testing.T) {
				t.Parallel()
				if how == "" {
					expect(t, solve(t, dir), want)
					return
				}
				v := verdict(t, loaded(t, dir, how), 1)
				expect(t, v, want)
				expectTook(t, v, "example.org/lib", false)
			})
		}
	}
}

// TestFollowUnused: a module to follow that nothing uses is a mistake, and not a proof of anything.
func TestFollowUnused(t *testing.T) {
	dir := withLibrary(t, "package main\n\nfunc main() { _ = lib.New(nil) }\n", client)
	if _, err := Mains(dir, []string{"example.org/lib"}, "."); err != nil {
		t.Error(err)
	}
	if _, err := Mains(dir, []string{"example.org/other"}, "."); err == nil || !strings.Contains(err.Error(), "example.org/other") {
		t.Errorf("the error is %v", err)
	}
}

// TestFollowMessages: what protoc made of a module to follow stays a library.
func TestFollowMessages(t *testing.T) {
	dir := withLibrary(t, "package main\n\nfunc main() { _ = lib.New() }\n", "package lib\n\nimport \"example.org/lib/pb\"\n\nfunc New() *pb.Message { return &pb.Message{} }\n",
		map[string]string{"lib/pb/message.pb.go": "package pb\n\ntype Message struct{ n int }\n\nfunc (m *Message) N() int { return m.n }\n"})
	if own := loaded(t, dir, "example.org/lib").g.own; !own["example.org/lib"] || own["example.org/lib/pb"] {
		t.Errorf("read as the program's own: %v", own)
	}
}

// TestEntry: a method that the library calls by reflection is in the model once a comment names it.
func TestEntry(t *testing.T) {
	const worker = `package lib

type Worker interface { Register(any); All(...any); Run() }

func New() Worker { return nil }
`
	const says = "\n//pogo:entry Do\n"
	for _, tc := range []struct{ name, do, main, want string }{
		{"no comment", "<-a.never", "w.Register(a); <-ctx.Done(); w.Run()", Proven},
		{"it ends with its context", "<-ctx.Done()", says + "w.Register(a); <-ctx.Done(); w.Run()", Proven},
		{"it never ends", "<-a.never", says + "w.Register(a); <-ctx.Done(); w.Run()", Possible},
		{"with a lock that main takes", "a.mu.Lock(); <-a.never", says + "w.Register(a); <-ctx.Done(); a.mu.Lock()", Possible},
		{"it lets go of the lock", "a.mu.Lock(); defer a.mu.Unlock(); <-ctx.Done()", says + "w.Register(a); <-ctx.Done(); a.mu.Lock()", Proven},
		{"one of a list", "<-a.never", says + "w.All(1, a); <-ctx.Done(); w.Run()", Possible},
		{"another object, that it ends for", "<-a.never", "b := &acts{never: make(chan int)}; close(b.never)" + says + "w.Register(b); <-ctx.Done(); w.Run()", Proven},
		{"that object, and another", "<-a.never", "b := &acts{never: make(chan int)}; close(b.never)" + says + "w.Register(a); <-ctx.Done(); w.Run(); _ = b", Possible},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			expect(t, solve(t, withLibrary(t, entryProgram(tc.do, tc.main), worker)), tc.want)
		})
	}
	for name, main := range map[string]string{
		"no name":                 "\n//pogo:entry\nw.Register(a)",
		"no such method":          "\n//pogo:entry Du\nw.Register(a)",
		"no call":                 says + "_ = a",
		"not on the line above":   says + "\nw.Register(a)",
		"an object of any type":   "var x any = a; if ctx.Err() != nil { x = 1 }" + says + "w.Register(x)",
		"a call of the program's": says + "own(a)",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			_, err := Load(withLibrary(t, entryProgram("", main), worker), ".")
			if err == nil || !strings.Contains(err.Error(), saysEntry) {
				t.Errorf("the error is %v", err)
			}
		})
	}
}

func entryProgram(do, main string) string {
	return strings.NewReplacer("DO", do, "MAIN", main).Replace(`package main

import ("context"; "os/signal"; "syscall")

type in struct{ n int }

type acts struct {
	never chan int
	mu    sync.Mutex
}

func (a *acts) Do(ctx context.Context, _ in) { DO }

func own(any) {}

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	a, w := &acts{never: make(chan int)}, lib.New()
	_, _, _ = ctx, a, w
	MAIN
}
`)
}

// TestLibraryValue: a library's function calls what the library was given, whatever way it is itself called.
func TestLibraryValue(t *testing.T) {
	const keeper = `package lib

var kept func()

func Keep(f func()) { kept = f }
func Run()          { kept() }
func Runner() func() { return Run }
func Get() int        { kept(); return 0 }
func Call(f func())   { f() }

type T struct{ f func() }

func (t *T) Keep(f func()) { t.f = f }
func (t *T) Run()          { t.f() }

var (
	Default = &T{}
	Hook    = Run
	Asked   func()
)

func Ask() { Asked() }

func (t *T) All()             { kept() }
func RunDefault()             { Default.Run() }
func Try(f func()) error      { kept = f; return nil }
func After(f func()) *T       { return &T{f} }

type Box struct {
	Inner *T
	By    T
	Fn    func()
}

func NewBox() *Box { b := &Box{Inner: &T{}}; b.Fn = func() { b.Inner.Run() }; return b }
func (b *Box) Keep(f func()) { b.Inner.f, b.By.f = f, f }
`
	const keep, of, box = "lib.Keep(f); ", "x := &lib.T{}; x.Keep(f); ", "x := lib.NewBox(); x.Keep(f); "
	for _, tc := range []struct{ name, keep, main, want string }{
		{"by name", keep, "lib.Run()", Possible},
		{"one of two", keep, "g := lib.Run; if len(os.Args) > 1 { g = func() {} }; g()", Possible},
		{"an argument", keep, "do := func(g func()) { g() }; do(lib.Run)", Possible},
		{"in a list", keep, "for _, g := range []func(){lib.Run} { g() }", Possible},
		{"in a map", keep, "m := map[int]func(){1: lib.Run}; m[1]()", Possible},
		{"in a struct", keep, "s := &struct{ g func() }{lib.Run}; s.g()", Possible},
		{"in an interface", keep, "var a any = lib.Run; a.(func())()", Possible},
		{"sent", keep, "c := make(chan func(), 1); c <- lib.Run; (<-c)()", Possible},
		{"made by the library", keep, "lib.Runner()()", Possible},
		{"in a sync.Once", keep, "var o sync.Once; o.Do(lib.Run)", Possible},
		{"in a sync.Once, one of two", keep, "g := lib.Run; if len(os.Args) > 1 { g = func() {} }; var o sync.Once; o.Do(g)", Possible},
		{"in a sync.OnceFunc", keep, "sync.OnceFunc(lib.Run)()", Possible},
		{"in a goroutine that main waits for", keep, "var wg sync.WaitGroup; wg.Go(lib.Run); wg.Wait()", Possible},
		{"in one that nobody waits for", keep, "g := lib.Run; go g()", Proven},
		{"given by a value", "k := lib.Keep; if len(os.Args) > 1 { k = func(func()) {} }; k(f); ", "lib.Run()", Possible},
		{"deferred", keep + "defer lib.Run(); ", "", Possible},
		{"deferred, one of two", keep + "g := lib.Run; if len(os.Args) > 1 { g = func() {} }; defer g(); ", "", Possible},
		{"deferred in a function", keep, "func() { g := lib.Run; if len(os.Args) > 1 { g = func() {} }; defer g() }()", Possible},
		{"with a result", keep, "g := lib.Get; _ = g()", Possible},
		{"with a result, one of two", keep, "g := lib.Get; if len(os.Args) > 1 { g = func() int { return 1 } }; _ = g()", Possible},
		{"in a sync.OnceValue", keep, "_ = sync.OnceValue(lib.Get)()", Possible},
		{"given in a goroutine", "k := lib.Keep; d := make(chan int); go func() { defer close(d); k(f) }(); <-d; ", "lib.Run()", Possible},
		{"in the library's variable", keep, "lib.Hook()", Possible},
		{"in the library's variable, deferred", keep + "defer lib.Hook(); ", "", Possible},
		{"set as the library's variable", "lib.Asked = f; ", "lib.Ask()", Possible},
		{"set as the library's variable, by a value", "lib.Asked = f; ", "do := func(g func()) { g() }; do(lib.Ask)", Possible},
		{"the library's own object", "lib.Default.Keep(f); ", "lib.Default.Run()", Possible},
		{"the library's own object, by a value", "lib.Default.Keep(f); ", "g := lib.Default.Run; g()", Possible},
		{"in an object's field", box, "x.Fn()", Possible},
		{"in an object's field, by a value", box, "g := x.Fn; do := func(g func()) { g() }; do(g)", Possible},
		{"in an object's field, deferred", box + "defer x.Fn(); ", "", Possible},
		{"an object in another", box, "x.Inner.Run()", Possible},
		{"an object in another, by a value", box, "g := x.Inner.Run; g()", Possible},
		{"a part of an object", box, "x.By.Run()", Possible},
		{"an object nothing was given", "_ = f; x := lib.NewBox(); ", "x.Fn(); x.Inner.Run(); x.By.Run(); lib.Hook()", Proven},
		{"to a function, called by an object", keep, "lib.Default.All()", Possible},
		{"to an object, called by a function", "lib.Default.Keep(f); ", "lib.RunDefault()", Possible},
		{"to a function that returns an error", "_ = lib.Try(f); ", "lib.Run()", Possible},
		{"to a function that returns what has it", "x := lib.After(f); ", "x.Run()", Possible},
		{"to that, and another is called", "_ = lib.After(f); ", "lib.Run()", Proven},
		{"nothing given", "_ = f; ", "g := lib.Run; var o sync.Once; o.Do(g); g()", Proven},
		{"nothing given, deferred", "_ = f; g := lib.Run; if len(os.Args) > 1 { g = func() {} }; defer g(); ", "", Proven},
		{"given there", "", "lib.Call(f)", Possible},
		{"given there, one of two", "g := lib.Call; if len(os.Args) > 1 { g = func(func()) {} }; ", "g(f)", Possible},
		{"given there, deferred", "defer lib.Call(f); ", "", Possible},
		{"given there, deferred, one of two", "g := lib.Call; if len(os.Args) > 1 { g = func(func()) {} }; defer g(f); ", "", Possible},
		{"given there, deferred, but nothing that hangs", "_ = f; g := lib.Call; if len(os.Args) > 1 { g = func(func()) {} }; defer g(func() {}); ", "", Proven},
		{"given there, deferred in a loop", "for range 2 { defer lib.Call(f) }; ", "", Possible},
		{"given there, deferred in a loop over a function", "for range slices.Values([]int{1}) { defer lib.Call(f) }; ", "", Possible},
		{"deferred with what the variable was", "g := func() {}; defer lib.Call(g); g = f; _ = g; ", "", Proven},
		{"deferred under a lock", "_ = f; var mu sync.Mutex; mu.Lock(); defer mu.Unlock(); defer lib.Call(func() { mu.Lock(); mu.Unlock() }); ", "", Possible},
		{"deferred before a lock", "_ = f; var mu sync.Mutex; defer lib.Call(func() { mu.Lock(); mu.Unlock() }); mu.Lock(); defer mu.Unlock(); ", "", Proven},
		{"deferred and unlocked before", "_ = f; var mu sync.Mutex; mu.Lock(); defer lib.Call(func() { mu.Lock(); mu.Unlock() }); mu.Unlock(); ", "", Proven},
		{"in a goroutine, with a lock", "_ = f; var mu sync.Mutex; go lib.Call(func() { mu.Lock() }); ", "mu.Lock()", Possible},
		{"in a goroutine that lets it go", "_ = f; var mu sync.Mutex; go lib.Call(func() { mu.Lock(); mu.Unlock() }); ", "mu.Lock()", Proven},
		{"a method", of, "x.Run()", Possible},
		{"a method's value", of, "g := x.Run; g()", Possible},
		{"a method by its type", of, "g := (*lib.T).Run; g(x)", Possible},
		{"a method by an interface", of, "var r interface{ Run() } = x; r.Run()", Possible},
		{"a method, deferred", of + "defer x.Run(); ", "", Possible},
		{"a method's value, deferred", of + "g := x.Run; defer g(); ", "", Possible},
		{"a method by an interface, deferred", of + "var r interface{ Run() } = x; defer r.Run(); ", "", Possible},
		{"a method in a sync.Once", of, "var o sync.Once; o.Do(x.Run)", Possible},
		{"a method of another", of, "var y lib.T; y.Keep(func() {}); g := y.Run; g()", Proven},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			main := "package main\n\nimport (\"context\"; \"os/signal\"; \"sync/atomic\"; \"syscall\")\n\nfunc main() {\n\tctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)\n" +
				"\tdefer stop()\n\tvar later atomic.Bool\n\tnever := make(chan int)\n\tf := func() { if later.Load() { <-never } }\n\t" + tc.keep + "later.Store(true); <-ctx.Done()\n\t" + tc.main + "\n}\n"
			expect(t, solve(t, withLibrary(t, importing(main, "os", "slices"), keeper)), tc.want)
		})
	}
}
