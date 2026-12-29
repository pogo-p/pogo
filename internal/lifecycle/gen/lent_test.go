package gen

import (
	"strings"
	"testing"
)

const lentProgram = `package main

import ("context"; "example.com/lib"; "net/http"; "os/signal"; "sync"; "syscall")

var _ sync.Mutex
var _ http.Handler

type source struct{ c chan int }

func (s source) Events() chan int { return s.c }

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	_ = ctx
	BODY
}
`

var lentLib = map[string]string{
	"go.mod":     "module small\n\ngo 1.27\n\nrequire example.com/lib v0.0.0\n\nreplace example.com/lib => ./lib\n",
	"lib/go.mod": "module example.com/lib\n\ngo 1.27\n",
	"lib/lib.go": `package lib

import ("net/http"; "sync")

type Doer interface{ Do() }

type Config struct { Events chan int }

type Options struct { On bool; Events chan int }

var (
	Debug   bool
	Events  chan int
	Hook    Doer
	Tracer  *Config
	Default Options
)

func Get() Config { return Config{} }

type Source interface { Events() chan int }

func New() chan int         { return nil }
func Use(chan int)          {}
func UseAny(...any)         {}
func UseAll([]chan int)     {}
func Listen(Config)         {}
func Read(func() chan int)  {}
func From(Source)           {}
func Lock(*sync.Mutex)      {}
func Join(*sync.WaitGroup)  {}
func Serve(*http.Server)    {}
func Fill(*sync.Pool)       {}

type Worker struct{}

func (Worker) Do(chan int) {}

type Option func()

type Hub struct { fs []func() }

func (*Hub) Add(func(), ...Option) {}
func (*Hub) Run(...Option)         {}

type DB struct{}

func (*DB) Exec(string, ...any) {}
`}

// TestNoArguments: two libraries that are both given nil share nothing: one has no function that the other was given.
func TestNoArguments(t *testing.T) {
	for _, tc := range []struct{ name, want, call string }{
		{"another library's object", Proven, `new(lib.DB).Exec("")`},
		{"the one that has it", Possible, "hub.Run()"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			body := "late, hub := false, new(lib.Hub); hub.Add(func() { if late { select {} } }); <-ctx.Done(); late = true; " + tc.call
			expect(t, solve(t, program(t, strings.Replace(lentProgram, "BODY", body, 1), lentLib)), tc.want)
		})
	}
}

// TestLent: a library does what it likes with a channel it has. waits: the verdict says that a wait for it was taken to end.
func TestLent(t *testing.T) {
	for _, tc := range []struct {
		name, want, body string
		waits            bool
	}{
		{"one of its own", Proven, "<-ctx.Done(); <-lib.New()", true},
		{"one of its own to send to", Proven, "<-ctx.Done(); lib.New() <- 1", true},
		{"its own or the end", Proven, "c := lib.New(); for { select { case <-ctx.Done(): return; case <-c: } }", false},
		{"its own or one nobody uses", Proven, "c, d := lib.New(), make(chan int); <-ctx.Done(); select { case <-c: case <-d: }", true},
		{"its own is closed", Possible, "if _, ok := <-lib.New(); !ok { select {} }; <-ctx.Done()", true},
		{"after its own is closed", Possible, "for range lib.New() { if ctx.Err() != nil { return } }; select {}", true},
		{"its own is never closed", Possible, "for range lib.New() {}", true},
		{"closing its own", CantTell, "<-ctx.Done(); close(lib.New())", false},

		{"received by it", Proven, "c := make(chan int); go lib.Use(c); <-ctx.Done(); c <- 1", true},
		{"sent by it", Proven, "c := make(chan int); lib.Use(c); <-ctx.Done(); <-c", true},
		{"in a list", Proven, "c := make(chan int); lib.UseAll([]chan int{c}); <-ctx.Done(); <-c", true},
		{"in its variable", Proven, "c := make(chan int); lib.Events = c; <-ctx.Done(); <-c", true},
		{"one of its own in a struct", Proven, "<-ctx.Done(); <-lib.Get().Events", true},
		{"one of its own in a list", Proven, "cs := append([]chan int{}, lib.Get().Events); <-ctx.Done(); <-cs[0]", true},
		{"as anything", Proven, "c := make(chan int); lib.UseAny(1, c); <-ctx.Done(); <-c", true},
		{"in its struct", Proven, "c := make(chan int); lib.Listen(lib.Config{Events: c}); <-ctx.Done(); <-c", true},
		{"by a function", Proven, "c := make(chan int); lib.Read(func() chan int { return c }); <-ctx.Done(); <-c", true},
		{"by a method", Proven, "c := make(chan int); lib.From(source{c}); <-ctx.Done(); <-c", true},
		{"closed by it", CantTell, "c := make(chan int); lib.Use(c); <-ctx.Done(); close(c)", false},
		{"never closed by it", Possible, "c := make(chan int); lib.Use(c); for range c {}", true},
		{"not nil", Proven, "c := make(chan int); lib.Use(c); if c == nil { select {} }; <-ctx.Done()", false},
		{"another", Bug, "c, d := make(chan int), make(chan int); lib.Use(c); <-ctx.Done(); d <- 1", false},

		{"a lock", CantTell, "var mu sync.Mutex; lib.Lock(&mu); <-ctx.Done(); mu.Lock()", false},
		{"a function in a pool", Possible, "lib.Fill(&sync.Pool{New: func() any { select {} }}); <-ctx.Done()", false},
		{"a handler in a server", Possible, "lib.Serve(&http.Server{Handler: http.HandlerFunc(func(http.ResponseWriter, *http.Request) { select {} })}); <-ctx.Done()", false},
		{"a variable of its own", Proven, "c := make(chan int, 1); if lib.Debug { c <- 1 }; if lib.Debug { <-c }; <-ctx.Done()", false},
		{"a variable of its own set", Proven, "lib.Debug = true; if !lib.Debug { select {} }; <-ctx.Done()", false},
		{"a variable of its own that may be set", Bug, "if lib.Debug { select {} }; <-ctx.Done()", false},
		{"a wait group", CantTell, "var wg sync.WaitGroup; wg.Add(1); lib.Join(&wg); <-ctx.Done(); wg.Wait()", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			v := solve(t, program(t, strings.Replace(lentProgram, "BODY", tc.body, 1), lentLib))
			expect(t, v, tc.want)
			expectTook(t, v, "a channel that a library has", tc.waits)
		})
	}
}

const handedProgram = `package main

import ("context"; "example.com/lib"; "os/signal"; "slices"; "sync"; "syscall")

type doer interface { Do(chan int) }
type maker interface { New() doer }
type makes struct{ d doer }
func (m makes) New() doer { return m.d }
var _ sync.Map
var _ = slices.Values[[]int]

type wrap struct{ doer }
type job struct{ run func(chan int) }
type closer struct{}
type idler struct{}

func (closer) Do(c chan int) { close(c) }
func (idler) Do(c chan int) {}
func closes(c chan int) { close(c) }
func idles(c chan int) {}
func call(f func(chan int), c chan int) { f(c) }
func give(f func(chan int)) func(chan int) { return f }
func do[T doer](d T, c chan int) { d.Do(c) }

var _ = lib.Use

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	c := make(chan int)
	BODY
	<-ctx.Done()
	<-c
}
`

// TestHanded: a channel goes to a function or an object's method, by every way there. Only a library's may do with it what it likes.
func TestHanded(t *testing.T) {
	for _, how := range []struct{ name, body string }{
		{"called", "go FUNC(c)"},
		{"in a variable", "f := FUNC; go f(c)"},
		{"one of two", "f := FUNC; if ctx.Err() != nil { f = FUNC }; go f(c)"},
		{"behind a pointer", "f := FUNC; p := &f; go (*p)(c)"},
		{"in a field", "j := job{FUNC}; go j.run(c)"},
		{"in a list", "for _, f := range []func(chan int){FUNC} { go f(c) }"},
		{"in an array", "var fs [2]func(chan int); fs[1] = FUNC; go fs[1](c)"},
		{"in a map", `fs := map[string]func(chan int){"a": FUNC}; go fs["a"](c)`},
		{"in a channel", "fs := make(chan func(chan int), 1); fs <- FUNC; go (<-fs)(c)"},
		{"as anything", "go any(FUNC).(func(chan int))(c)"},
		{"as an argument", "go call(FUNC, c)"},
		{"as a result", "go give(FUNC)(c)"},
		{"captured", "f := FUNC; go func() { f(c) }()"},
		{"deferred", "f := FUNC; go func() { defer f(c) }()"},
		{"a method", "go DOER.Do(c)"},
		{"of an interface", "var d doer = DOER; go d.Do(c)"},
		{"of one in a struct", "w := wrap{DOER}; go w.Do(c)"},
		{"of one in a struct as an interface", "var d doer = wrap{DOER}; go d.Do(c)"},
		{"of one asked for", "go any(DOER).(doer).Do(c)"},
		{"of a type parameter", "go do(DOER, c)"},
		{"kept", "var d doer = DOER; f := d.Do; go f(c)"},
		{"by its type", "f := doer.Do; go f(DOER, c)"},
		{"of one that is made", "var m maker = makes{DOER}; go m.New().Do(c)"},
		{"of each of a sequence", "for d := range slices.Values([]doer{DOER}) { go d.Do(c) }"},
		{"of one added to a list", "var ds []doer; ds = append(ds, DOER); go ds[0].Do(c)"},
		{"of one in a list made before", "ds := make([]doer, 1); ds[0] = DOER; go ds[0].Do(c)"},
		{"of one in a map of structs", "for _, w := range map[int]*wrap{1: {DOER}} { go w.Do(c) }"},
		{"of one in a sync.Map", "var m sync.Map; m.Store(1, DOER); d, _ := m.Load(1); go d.(doer).Do(c)"},
	} {
		for _, who := range []struct{ name, f, d, want string }{
			{"closes it", "closes", "closer{}", Proven},
			{"leaves it", "idles", "idler{}", Bug},
			{"a library's", "lib.Use", "lib.Worker{}", Proven},
		} {
			t.Run(how.name+", "+who.name, func(t *testing.T) {
				t.Parallel()
				body := strings.NewReplacer("FUNC", who.f, "DOER", who.d).Replace(how.body)
				v := solve(t, program(t, strings.Replace(handedProgram, "BODY", body, 1), lentLib))
				expect(t, v, who.want)
				expectTook(t, v, "a channel that a library has", who.name == "a library's")
			})
		}
	}
}

// TestTheirVars: what a library's variable holds nobody knows, until the program sets it.
func TestTheirVars(t *testing.T) {
	for _, tc := range []struct{ name, want, body string }{
		{"it may be nil", Bug, "<-ctx.Done(); if lib.Tracer == nil { select {} }"},
		{"it stays the same", Proven, "a := lib.Tracer; <-ctx.Done(); if a != lib.Tracer { select {} }"},
		{"it is set", Proven, "lib.Tracer = &lib.Config{}; <-ctx.Done(); if lib.Tracer == nil { select {} }"},
		{"it is set to nil", Proven, "lib.Hook = nil; <-ctx.Done(); if lib.Hook != nil { select {} }"},
		{"an object of the program's own", Bug, "lib.Hook = blocker{}; <-ctx.Done(); lib.Hook.Do()"},
		{"an object of its own", Proven, "<-ctx.Done(); if lib.Hook != nil { lib.Hook.Do() }"},
		{"Go's own is there", Proven, "<-ctx.Done(); if http.DefaultClient == nil { select {} }"},
		{"Go's own is set", Proven, "http.DefaultClient = &http.Client{}; <-ctx.Done(); if http.DefaultClient == nil { select {} }"},
		{"Go's own is set to nil", Bug, "rand.Reader = nil; <-ctx.Done(); if rand.Reader == nil { select {} }"},
		{"Go's own may be set", Proven, `if os.Chdir("x") == nil { rand.Reader = io.MultiReader() }; <-ctx.Done(); if rand.Reader == nil { select {} }`},
		{"a field of it", Bug, "<-ctx.Done(); if lib.Default.On { select {} }"},
		{"a field through a pointer", Bug, "p := &lib.Default; <-ctx.Done(); if p.On { select {} }"},
		{"a field that is set", Proven, "lib.Default.On = false; <-ctx.Done(); if lib.Default.On { select {} }"},
		{"a channel in a field", Proven, "<-ctx.Done(); <-lib.Default.Events"},
		{"a channel in a field that is set to nil", Bug, "lib.Default.Events = nil; <-ctx.Done(); <-lib.Default.Events"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			expect(t, solve(t, program(t, strings.Replace(varsProgram, "BODY", tc.body, 1), lentLib)), tc.want)
		})
	}
}

const varsProgram = `package main

import ("context"; "crypto/rand"; "example.com/lib"; "io"; "net/http"; "os"; "os/signal"; "syscall")

var _ = os.Args
var _ = http.DefaultClient
var _ = io.EOF
var _ = rand.Reader

type blocker struct{}

func (blocker) Do() { select {} }

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	_ = lib.Debug
	BODY
}
`
