package gen

import (
	"strings"
	"testing"
)

const skipProgram = `package main

import ("context"; "errors"; "os"; "os/signal"; "sync"; "sync/atomic"; "syscall")

var errNone = errors.New("none")

func err() error { return os.Chdir("x") }
func text() string { b, _ := os.ReadFile("x"); return string(b) }
func list() []os.DirEntry { l, _ := os.ReadDir("x"); return l }
func found() bool { _, err := os.Stat("x"); return err == nil }
func path(err error) bool { var e *os.PathError; return errors.As(err, &e) }
func says(err error) bool { if err != nil { println("no") }; return err != nil }

var slot = make(chan int, 1)
var mu sync.Mutex
var ended bool // under mu

func take() error {
	if err := err(); err != nil { return err }
	slot <- 1
	<-slot
	return nil
}

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	var over atomic.Bool
	done := make(chan int)
	go func() { <-ctx.Done(); over.Store(true); close(done); mu.Lock(); ended = true; mu.Unlock() }()
	for {
		BODY
	}
}
`

const toldProgram = `package main

import ("context"; "os"; "os/signal"; "sync"; "syscall")

type conf struct { stop bool; n int; next *conf }

var mu sync.Mutex
var kept = &conf{}
var one conf
var all = map[string]conf{}
var up = make(chan int)

func ask(n int) bool { _, err := os.Stat("x"); return err == nil && n > 0 }
func get() conf { mu.Lock(); defer mu.Unlock(); return all["x"] }
func (c conf) over() bool { return c.stop }

func work(c conf) {
	BEFORE
	for {
		LOOP
	}
}

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	done := make(chan int)
	go func() { work(conf{n: len(os.Args)}); close(done) }()
	<-ctx.Done()
	mu.Lock()
	TELL
	mu.Unlock()
	<-done
}
`

// TestToldByMain: it is main that tells a goroutine's loop to stop, and what is outside may keep that from looking.
func TestToldByMain(t *testing.T) {
	const fails, look = `if os.Chdir("x") != nil { continue }; `, "mu.Lock(); s := kept.stop; mu.Unlock(); if s { return }"
	for _, tc := range []struct{ name, want, loop, tell string }{
		{"in a field, never looked at", Possible, fails + look, "kept.stop = true"},
		{"in a new object, never looked at", Possible, fails + look, "kept = &conf{stop: true}"},
		{"looked at each round", Proven, look + "; " + fails, "kept.stop = true"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			expect(t, solve(t, program(t, strings.NewReplacer("BEFORE", "", "LOOP", tc.loop, "TELL", tc.tell).Replace(toldProgram))), tc.want)
		})
	}
}

// TestToldBy: another goroutine tells main's loop to stop, by everything that can hold the word.
func TestToldBy(t *testing.T) {
	for _, tc := range []struct{ name, is, tell, look string }{
		{"a variable", "over := false", "over = true", "mu.Lock(); s := over; mu.Unlock(); if s { return }"},
		{"a list", "list := make([]bool, 3)", "list[1] = true", "mu.Lock(); s := list[1]; mu.Unlock(); if s { return }"},
		{"what a map has", "in := map[string]bool{}", `in["x"] = true`, `mu.Lock(); s := in["x"]; mu.Unlock(); if s { return }`},
		{"how much a map has", "in := map[string]bool{}", `in["x"] = true`, "mu.Lock(); s := len(in) > 0; mu.Unlock(); if s { return }"},
		{"going over a map", "in := map[string]bool{}", `in["x"] = true`, "mu.Lock(); s := false; for range in { s = true }; mu.Unlock(); if s { return }"},
		{"a sync.Map", "var box sync.Map", `box.Store("x", 1)`, `if _, s := box.Load("x"); s { return }`},
		{"a flag that is changed", "var over atomic.Int32", "over.Store(1)", "if over.CompareAndSwap(1, 2) { return }"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			main := strings.NewReplacer("IS", tc.is, "TELL", tc.tell, "LOOK", tc.look).Replace(toldByProgram)
			expect(t, solve(t, program(t, importing(main, "sync/atomic"))), Possible)
		})
	}
}

// TestOwnObject: what another goroutine writes says stop only if the loop may read it: not in another object, nor before the loop.
func TestOwnObject(t *testing.T) {
	const asks, fails = "if ask(c.n) { return }", `if os.Chdir("x") != nil { continue }; `
	for _, tc := range []struct{ name, want, before, loop, tell string }{
		{"another has one too", Proven, "", asks, "d := conf{n: 5}; one = d"},
		{"read by a closure", Proven, "at := func() bool { return ask(c.n) }", "if at() { return }", "d := conf{n: 5}; one = d"},
		{"it is shared", Possible, "kept = &c; close(up)", fails + "mu.Lock(); s := c.stop; mu.Unlock(); if s { return }", "<-up; kept.stop = true"},
		{"it is shared and read by a closure", Possible, "kept = &c; close(up); at := func() bool { mu.Lock(); defer mu.Unlock(); return c.stop }",
			fails + "if at() { return }", "<-up; kept.stop = true"},
		{"filled each round", Possible, "", fails + "mu.Lock(); c = one; mu.Unlock(); if c.stop { return }", "one = conf{stop: true}"},
		{"filled each round from a map", Possible, "", fails + `mu.Lock(); c = all["x"]; mu.Unlock(); if c.stop { return }`, `all["x"] = conf{stop: true}`},
		{"made each round", Possible, "", fails + "mu.Lock(); d := one; mu.Unlock(); if d.stop { return }", "d := conf{stop: true}; one = d"},
		{"made each round by a method", Possible, "", fails + "if get().over() { return }", `all["x"] = conf{stop: true}`},
		{"it holds a pointer", Possible, "c.next = kept", fails + "mu.Lock(); s := c.next.stop; mu.Unlock(); if s { return }", "kept.stop = true"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			main := strings.NewReplacer("BEFORE", tc.before, "LOOP", tc.loop, "TELL", tc.tell).Replace(toldProgram)
			expect(t, solve(t, program(t, main)), tc.want)
		})
	}
}

// TestSameAnswer: what a loop asks a helper is the same each round, and so is the answer, or it is another each round.
func TestSameAnswer(t *testing.T) {
	const same, next = "for { if %s { return } }", "for ; ; day = day.AddDate(0, 0, 1) { if %s { return } }"
	for _, tc := range []struct{ name, want, loop, asks string }{
		{"asked in the loop", Bug, same, "day.Weekday() != time.Saturday"},
		{"asked by a helper", Bug, same, "one(day)"},
		{"by a helper that asks twice", Bug, same, "both(day)"},
		{"by a helper's helper", Bug, same, "far(day)"},
		{"by a closure", Bug, "is := func(d time.Time) bool { return d.Weekday() != time.Saturday }; " + same, "is(day)"},
		{"another in the loop", Proven, next, "day.Weekday() != time.Saturday"},
		{"another by a helper", Proven, next, "one(day)"},
		{"another by a helper that asks twice", Proven, next, "both(day)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			v := solve(t, program(t, strings.Replace(sameProgram, "LOOP", strings.Replace(tc.loop, "%s", tc.asks, 1), 1)))
			expect(t, v, tc.want)
			expectTook(t, v, "ends: the loop in small.search", tc.want == Proven) // and so it isn't in the model
		})
	}
}

const sameProgram = `package main

import ("context"; "os/signal"; "syscall"; "time")

func one(d time.Time) bool { return d.Weekday() != time.Saturday }
func both(d time.Time) bool { return d.Weekday() != time.Saturday && d.Weekday() != time.Sunday }
func far(d time.Time) bool { if one(d) { return true }; return false }

func search(day time.Time) { LOOP }

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	search(time.Now())
	<-ctx.Done()
}
`

const toldByProgram = `package main

import ("context"; "os"; "os/signal"; "sync"; "syscall")

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	var mu sync.Mutex
	IS
	go func() { <-ctx.Done(); mu.Lock(); TELL; mu.Unlock() }()
	for {
		if os.Chdir("x") != nil { continue }
		LOOK
	}
}
`

// TestSkips: a loop looks whether to stop, or what is outside keeps it from that, round after round.
func TestSkips(t *testing.T) {
	for _, look := range []struct{ name, does string }{
		{"the context's error", "if ctx.Err() != nil { return }"},
		{"the context", "select { case <-ctx.Done(): return; default: }"},
		{"a channel", "select { case <-done: return; default: }"},
		{"a flag", "if over.Load() { return }"},
		{"a flag under a lock", "mu.Lock(); e := ended; mu.Unlock(); if e { return }"},
		{"a choice kept", "e := false; select { case <-ctx.Done(): e = true; default: }; if e { return }"},
		{"one of two", `if e := ctx.Err() != nil || len(os.Args) > 5; e { return }`},
	} {
		for _, asks := range []struct {
			name, fails, brings string
			kind                bool // of an error: with another it fails too
		}{
			{"an error", "err() != nil", "err() == nil", false},
			{"a certain error", "errors.Is(err(), errNone)", "!errors.Is(err(), errNone)", true},
			{"a kind of error", "path(err())", "!path(err())", true},
			{"an error asked twice", "says(err())", "!says(err())", false},
			{"an error of its own function", "take() != nil", "take() == nil", false},
			{"a text", `text() == ""`, `text() != ""`, false},
			{"a list", "len(list()) == 0", "len(list()) > 0", false},
			{"whether it is there", "!found()", "found()", false},
		} {
			looks := Proven
			if asks.kind {
				looks = Possible
			}
			for _, tc := range []struct {
				name, body, want string
				ends             bool // the loop is taken to end
			}{
				{"it fails before the look", "if FAILS { continue }; LOOK", Possible, false},
				{"it fails after the look", "LOOK; if FAILS { continue }", Proven, false},
				{"it looks when it fails", "if FAILS { LOOK }", looks, !asks.kind},
				{"it ends when it fails", "if FAILS { return }; LOOK", Proven, true},
				{"it ends when it doesn't, and never looks", "if BRINGS { return }", Proven, true},
			} {
				if testing.Short() && look.name != "the context's error" && asks.name != "an error" {
					continue
				}
				t.Run(look.name+", "+asks.name+", "+tc.name, func(t *testing.T) {
					t.Parallel()
					body := strings.NewReplacer("LOOK", look.does, "FAILS", asks.fails, "BRINGS", asks.brings).Replace(tc.body)
					v := solve(t, program(t, strings.Replace(skipProgram, "BODY", body, 1)))
					expect(t, v, tc.want)
					expectTook(t, v, "ends: ", tc.ends)
				})
			}
		}
	}
}
