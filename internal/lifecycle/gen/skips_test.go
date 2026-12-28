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
