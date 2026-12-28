package gen

import (
	"slices"
	"strings"
	"testing"
	"time"
)

const resumeProgram = `package main

import ("context"; "net/http"; "os/signal"; "sync"; "syscall"; "time")

type job struct { mu sync.Mutex; left int; name string }

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	j, done := &job{left: 2, name: "a"}, make(chan int)
	srv := &http.Server{Addr: ":0"}
	go srv.ListenAndServe()
	go workers(j)
	go func() {
		for {
			j.mu.Lock()
			if j.left == 0 { j.mu.Unlock(); break }
			j.left--
			j.mu.Unlock()
		}
		close(done)
	}()
	<-ctx.Done()
	<-done
	with, cancel := context.WithTimeout(context.Background(), time.Second)
	defer cancel()
	srv.Shutdown(with)
}

// workers' part is called as the test Workers' file is
func workers(j *job) { for { j.mu.Lock(); n := j.left; j.mu.Unlock(); if n == 0 { return }; time.Sleep(time.Second) } }
`

// TestResume: with the files that a search wrote, the next one ends where it did, at once. Not so when the program changed.
func TestResume(t *testing.T) {
	ask := func(main string, workers int, from []File) (*Verdict, []File) {
		l := Limits{Workers: workers, Memory: 2 << 30, Time: time.Minute}
		for _, f := range from {
			l.From = append(l.From, f.P)
		}
		g := loaded(t, program(t, main))
		ends, err := g.Solve(t.Context(), l)
		if err != nil {
			t.Fatal(err)
		}
		work, err := g.Workers().Solve(t.Context(), l)
		if err != nil {
			t.Fatal(err)
		}
		expect(t, ends, Proven)
		return ends, g.Files(ends, work)
	}
	same := func(a, b File) bool { return a.Part == b.Part && string(a.P) == string(b.P) }
	first, files := ask(resumeProgram, 1, nil)
	if first.Rounds <= len(first.Parts) {
		t.Fatalf("only %d rounds for %d parts: nothing was brought back", first.Rounds, len(first.Parts))
	}
	if !slices.ContainsFunc(files, func(f File) bool { return f.Part == workers }) {
		t.Error("no part is called as the test Workers' file")
	}
	for _, workers := range []int{1, 4} {
		again, now := ask(resumeProgram, workers, files)
		if again.Rounds != len(again.Parts) || !slices.EqualFunc(files, now, same) {
			t.Errorf("%d workers: %d rounds for %d parts, the same files: %v", workers, again.Rounds, len(again.Parts), slices.EqualFunc(files, now, same))
		}
	}
	other := strings.Replace(resumeProgram, "left: 2", "left: 1", 1)
	want, clean := ask(other, 1, nil)
	if got, now := ask(other, 1, files); got.Rounds != want.Rounds || !slices.EqualFunc(clean, now, same) {
		t.Errorf("a changed program: %d rounds, not %d", got.Rounds, want.Rounds)
	}
	for name, change := range map[string]func(string) string{
		"cut off":        func(s string) string { return s[:len(s)/2] },
		"without a mark": func(s string) string { return strings.Replace(s, searchMark, "//", 1) },
		"broken":         func(s string) string { return strings.Replace(s, searchMark+" {", searchMark+" [", 1) },
		"edited":         func(s string) string { return strings.Replace(s, "  fun exec", "  fun  exec", 1) },
	} {
		bad := slices.Clone(files)
		bad[0].P = []byte(change(string(bad[0].P)))
		if got, now := ask(resumeProgram, 1, bad); got.Rounds != first.Rounds || !slices.EqualFunc(files, now, same) {
			t.Errorf("a file that is %s: %d rounds, not %d", name, got.Rounds, first.Rounds)
		}
	}
}
