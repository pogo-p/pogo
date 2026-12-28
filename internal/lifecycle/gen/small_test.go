package gen

import (
	"context"
	"errors"
	"maps"
	"net"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"syscall"
	"testing"
	"time"
)

// TestGranted: a proof says that it takes a write to a pipe or a connection to end.
func TestGranted(t *testing.T) {
	for name, src := range map[string]string{
		"pipe": `package main

import "os"

func main() {
	_, w, err := os.Pipe()
	if err != nil {
		return
	}
	w.Write(make([]byte, 1<<20)) // nobody reads
}
`,
		"connection": `package main

import "net"

func main() {
	c, err := net.Dial("tcp", "127.0.0.1:1")
	if err != nil {
		return
	}
	c.Write(make([]byte, 1<<20))
}
`} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			v := solve(t, program(t, src))
			expect(t, v, Proven)
			expectTook(t, v, "Write", true)
		})
	}
}

// program is the folder of a program written for the test, with the files that more has.
func program(t *testing.T, main string, more ...map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	files := map[string]string{"go.mod": "module small\n\ngo 1.27\n", "main.go": main}
	for _, m := range more {
		maps.Copy(files, m)
	}
	for name, text := range files {
		name = filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(name), 0o750); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(name, []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// importing is a program with those of the packages imported that it uses: net/http takes a while to load.
func importing(main string, pkgs ...string) string {
	for _, p := range pkgs {
		if regexp.MustCompile(`\b` + path.Base(p) + `\.`).MatchString(main) {
			main = strings.Replace(main, "package main\n", "package main\n\nimport \""+p+"\"\n", 1)
		}
	}
	return main
}

func loaded(t *testing.T, dir string, follow ...string) *Program {
	t.Helper()
	g, err := Load(dir, ".", follow...)
	if err != nil {
		t.Fatal(err)
	}
	return g
}

func verdict(t *testing.T, g *Program, workers int) *Verdict {
	t.Helper()
	v, err := g.Solve(t.Context(), Limits{Workers: workers, Memory: 2 << 30, Time: 5 * time.Minute})
	if err != nil {
		t.Fatal(err)
	}
	return v
}

func solve(t *testing.T, dir string) *Verdict {
	t.Helper()
	return verdict(t, loaded(t, dir), 1)
}

func expect(t *testing.T, v *Verdict, kind string) {
	t.Helper()
	if v.Kind != kind {
		t.Errorf("%s, not %s: %s\n%s", v.Kind, kind, v.Why, strings.Join(v.Trace, "\n"))
	}
}

// expectTook: that the verdict takes something for granted that says so, or that it doesn't.
func expectTook(t *testing.T, v *Verdict, says string, yes bool) {
	t.Helper()
	if slices.ContainsFunc(v.Took(), func(s string) bool { return strings.Contains(s, says) }) != yes {
		t.Errorf("%q is taken for granted: %v, not %v: %q", says, !yes, yes, v.Took())
	}
}

// TestNoVerdict: a part whose search came to nothing, or whose model failed, is no proof.
func TestNoVerdict(t *testing.T) {
	s := &solver{v: &Verdict{Parts: []*Part{{Kind: Proven}, {}}}}
	if s.worst(); s.v.Kind != CantTell {
		t.Errorf("one part has no verdict: %s", s.v.Kind)
	}
	s.v.Parts[1].unused = true
	if s.worst(); s.v.Kind != Proven {
		t.Errorf("one part isn't needed: %s", s.v.Kind)
	}
	for body, fails := range map[string]bool{"while (true) { i = i + 1; }": true, "assert i > 0;": false, "i = 1;": false} {
		prog, err := parse("machine M { start state S { entry { var i: int; " + body + " } } } test T [main = M]: { M };")
		if err != nil {
			t.Fatal(err)
		}
		if why := broken((&solver{}).check(t.Context(), prog, "T", 1, 0)); (why != "") != fails {
			t.Errorf("%s: %q", body, why)
		}
	}
}

// ran: the program at path goes on after a SIGTERM, or crashes. One that shouldn't gets more time to end. One that is
// served has a request then, from a client that stays.
func ran(t *testing.T, path string, bad, served bool) (hung, crashed bool) {
	t.Helper()
	const listens = 50 * time.Millisecond // to signals by then
	wait := 10 * time.Second
	if bad {
		wait = listens + 300*time.Millisecond
	}
	ctx, cancel := context.WithTimeout(t.Context(), wait)
	defer cancel()
	c := exec.CommandContext(ctx, path) //nolint:gosec // the tests' own programs
	addr := ""
	if served {
		l, err := net.Listen("tcp", "127.0.0.1:0") // a free port
		if err != nil {
			t.Fatal(err)
		}
		addr = l.Addr().String()
		_ = l.Close()
		c.Env = append(os.Environ(), "POGO_ADDR="+addr)
	}
	if err := c.Start(); err != nil {
		t.Fatal(err)
	}
	if served {
		defer request(t, addr)()
	}
	time.AfterFunc(listens, func() { _ = c.Process.Signal(syscall.SIGTERM) })
	err := c.Wait()
	var exit *exec.ExitError
	return ctx.Err() != nil, errors.As(err, &exit) && exit.ExitCode() == 2
}

// request sends the server at addr a request, once it is up.
func request(t *testing.T, addr string) (leave func()) {
	t.Helper()
	for range 200 {
		if c, err := net.Dial("tcp", addr); err == nil {
			_, _ = c.Write([]byte("GET / HTTP/1.1\r\nHost: x\r\n\r\n")) // fails if the server stopped first
			return func() { _ = c.Close() }
		}
		time.Sleep(5 * time.Millisecond)
	}
	t.Error("nobody listens at " + addr)
	return func() {}
}
