package main

import (
	"context"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/lifecycle/gen"
)

// pogo runs the command, which must exit with want, and returns what it prints.
func pogo(t *testing.T, want int, args ...string) string {
	t.Helper()
	var out, errb strings.Builder
	if code := run(t.Context(), args, &out, &errb); code != want {
		t.Fatalf("%v: exit %d, want %d\n%s%s", args, code, want, out.String(), errb.String())
	}
	return out.String()
}

const genMod = "module demo\n\ngo 1.27\n"

// genHead is a program up to where main has a ctx that ends with the stop signal.
const genHead = `package main

import (
	"context"
	"os/signal"
	"syscall"
)

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
`

// write writes files, by name and text.
func write(t *testing.T, files ...string) {
	t.Helper()
	for f := range slices.Chunk(files, 2) {
		if err := os.MkdirAll(filepath.Dir(f[0]), 0o750); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(f[0], []byte(f[1]), 0o600); err != nil { //nolint:gosec // the test's own files
			t.Fatal(err)
		}
	}
}

// TestGenVerdicts: gen says what it finds, and check -x finds the same in the model it writes.
func TestGenVerdicts(t *testing.T) {
	for _, tc := range []struct {
		name, body, tail string // of main, and after it
		code             int
		gen, check       []string // what they say
	}{
		{"waits for the stop", "\t<-ctx.Done()\n", "", 0, []string{"ok   demo.Shutdown: proven: every schedule"}, []string{"ok   Shutdown", "ok   Possible"}},
		{"polls for it", "\tfor ctx.Err() == nil {\n\t\tstep()\n\t}\n", "func step() {}\n", 0, []string{"ok   demo.Shutdown: proven: every schedule"}, nil},
		{"passes ctx on", "\tb(ctx)\n", "func b(ctx context.Context) { c(ctx) }\nfunc c(ctx context.Context) { <-ctx.Done() }\n", 0, nil, nil},
		{"passes another on", "\tb(ctx)\n", "func b(context.Context) { c(context.Background()) }\nfunc c(ctx context.Context) { <-ctx.Done() }\n", 1, nil, nil},
		{"never exits", "\t_ = ctx\n\tselect {}\n", "", 1, []string{"BUG  demo.Shutdown: the process never exits", "still waiting: main.go:13 main: select {  }"}, []string{"BUG  Shutdown"}},
		{"an unknown length", "\tc := make(chan int, 1)\n\tfor range syscall.Getpagesize() {\n\t\tc <- 1\n\t}\n\t<-ctx.Done()\n", "", 1, []string{"BUG  demo.Shutdown: the process never exits"}, []string{"BUG  Shutdown"}},
		{"asks what isn't followed", "\tc := make(chan int, 2)\n\tc <- 1\n\tif len(c) != 1 {\n\t\tselect {}\n\t}\n\t<-ctx.Done()\n", "", 1, []string{"BUG  demo.Shutdown: possible: the process never exits"}, []string{"ok   Shutdown", "BUG  Possible"}},
		{"leaves one at work", "\tgo work()\n\t<-ctx.Done()\n", "func work() {\n\tfor {\n\t\t_ = syscall.Rmdir(\"x\")\n\t}\n}\n", 0, nil, nil},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Chdir(t.TempDir())
			write(t, "go.mod", genMod, "main.go", genHead+tc.body+"}\n\n"+tc.tail)
			for i, args := range [][]string{{"gen"}, {"check", "-x", "p"}} {
				out := pogo(t, tc.code, args...)
				for _, s := range [][]string{tc.gen, tc.check}[i] {
					if !strings.Contains(out, s) {
						t.Errorf("%s: no %q in\n%s", args[0], s, out)
					}
				}
			}
		})
	}
}

// TestGenLibrary: without a func main there is nothing to model.
func TestGenLibrary(t *testing.T) {
	t.Chdir(t.TempDir())
	write(t, "go.mod", genMod, "lib.go", "package demo\n\nfunc F() {}\n")
	pogo(t, 2, "gen")
}

// TestGenFollow: a hang inside a library is found once its module is followed, by the flag or by the config.
func TestGenFollow(t *testing.T) {
	t.Chdir(t.TempDir())
	write(t, "go.mod", genMod+"\nrequire example.org/lib v0.0.0\n\nreplace example.org/lib => ./lib\n",
		"main.go", strings.Replace(genHead, "import (", "import (\n\t\"example.org/lib\"", 1)+"\t<-ctx.Done()\n\tlib.Wait()\n}\n",
		filepath.Join("lib", "go.mod"), "module example.org/lib\n\ngo 1.27\n",
		filepath.Join("lib", "lib.go"), "package lib\n\nfunc Wait() { <-make(chan int) }\n")
	pogo(t, 0, "gen")
	if out := pogo(t, 1, "gen", "--follow", "example.org/lib"); !strings.Contains(out, "lib.go:3") {
		t.Errorf("it doesn't name the library's line:\n%s", out)
	}
	pogo(t, 2, "gen", "--follow", "example.org/other")
	write(t, ".pogo.yml", "gen:\n  follow: [example.org/lib]\n")
	pogo(t, 1, "gen")
}

// TestGenSymlink: a planted p/lifecycle.p that leads to another file is replaced, not followed.
func TestGenSymlink(t *testing.T) {
	t.Chdir(t.TempDir())
	write(t, "go.mod", genMod, "main.go", "package main\n\nfunc main() {}\n")
	if err := os.Mkdir(modelDir, 0o750); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(filepath.Join("..", "main.go"), filepath.Join(modelDir, gen.ModelFile)); err != nil {
		t.Fatal(err)
	}
	pogo(t, 0, "gen")
	if src, _ := os.ReadFile("main.go"); !strings.HasPrefix(string(src), "package main") {
		t.Errorf("gen wrote through the link into main.go:\n%s", src)
	}
}

// TestGenLineComment: a //line comment that puts func main in another folder doesn't move what gen writes there.
func TestGenLineComment(t *testing.T) {
	dir := t.TempDir()
	victim, project := filepath.Join(dir, "victim", "p", "lifecycle.p"), filepath.Join(dir, "project")
	write(t, victim, "keep", filepath.Join(project, "go.mod"), genMod,
		filepath.Join(project, "main.go"), "package main\n\n//line "+filepath.Join(dir, "victim", "main.go")+":1\nfunc main() {}\n")
	t.Chdir(project)
	if out := pogo(t, 0, "gen"); !strings.HasPrefix(out, filepath.Join("p", "lifecycle.p")+"\n") {
		t.Errorf("gen wrote %q", out)
	}
	if b, err := os.ReadFile(victim); string(b) != "keep" { //nolint:gosec // the test's own files
		t.Errorf("gen wrote outside the project: %q %v", b, err)
	}
}

// TestRelTo: a path is short where the shell came to the directory by a link too, as in macOS' /var.
func TestRelTo(t *testing.T) {
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	link := filepath.Join(t.TempDir(), "link")
	if err := os.Symlink(dir, link); err != nil {
		t.Skip(err) // Windows allows it to some users only
	}
	in, out := filepath.Join("p", "a.p"), filepath.Join(filepath.Dir(dir), "b.p")
	for _, c := range []struct{ dir, file, want string }{
		{dir, filepath.Join(dir, in), in}, {link, filepath.Join(dir, in), in}, {link, filepath.Join(link, in), in}, {link, out, out},
	} {
		if got := relTo(c.dir, c.file); got != c.want {
			t.Errorf("%s in %s: %s, want %s", c.file, c.dir, got, c.want)
		}
	}
}

// TestGenCheck: gen --check tells a model that is missing or out of date, and writes nothing.
func TestGenCheck(t *testing.T) {
	t.Chdir(t.TempDir())
	write(t, "go.mod", genMod, "main.go", "package main\n\nfunc main() { c := make(chan int, 1); c <- 1 }\n")
	pogo(t, 1, "gen", "--check")
	if _, err := os.Stat(modelDir); err == nil {
		t.Error("it wrote p")
	}
	pogo(t, 0, "gen")
	pogo(t, 0, "gen", "--check")
	write(t, "main.go", "package main\n\nfunc main() { c := make(chan int, 2); c <- 1; c <- 1 }\n")
	pogo(t, 1, "gen", "--check")
	pogo(t, 1, "gen", "--check") // still
}

// TestGenStory: a bug is told by the Go lines, by gen and by check: what still waits in a hang, the last steps in a crash.
func TestGenStory(t *testing.T) {
	for _, tc := range []struct{ name, body, out, trace string }{
		{"a hang", "\tdone := make(chan int)\n\t<-ctx.Done()\n\t<-done\n}\n", "still waiting: main.go:14 main: <-done",
			"\n  the stop signal comes\n  main.go:13 main: <-ctx.Done()\n\nStill waiting:\n  main.go:14 main: <-done\n"},
		{"goroutines of one function", "\tc, end := make(chan int), make(chan int)\n\tgo wait(c, end)\n\tgo wait(c, end)\n\t<-ctx.Done()\n\t<-end\n}\n\nfunc wait(c, end chan int) {\n\t<-c\n\tend <- 1\n}\n",
			"still waiting: main.go:16 main: <-end\n     still waiting: main.go:20 wait: <-c\n     still waiting: main.go:20 wait: <-c\n", "Still waiting:\n  main.go:16 main: <-end\n"},
		{"a crash", "\tc := make(chan int)\n\tclose(c)\n\t<-ctx.Done()\n\tclose(c)\n}\n", "last: main.go:15 main: close(c) panics: close of closed channel",
			"What the program did:\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Chdir(t.TempDir())
			write(t, "go.mod", genMod, "main.go", genHead+tc.body)
			for i, args := range [][]string{{"gen"}, {"check", "-x", "--tests", "^Shutdown$", "p"}} {
				if out := pogo(t, 1, args...); !strings.Contains(out, tc.out) {
					t.Errorf("%s: no %q in\n%s", args[0], tc.out, out)
				}
				b, err := os.ReadFile(filepath.Join("pogo-out", "trace-"+[]string{"demo.Shutdown", "Shutdown"}[i]+".txt"))
				if err != nil {
					t.Fatal(err)
				}
				if !strings.Contains(string(b), tc.trace) || !strings.Contains(string(b), "The model's steps:\n") {
					t.Errorf("%s: no %q in\n%s", args[0], tc.trace, b)
				}
			}
		})
	}
}

// TestGenStops: a Ctrl-C and the memory limit end gen, which then writes nothing.
func TestGenStops(t *testing.T) {
	t.Chdir(t.TempDir())
	t.Setenv("GOMEMLIMIT", "off") // the limit of 1 MB isn't for the other tests
	write(t, "go.mod", genMod, "main.go", "package main\n\nfunc main() {}\n")
	over, cancel := context.WithCancel(t.Context())
	cancel()
	for _, tc := range []struct {
		name string
		ctx  context.Context
		args []string
		code int
		want string
	}{
		{"Ctrl-C", over, []string{"gen"}, 130, "interrupted"},
		{"over the limit", t.Context(), []string{"gen", "--set", "gen.memory=1"}, 2, "--set gen.memory=<MB> raises it"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var out, errb strings.Builder
			if code := run(tc.ctx, tc.args, &out, &errb); code != tc.code || !strings.Contains(errb.String(), tc.want) {
				t.Errorf("exit %d: %s", code, errb.String())
			}
			if _, err := os.Stat(modelDir); err == nil {
				t.Error("it wrote p")
			}
		})
	}
	pogo(t, 0, "gen", "--set", "gen.memory=0")
}
