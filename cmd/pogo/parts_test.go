package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestGenParts: a goroutine whose doings no other can tell gets a model of its own, check gives them all one verdict, and
// the models of parts that are no more go.
func TestGenParts(t *testing.T) {
	const two = `	c, d := make(chan int), make(chan int)
	go func() { <-ctx.Done(); lock(c); lock(d) }()
	go func() { <-ctx.Done(); lock(d) }()
	<-ctx.Done()
}

func lock(c chan int) {
	select {
	case c <- 1:
	default:
	}
}
`
	t.Chdir(t.TempDir())
	write(t, "go.mod", genMod, "main.go", genHead+two, filepath.Join("p", "mine", "lifecycle.p"), "// mine\n")
	pogo(t, 0, "gen")
	models, _ := filepath.Glob(filepath.Join("p", "*", "lifecycle.p"))
	if len(models) < 3 { // with mine
		t.Fatalf("models: %v", models)
	}
	if err := os.RemoveAll(filepath.Join("p", "mine")); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		args string
		want string
	}{
		{"-x p", "the whole process: proven, as each of its parts is"},
		{"p", "the whole process: tested, not proven"},
		{"-x -t Shutdown p", "the whole process: tested, not proven"},
		{"-x p/main", "wasn't checked"},
		{"-l p", "main.Shutdown"},
	} {
		if out := pogo(t, 0, append([]string{"check"}, strings.Fields(tc.args)...)...); !strings.Contains(out, tc.want) {
			t.Errorf("check %s: want %q, got:\n%s", tc.args, tc.want, out)
		}
	}
	for body, want := range map[string]string{"": "belongs to none of the parts", "//pogo:part main of main,two\n": "different models"} {
		write(t, "p/lifecycle.p", body)
		var out, errs strings.Builder
		if code := run(t.Context(), []string{"check", "p"}, &out, &errs); code != 2 || !strings.Contains(errs.String(), want) {
			t.Errorf("beside a file with %q: exit %d, want %q, got:\n%s", body, code, want, errs.String())
		}
	}
	if err := os.Remove("p/lifecycle.p"); err != nil {
		t.Fatal(err)
	}
	write(t, "main.go", genHead+"\t<-ctx.Done()\n}\n", filepath.Join("p", "mine", "lifecycle.p"), "// mine\n")
	pogo(t, 1, "gen", "--check")
	pogo(t, 0, "gen")
	if left, _ := filepath.Glob(filepath.Join("p", "*", "lifecycle.p")); len(left) != 1 || !strings.Contains(left[0], "mine") {
		t.Errorf("left of the parts: %v", left)
	}
}
