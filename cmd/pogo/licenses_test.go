package main

import (
	"flag"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

var writeLicences = flag.Bool("licenses.write", false, "write licenses.txt again")

// TestLicences: licenses.txt has the licence of every Go module in a release binary, and version --licenses prints it.
func TestLicences(t *testing.T) {
	want := moduleLicences(t)
	if *writeLicences {
		if err := os.WriteFile("licenses.txt", []byte(want), 0o644); err != nil { //nolint:gosec // a committed text file
			t.Fatal(err)
		}
		return
	}
	if licences != want {
		t.Error("licenses.txt is out of date: run `mise run dev-licenses` and commit the result")
	}
	var out, errb strings.Builder
	if code := run(t.Context(), []string{"version", "--licenses"}, &out, &errb); code != 0 {
		t.Fatalf("exit %d: %s", code, errb.String())
	}
	if !strings.HasPrefix(out.String(), licences) {
		t.Errorf("version --licenses doesn't start with licenses.txt: %.200q", out.String())
	}
}

// moduleLicences is the licence files of the modules cmd/pogo links on any released platform, equal texts once.
func moduleLicences(t *testing.T) string {
	t.Helper()
	dirs := map[string]string{} // by module path
	for _, goos := range []string{"linux", "darwin", "windows"} {
		cmd := exec.CommandContext(t.Context(), "go", "list", "-deps",
			"-f", "{{with .Module}}{{if not .Main}}{{.Path}}\t{{.Dir}}{{end}}{{end}}", ".")
		cmd.Env = append(os.Environ(), "GOOS="+goos, "CGO_ENABLED=0")
		cmd.Stderr = t.Output()
		list, err := cmd.Output()
		if err != nil {
			t.Fatal(err)
		}
		for l := range strings.Lines(string(list)) {
			if mod, dir, ok := strings.Cut(strings.TrimSpace(l), "\t"); ok {
				dirs[mod] = dir
			}
		}
	}

	if dirs["golang.org/x/sync"] == "" {
		t.Fatal("no golang.org/x/sync, whose licence stands for Go's own: name another golang.org/x module here")
	}

	var texts []string
	users := map[string][]string{} // by licence text
	for _, mod := range slices.Sorted(maps.Keys(dirs)) {
		var text strings.Builder
		for _, name := range []string{"LICENSE", "NOTICE", "PATENTS"} {
			b, err := os.ReadFile(filepath.Join(dirs[mod], name)) //nolint:gosec // the module cache
			if err != nil && (name == "LICENSE" || !os.IsNotExist(err)) {
				t.Fatalf("%s: %v", mod, err)
			}
			if len(b) > 0 {
				text.WriteString("\n" + strings.TrimSpace(string(b)) + "\n")
			}
		}
		if users[text.String()] == nil {
			texts = append(texts, text.String())
		}
		users[text.String()] = append(users[text.String()], mod)
	}

	var out strings.Builder
	out.WriteString("pogo is built with Go, whose licence is that of the golang.org/x modules, and with these modules.\n")
	for _, text := range texts {
		out.WriteString("\n==== " + strings.Join(users[text], ", ") + " ====\n" + text)
	}
	return out.String() + "\n" // cvc5's follow
}
