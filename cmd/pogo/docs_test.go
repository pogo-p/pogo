package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// example is the program in examples/p/name, its files as one.
func example(t *testing.T, name string) string {
	t.Helper()
	files, err := filepath.Glob("../../examples/p/" + name + "/*.p")
	if err != nil || len(files) == 0 {
		t.Fatalf("%s: no program (%v)", name, err)
	}
	var src strings.Builder
	for _, f := range files {
		b, err := os.ReadFile(f) //nolint:gosec // the repo's own examples
		if err != nil {
			t.Fatal(err)
		}
		src.Write(b)
	}
	return src.String()
}

// TestDocsEditorTask: the VS Code task in docs/learn-p.md finds the place and the message in what pogo prints.
func TestDocsEditorTask(t *testing.T) {
	doc, err := os.ReadFile("../../docs/learn-p.md")
	if err != nil {
		t.Fatal(err)
	}
	_, rest, _ := strings.Cut(string(doc), "```json\n")
	text, _, _ := strings.Cut(rest, "```")
	var file struct {
		Tasks []struct {
			Args           []string
			ProblemMatcher struct{ Pattern struct{ Regexp string } }
		}
	}
	if err := json.Unmarshal([]byte(text), &file); err != nil || len(file.Tasks) != 1 {
		t.Fatalf("%d tasks: %v", len(file.Tasks), err)
	}
	task := file.Tasks[0]
	re := regexp.MustCompile("(?m)" + task.ProblemMatcher.Pattern.Regexp)
	const handler = "machine Main { start state S { entry { send new M(), eGo; } } }\nmachine M { start state S { "
	for _, c := range []struct {
		name, src string
		want      []string // each problem's line, column, severity and start of its message
	}{
		{"mistakes", "machine M {\n  var data: int;\n  var keys: int;\n}\n", []string{"2:7::data is a P keyword", "3:7::keys is a P keyword"}},
		{"a bug and a warning", "event eGo;\n" + handler + "} }\n", []string{"3:25::machine M(2) can't handle event eGo", "2:40:warning:no state of M handles"}},
		{"nothing", "event eGo;\n" + handler + "ignore eGo; } }\n", nil},
	} {
		src := filepath.Join(t.TempDir(), "with space", "a.p")
		write(t, src, c.src)
		args := slices.Clone(task.Args)
		args[len(args)-1] = filepath.Dir(src) // ${fileDirname}
		var out strings.Builder
		run(t.Context(), args, &out, &out)
		var got []string
		for _, m := range re.FindAllStringSubmatch(out.String(), -1) {
			got = append(got, strings.Join(m[1:], ":"))
		}
		if len(got) != len(c.want) {
			t.Fatalf("%s: problems %q, want %q, in:\n%s", c.name, got, c.want, out.String())
		}
		for _, w := range c.want {
			if !slices.ContainsFunc(got, func(g string) bool { return strings.HasPrefix(g, src+":"+w) }) {
				t.Errorf("%s: problems %q, want %q", c.name, got, w)
			}
		}
	}
}

// TestDocsExamples: examples/p says what the README and the guides in docs quote, broken on purpose too.
func TestDocsExamples(t *testing.T) {
	quick, err := os.ReadFile("../../docs/quick-start.md")
	if err != nil {
		t.Fatal(err)
	}
	shop, lock, payment, seat := example(t, "shop"), example(t, "lock"), example(t, "payment"), example(t, "seat")
	if !strings.Contains(string(quick), "```c\n"+shop+"```") {
		t.Error("the quick start's program isn't examples/p/shop/shop.p")
	}

	check, all, verify := []string{"check"}, []string{"check", "-x"}, []string{"verify"}
	const charge, once = "      charges = charges + 1;", "      if (charges == 0) { charges = charges + 1; }"
	runVariants(t, shop, []variant{
		{"sampled", "", "", check, 0, "1000 schedules, no bug"},
		{"more schedules", "", "", []string{"check", "--set", "check.schedules=10000"}, 1, "seed 2942"},
		{"every schedule", "", "", all, 1, "customer charged twice"},
		{"fixed", charge, once, all, 0, "proven: every schedule"},
		{"proved", charge, once, verify, 0, "verified"},
		{"one trace for two rules", "", "", []string{"verify", "--dev"}, 1, "the same steps as for "},
	})
	runVariants(t, lock, []variant{
		{"lock", "", "", all, 0, "proven: every schedule"},
		{"lock proved", "", "", verify, 0, "verified"},
		{"granted twice", "defer eAcquire;", "on eAcquire do (request: (client: Client)) { send request.client, eGranted; }",
			all, 1, "two clients hold the lock"},
	})
	runVariants(t, seat, []variant{{"booked twice", "", "", all, 1, "two users booked the same seat"}})
	runVariants(t, strings.Replace(seat, "on eSaved goto Booked;", "on eSaved goto Booked;\n    on eOwner goto Taken;", 1), []variant{
		{"booked once", "      owner = request;", "      if (owner != null) { send request, eOwner, owner; return; }\n      owner = request;",
			all, 0, "proven: every schedule"},
	})
	runVariants(t, payment, []variant{
		{"payment", "", "", all, 0, "proven: every schedule"},
		{"forgotten in a crash", "on eCrash do {", "on eCrash do { paid = default(set[int]);", all, 1, "customer charged twice"},
	})
}
