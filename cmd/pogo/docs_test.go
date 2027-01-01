package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// example is the program in the directory dir of examples, its files as one.
func example(t *testing.T, dir string) string {
	t.Helper()
	files, err := filepath.Glob("../../examples/" + dir + "/*.p")
	if err != nil || len(files) == 0 {
		t.Fatalf("%s: no program (%v)", dir, err)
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

// TestCodeExamples: the models of the Go examples are proven, and fail without what examples/README.md says to take out.
func TestCodeExamples(t *testing.T) {
	checkout, events, cache := example(t, "checkout/model"), example(t, "events/model"), example(t, "cache/model")
	all := []string{"check", "-x"}
	const proven = "proven: every schedule"
	runVariants(t, checkout, []variant{
		{"checkout", "", "", all, 0, proven},
		{"no key for the provider", "if (!charged) {", "if (true) {", all, 1, "the customer paid twice"},
	})
	const retry, done = "      if (failed && e.tries < maxTries) { send queue, eRetry, e; }\n", "      send queue, eDone, e;\n"
	runVariants(t, events, []variant{
		{"events", "", "", all, 0, proven},
		{"done before retry", retry + done, done + retry, all, 1, "handled before an earlier one"},
		{"no busy accounts", "if (!(e.account in busy)) {", "if (true) {", all, 1, "BUG  oneAccount"}, // of either rule, whichever the search finds first
		{"no retry", retry, "", all, 1, "BUG  oneAccount"},
	})
	const invalidate = "      has = false;\n      loading = 0;\n"
	runVariants(t, cache, []variant{
		{"cache", "", "", all, 0, proven},
		{"the load stays", invalidate, "      has = false;\n", all, 1, "returned the old value"},
		{"an old load is kept", "if (loading == l.load) {", "if (true) {", all, 1, "returned the old value"},
	})
}

// TestCodeExamplesGo: the tests of the Go examples pass, which are modules of their own.
func TestCodeExamplesGo(t *testing.T) {
	for _, dir := range []string{"cache", "events", "checkout"} {
		t.Run(dir, func(t *testing.T) {
			if dir == "checkout" && testing.Short() {
				t.Skip("builds the example's dependencies")
			}
			cmd := exec.CommandContext(t.Context(), "go", "test", "./...")
			cmd.Dir = "../../examples/" + dir
			if out, err := cmd.CombinedOutput(); err != nil {
				t.Errorf("%v\n%s", err, out)
			}
		})
	}
}

// TestEditorPattern: the VS Code extension finds the place and the message in what pogo prints.
func TestEditorPattern(t *testing.T) {
	// the problem matcher in pogo-lsp's vscode/package.json
	re := regexp.MustCompile(`(?m)^(?:pogo: |BUG +\S+ )?(.+?\.p):(\d+):(\d+): (?:(warning): )?(.*)$`)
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
		var out strings.Builder
		run(t.Context(), []string{"check", "-x", filepath.Dir(src)}, &out, &out)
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
	shop, lock, payment, seat := example(t, "p/shop"), example(t, "p/lock"), example(t, "p/payment"), example(t, "p/seat")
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
		{"stopped by the assert", "", "", []string{"verify", "--dev"}, 1, "no counterexample for invariant chargedOnce"},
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
