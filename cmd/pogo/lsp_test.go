package main

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestProgramOf(t *testing.T) {
	root := t.TempDir()
	for name, text := range map[string]string{
		".git/x":                "",
		"plain/a.p":             "",
		"plain/b.p":             "",
		"plain/sub/c.p":         "",
		"plain/._a.p":           "",
		"proj/x.pproj":          "<Project><InputFiles><PFile>./PSrc/</PFile><PFile>./PTst</PFile><PFile>./Gone/</PFile></InputFiles><IncludeProject>../common/c.pproj</IncludeProject></Project>",
		"proj/PSrc/a.p":         "",
		"proj/PTst/t.p":         "",
		"proj/other/o.p":        "",
		"common/c.pproj":        "<Project><InputFiles><PFile>./PSrc/</PFile></InputFiles><IncludeProject>../proj/x.pproj</IncludeProject></Project>",
		"common/PSrc/timer.p":   "",
		"conf/.pogo.yml":        "version: \"1\"\nrun:\n  paths: [src, spec]\n  exclude: [\"src/old.p\"]\n",
		"conf/src/a.p":          "",
		"conf/src/old.p":        "",
		"conf/spec/s.p":         "",
		"all/.pogo.yml":         "version: \"1\"\nrun:\n  paths: [.]\n  exclude: [\"sub/old.p\"]\n",
		"all/a.p":               "",
		"all/sub/b.p":           "",
		"all/sub/old.p":         "",
		"parts/.pogo.yml":       "version: \"1\"\nrun:\n  paths: [p]\n",
		"parts/p/m/lifecycle.p": "//pogo:part main of main,x\n",
		"parts/p/x/lifecycle.p": "//pogo:part x of main,x\n",
		"parts/p/x/spec.p":      "",
		"tuned/.pogo.yml":       "version: \"1\"\ncheck:\n  schedules: 5\n",
		"tuned/one/a.p":         "",
		"tuned/two/b.p":         "",
		"bad/.pogo.yml":         "version: \"1\"\nnope: 1\n",
		"bad/a.p":               "",
	} {
		write(t, filepath.Join(root, name), text)
	}
	for _, c := range []struct{ file, files, dir, args string }{
		{"plain/a.p", "plain/a.p plain/b.p", "plain", "plain/a.p plain/b.p"},
		{"plain/sub/c.p", "plain/sub/c.p", "plain/sub", "plain/sub/c.p"},
		{"proj/PTst/t.p", "proj/PSrc/a.p proj/PTst/t.p common/PSrc/timer.p", "proj", "proj/PSrc proj/PTst common/PSrc"},
		{"proj/other/o.p", "proj/other/o.p", "proj/other", "proj/other/o.p"},
		{"conf/spec/s.p", "conf/src/a.p conf/spec/s.p", "conf", ""},
		{"conf/src/old.p", "conf/src/a.p conf/src/old.p", "conf/src", "conf/src/a.p conf/src/old.p"},
		{"all/a.p", "all/a.p all/sub/b.p", "all", ""},
		{"parts/p/x/spec.p", "parts/p/x/lifecycle.p parts/p/x/spec.p", "parts", "parts/p/x"},
		{"tuned/one/a.p", "tuned/one/a.p", "tuned/one", "tuned/one/a.p"},
	} {
		pr, err := programOf(filepath.Join(root, c.file))
		if err != nil {
			t.Errorf("%s: %v", c.file, err)
			continue
		}
		short := func(paths []string) string {
			var out []string
			for _, path := range paths {
				out = append(out, filepath.ToSlash(relTo(root, path)))
			}
			return strings.Join(out, " ")
		}
		if short(pr.Files) != c.files || short([]string{pr.Dir}) != c.dir || short(pr.Args) != c.args {
			t.Errorf("%s: %q in %s with %q", c.file, pr.Files, pr.Dir, pr.Args)
		}
	}
	if _, err := programOf(filepath.Join(root, "bad/a.p")); err == nil || !strings.Contains(err.Error(), "nope") {
		t.Errorf("a bad config: %v", err)
	}
}

// TestLSP starts the command as an editor does, on an example with a proof.
func TestLSP(t *testing.T) {
	file, err := filepath.Abs("../../examples/p/lock/proof.p")
	if err != nil {
		t.Fatal(err)
	}
	text, err := os.ReadFile(file) //nolint:gosec // the repo's own example
	if err != nil {
		t.Fatal(err)
	}
	uri := "file:///" + strings.TrimPrefix(filepath.ToSlash(file), "/") // file:///c:/dir on Windows
	said := talk(t,
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`,
		fmt.Sprintf(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":%q,"version":1,"text":%q}}}`, uri, text),
		fmt.Sprintf(`{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{"textDocument":{"uri":%q},"position":{"line":3,"character":17}}}`, uri),
		`{"jsonrpc":"2.0","id":3,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	)
	if n := strings.Count(said, "\r\n\r\n"); n != 3 || !strings.Contains(said, "spec OneAtATime observes eGranted, eRelease") {
		t.Errorf("%d messages: %s", n, said)
	}
	var out, usage strings.Builder
	if code := run(t.Context(), []string{"lsp", "a.p"}, &out, &usage); code != 2 || !strings.Contains(usage.String(), "an editor starts it") {
		t.Errorf("with a file: %d %s", code, usage.String())
	}
	if !slices.Contains(strings.Fields(usageText(t)), "lsp") {
		t.Error("pogo help doesn't list lsp")
	}
}

func usageText(t *testing.T) string {
	t.Helper()
	var out strings.Builder
	run(t.Context(), []string{"help"}, &out, &out)
	return out.String()
}

// TestLSPUnknownState: it knows a half-written spec with a measure.
func TestLSPUnknownState(t *testing.T) {
	const text = `event eA; measure w for W: (0); spec W observes eA { start hot state S { on eA do { goto T; } } }`
	said := talk(t,
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`,
		fmt.Sprintf(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///a.p","version":1,"text":%q}}}`, text),
		`{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///a.p"},"position":{"line":0,"character":24}}}`,
		`{"jsonrpc":"2.0","id":3,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	)
	if !strings.Contains(said, "spec W observes eA") {
		t.Error(said)
	}
}

// talk is what pogo lsp answers to an editor's messages, with nothing in its log.
func talk(t *testing.T, messages ...string) string {
	t.Helper()
	var in, out, log strings.Builder
	for _, m := range messages {
		fmt.Fprintf(&in, "Content-Length: %d\r\n\r\n%s", len(m), m)
	}
	if code := lspCmd(t.Context(), []string{"--stdio"}, strings.NewReader(in.String()), &out, &log); code != 0 || log.Len() > 0 {
		t.Fatalf("exit %d: %s", code, log.String())
	}
	return out.String()
}
