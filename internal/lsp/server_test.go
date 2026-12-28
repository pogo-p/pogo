package lsp

import (
	"bufio"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// editor talks to a server as an editor does.
type editor struct {
	t     *testing.T
	to    io.Writer
	from  chan *message
	id    int
	ended chan error
	log   *strings.Builder
}

func start(t *testing.T, o Options) *editor {
	t.Helper()
	in, to := io.Pipe()
	from, out := io.Pipe()
	e := &editor{t: t, to: to, from: make(chan *message, 100), ended: make(chan error, 1), log: &strings.Builder{}}
	o.Log = e.log
	go func() { e.ended <- Serve(t.Context(), in, out, o); _ = out.Close() }()
	go func() {
		r := bufio.NewReader(from)
		for {
			m, err := read(r)
			if err != nil {
				close(e.from)
				return
			}
			e.from <- m
		}
	}()
	return e
}

func (e *editor) send(m *message, params any) {
	e.t.Helper()
	raw, err := json.Marshal(params)
	if err != nil {
		e.t.Fatal(err)
	}
	m.Params = raw
	if err := write(e.to, m); err != nil {
		e.t.Fatal(err)
	}
}

func (e *editor) notify(method string, params any) {
	e.t.Helper()
	e.send(&message{Method: method}, params)
}

func (e *editor) next() *message {
	e.t.Helper()
	select {
	case m, ok := <-e.from:
		if !ok {
			e.t.Fatal("the server closed its output")
		}
		return m
	case <-time.After(20 * time.Second):
		e.t.Fatal("no message")
		return nil
	}
}

// ask sends a request and returns its result, as JSON, or its error.
func (e *editor) ask(method string, params any) (string, *rpcError) {
	e.t.Helper()
	e.id++
	id := json.RawMessage(fmt.Sprint(e.id))
	e.send(&message{ID: &id, Method: method}, params)
	for {
		if m := e.next(); m.ID != nil {
			if string(*m.ID) != string(id) {
				e.t.Fatalf("answer to %s, not %s", *m.ID, id)
			}
			return string(m.Result), m.Error
		}
	}
}

type published struct {
	URI         string
	Version     int
	Diagnostics []diagnostic
}

func (e *editor) diagnostics() published {
	e.t.Helper()
	m := e.next()
	if m.Method != "textDocument/publishDiagnostics" {
		e.t.Fatalf("got %+v", m)
	}
	var ps published
	if err := json.Unmarshal(m.Params, &ps); err != nil {
		e.t.Fatal(err)
	}
	return ps
}

func (e *editor) open(uri, text string) {
	e.t.Helper()
	e.notify("textDocument/didOpen", object{"textDocument": object{"uri": uri, "languageId": "p", "version": 1, "text": text}})
}

func (e *editor) change(uri string, version int, text string) {
	e.t.Helper()
	e.notify("textDocument/didChange", object{"textDocument": object{"uri": uri, "version": version}, "contentChanges": []object{{"text": text}}})
}

func at(uri string, line, character int) object {
	return object{"textDocument": object{"uri": uri}, "position": position{line, character}}
}

// beside is the program of all the files in a directory.
func beside(file string) (Program, error) {
	files, err := filepath.Glob(filepath.Join(filepath.Dir(file), "*.p"))
	return Program{Files: files, Dir: filepath.Dir(file), Args: []string{"."}}, err
}

func TestSession(t *testing.T) {
	dir := filepath.Join(t.TempDir(), "with space é")
	if err := os.MkdirAll(dir, 0o750); err != nil {
		t.Fatal(err)
	}
	const events = "// what M sends\nevent eGo: int;\n"
	const machine = "machine M {\n  start state S {\n    entry {\n      print \"é😀\"; send this, eGo, 1;\n    }\n    ignore eGo;\n  }\n}\ntest t [main=M]: { M };\n"
	other, main := filepath.Join(dir, "events.p"), filepath.Join(dir, "m.p")
	for path, text := range map[string]string{other: events, main: machine} {
		if err := os.WriteFile(path, []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	e := start(t, Options{Version: "1", Program: beside})
	if _, err := e.ask("textDocument/hover", at(uriOf(main), 0, 0)); err == nil || err.Code != codeNotInitialized {
		t.Fatalf("before initialize: %v", err)
	}
	if got, err := e.ask("initialize", object{"initializationOptions": object{"runTests": true}}); err != nil || !strings.Contains(got, `"positionEncoding":"utf-16"`) {
		t.Fatalf("%s %v", got, err)
	}
	e.notify("initialized", object{})
	uri := strings.Replace(uriOf(main), "m.p", "%6D.p", 1) // an editor's own way to write it
	e.open(uri, machine)

	want := func(method string, params any, want string) {
		t.Helper()
		if got, err := e.ask(method, params); err != nil || got != want {
			t.Errorf("%s: %v\n got %s\nwant %s", method, err, got, want)
		}
	}
	want("textDocument/definition", at(uri, 3, 33), `{"uri":"`+uriOf(other)+`","range":{"start":{"line":1,"character":6},"end":{"line":1,"character":9}}}`)
	want("textDocument/hover", at(uri, 3, 33), `{"contents":{"kind":"markdown","value":"`+"```p\\n// what M sends\\nevent eGo: int;\\n```"+`"},"range":{"start":{"line":3,"character":30},"end":{"line":3,"character":33}}}`)
	want("textDocument/hover", at(uri, 6, 0), "null")
	if got, err := e.ask("textDocument/completion", at(uri, 5, 11)); err != nil || !strings.Contains(got, `{"label":"eGo","kind":23,"detail":"event eGo: int;"}`) {
		t.Errorf("completion: %s %v", got, err)
	}
	if got, err := e.ask("textDocument/documentSymbol", at(uri, 0, 0)); err != nil || !strings.HasPrefix(got, `[{"name":"M","kind":5,"range":{"start":{"line":0,"character":8},"end":{"line":7,"character":1}}`) {
		t.Errorf("outline: %s %v", got, err)
	}
	if got, err := e.ask("textDocument/codeLens", at(uri, 0, 0)); err != nil || !strings.Contains(got, `"args":["check","--tests","^t$","."]`) || !strings.Contains(got, `"line":8,`) {
		t.Errorf("buttons: %s %v", got, err)
	}
	if _, err := e.ask("textDocument/rename", at(uri, 0, 0)); err == nil || err.Code != codeNoMethod {
		t.Errorf("rename: %v", err)
	}

	// two errors in the open file, after a character of two units
	e.change(uri, 2, strings.Replace(strings.Replace(machine, "eGo, 1", "eGone, 1", 1), "ignore eGo;", "ignore eGo; exit { x = 1; }", 1))
	ps := e.diagnostics()
	if ps.URI != uri || ps.Version != 2 || len(ps.Diagnostics) != 2 {
		t.Fatalf("%+v", ps)
	}
	if d := ps.Diagnostics[0]; d.Message != "unknown name eGone" || d.Severity != severityError || d.Range != (span{position{3, 30}, position{3, 35}}) {
		t.Errorf("%+v", d)
	}
	// the event is there once more, in a file that isn't open: its error goes, the other stays
	if err := os.WriteFile(other, []byte(events+"event eGone: int;\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	e.notify("workspace/didChangeWatchedFiles", object{"changes": []object{}})
	if ps := e.diagnostics(); len(ps.Diagnostics) != 1 {
		t.Errorf("%+v", ps)
	}
	// an error in the other file is shown there, and goes when the program is closed
	if err := os.WriteFile(other, []byte(events+"event eGone: in;\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	e.notify("workspace/didChangeWatchedFiles", object{"changes": []object{}})
	if ps := e.diagnostics(); ps.URI != uriOf(other) || len(ps.Diagnostics) != 1 {
		t.Errorf("%+v", ps)
	}
	e.notify("textDocument/didClose", object{"textDocument": object{"uri": uri}})
	for range 2 {
		if ps := e.diagnostics(); len(ps.Diagnostics) != 0 {
			t.Errorf("%+v", ps)
		}
	}

	// a document that was never saved
	e.open("untitled:Untitled-1", "machine M { }\n")
	if ps := e.diagnostics(); ps.URI != "untitled:Untitled-1" || len(ps.Diagnostics) != 1 {
		t.Errorf("%+v", ps)
	}
	if got, err := e.ask("shutdown", nil); err != nil || got != "null" {
		t.Errorf("shutdown: %s %v", got, err)
	}
	e.notify("exit", nil)
	if err := <-e.ended; err != nil {
		t.Error(err)
	}
	if e.log.Len() > 0 {
		t.Errorf("log: %s", e.log)
	}
}

func TestEnds(t *testing.T) {
	for _, c := range []struct{ in, want string }{
		{"", "EOF"},
		{"Content-Length: 5\r\n\r\n{}", "unexpected EOF"},
		{"Content-Length: 99999999999\r\n\r\n", "bad Content-Length"},
		{"Content-Length: -1\r\n\r\n", "bad Content-Length"},
		{"hello\r\n", "not a header"},
		{"X: 1\r\n\r\n", "without Content-Length"},
		{"Content-Length: 1\r\n\r\n{", "unexpected end of JSON input"},
		{"Content-Length: 17\r\n\r\n{\"method\":\"exit\"}", "exit"},
	} {
		err := Serve(t.Context(), strings.NewReader(c.in), io.Discard, Options{Log: io.Discard})
		if err == nil || !strings.Contains(err.Error(), c.want) {
			t.Errorf("%q: %v, want %s", c.in, err, c.want)
		}
	}
}

func TestPanicIsAnswered(t *testing.T) {
	e := start(t, Options{Program: func(string) (Program, error) { panic("no") }})
	_, _ = e.ask("initialize", nil)
	uri := "file:///a.p"
	if windows {
		uri = "file:///c:/a.p"
	}
	e.open(uri, "")
	if _, err := e.ask("textDocument/hover", at(uri, 0, 0)); err == nil || err.Code != codeInternal {
		t.Errorf("%v", err)
	}
	if got, err := e.ask("shutdown", nil); err != nil || got != "null" {
		t.Errorf("after it: %s %v", got, err)
	}
	if !strings.Contains(e.log.String(), "no") {
		t.Errorf("log: %q", e.log)
	}
}

func TestProgramError(t *testing.T) {
	e := start(t, Options{Program: func(string) (Program, error) { return Program{}, errors.New("a bad config") }})
	_, _ = e.ask("initialize", nil)
	e.open("file:///a.p", "machine M { }\n")
	if ps := e.diagnostics(); len(ps.Diagnostics) != 1 {
		t.Errorf("%+v", ps)
	}
}

// TestSaved: a file saved as it was, which the editor also tells of, isn't analysed again; a change is.
func TestSaved(t *testing.T) {
	path := filepath.Join(t.TempDir(), "a.p")
	if err := os.WriteFile(path, []byte("event eGo;\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	s := &server{Options: Options{Program: beside}, docs: map[string]*document{path: {text: "event eGo;\n"}},
		programs: map[string]*program{}, old: map[string]*program{}}
	first := s.program(path).analysis()
	s.forget()
	if s.forget(); s.program(path).analysis() != first {
		t.Error("analysed again")
	}
	s.docs[path].text = "event eGone;\n"
	if s.forget(); s.program(path).analysis() == first {
		t.Error("a change was missed")
	}
}

func TestPlaces(t *testing.T) {
	ls := linesOf("ab\r\né😀x\n")
	for _, c := range []struct{ line, col, unit int }{{1, 1, 0}, {1, 3, 2}, {2, 1, 0}, {2, 3, 1}, {2, 7, 3}, {2, 8, 4}, {3, 1, 0}} {
		pos := p.Pos{File: "a", Line: c.line, Col: c.col}
		want := position{c.line - 1, c.unit}
		if got := ls.position(pos); got != want {
			t.Errorf("%v: %v, want %v", pos, got, want)
		}
		if got := ls.pos("a", want); got != pos {
			t.Errorf("%v: %v, want %v", want, got, pos)
		}
	}
	if got := ls.pos("a", position{9, 9}); got != (p.Pos{File: "a", Line: 10, Col: 1}) {
		t.Errorf("past the end: %v", got)
	}
	for uri, want := range map[string]string{"file:///a%20b/c.p": "/a b/c.p", "untitled:x": "untitled:x", "file://localhost/a.p": "/a.p"} {
		if got := pathOf(uri); got != filepath.FromSlash(want) && !windows {
			t.Errorf("%s: %s", uri, got)
		}
	}
}
