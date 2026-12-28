// Package lsp is a language server for P: errors and warnings while typing, definitions, hover, completion and an
// outline, over the Language Server Protocol.
package lsp

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"maps"
	"os"
	"regexp"
	"runtime/debug"
	"slices"
	"strings"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// Program is the files checked together with an open one.
type Program struct {
	Files []string
	Dir   string   // where to run pogo for them...
	Args  []string // ...and the paths to give it: whole ones, for the editor to find the places it prints
}

type Options struct {
	Version string
	Program func(file string) (Program, error) // the program that a file is in
	Log     io.Writer
}

// pause is how long the typing stops before the errors are looked for again.
const pause = 150 * time.Millisecond

type server struct {
	Options
	out       io.Writer
	docs      map[string]*document // the open ones, by path
	programs  map[string]*program  // by each file in them
	old       map[string]*program  // those before the files may have changed: most didn't
	published map[string][]byte    // the diagnostics last sent for a file, by path
	runTests  bool                 // the editor has the command that a test's button calls
	ready     bool                 // initialized
	stopped   bool                 // asked to shut down
}

type document struct {
	uri     string
	version int
	text    string
}

// program is a Program with its files' text, and what is known of it once that is asked for.
type program struct {
	Program
	srcs  []p.Source // nil: to be read again
	lines map[string]lines
	found *p.Analysis
}

var errExit = errors.New("exit")

// Serve answers the editor's messages on in until it says exit, in ends or ctx does. It returns nil if the editor shut
// it down in order.
func Serve(ctx context.Context, in io.Reader, out io.Writer, o Options) error {
	s := &server{Options: o, out: out, docs: map[string]*document{}, programs: map[string]*program{},
		old: map[string]*program{}, published: map[string][]byte{}}
	type incoming struct {
		m   *message
		err error
	}
	messages := make(chan incoming)
	go func() {
		r := bufio.NewReader(in)
		for {
			m, err := read(r)
			select {
			case messages <- incoming{m, err}:
			case <-ctx.Done():
				return
			}
			if err != nil {
				return
			}
		}
	}()
	timer := time.NewTimer(0)
	<-timer.C
	for {
		select {
		case <-ctx.Done():
			return ctx.Err()
		case <-timer.C:
			if err := s.guard("publishing diagnostics", s.publish); err != nil {
				return err
			}
		case in := <-messages:
			if in.err != nil {
				if errors.Is(in.err, io.EOF) && s.stopped {
					return nil
				}
				return in.err
			}
			changed, err := s.handle(in.m)
			if errors.Is(err, errExit) && s.stopped {
				return nil
			}
			if err != nil {
				return err
			}
			if changed {
				timer.Reset(pause)
			}
		}
	}
}

// guard runs f. A panic in it is logged and the server goes on: the next edit may not cause it.
func (s *server) guard(what string, f func() error) (err error) {
	defer func() {
		if r := recover(); r != nil {
			fmt.Fprintf(s.Log, "pogo lsp: %s: %v\n%s", what, r, debug.Stack())
			err = nil
		}
	}()
	return f()
}

// handle answers m, and says whether it changed what the diagnostics may be.
func (s *server) handle(m *message) (changed bool, err error) {
	switch {
	case m.Method == "exit":
		return false, errExit
	case m.Method == "": // a response: the server asks nothing
		return false, nil
	case m.ID == nil:
		err := s.guard(m.Method, func() error {
			changed = s.notify(m)
			return nil
		})
		return changed, err
	}
	reply := &message{ID: m.ID, Error: &rpcError{codeInternal, "pogo lsp failed: see its log"}}
	err = s.guard(m.Method, func() error {
		result, err := s.answer(m)
		if e, ok := errors.AsType[*rpcError](err); ok {
			reply.Error = e
			return nil
		}
		raw, err := json.Marshal(result)
		reply.Result, reply.Error = raw, nil
		return err
	})
	if err != nil {
		return false, err
	}
	return false, write(s.out, reply)
}

type documentParams struct {
	TextDocument struct {
		URI     string `json:"uri"`
		Version int    `json:"version"`
		Text    string `json:"text"`
	} `json:"textDocument"`
	Position       position `json:"position"`
	ContentChanges []struct {
		Text string `json:"text"`
	} `json:"contentChanges"`
}

func (s *server) notify(m *message) (changed bool) {
	var ps documentParams
	if err := json.Unmarshal(m.Params, &ps); err != nil && m.Params != nil {
		fmt.Fprintf(s.Log, "pogo lsp: %s: %v\n", m.Method, err)
		return false
	}
	doc, path := ps.TextDocument, pathOf(ps.TextDocument.URI)
	switch m.Method {
	case "textDocument/didOpen":
		s.docs[path] = &document{doc.URI, doc.Version, doc.Text}
		s.forget()
	case "textDocument/didChange":
		d := s.docs[path]
		if d == nil || len(ps.ContentChanges) == 0 {
			return false
		}
		d.text, d.version = ps.ContentChanges[len(ps.ContentChanges)-1].Text, doc.Version
		for _, pr := range s.programs {
			if slices.Contains(pr.Files, path) {
				pr.srcs, pr.found = nil, nil
			}
		}
	case "textDocument/didClose":
		delete(s.docs, path)
		s.forget()
	case "workspace/didChangeWatchedFiles":
		s.forget()
	default:
		return false
	}
	return true
}

func (s *server) answer(m *message) (any, error) {
	switch {
	case m.Method == "initialize":
		var ps struct {
			Options struct {
				RunTests bool `json:"runTests"`
			} `json:"initializationOptions"`
		}
		_ = json.Unmarshal(m.Params, &ps) // options of another form are none
		s.ready, s.runTests = true, ps.Options.RunTests
		return s.capabilities(), nil
	case !s.ready:
		return nil, &rpcError{codeNotInitialized, "initialize comes first"}
	case m.Method == "shutdown":
		s.stopped = true
		return nil, nil
	case s.stopped:
		return nil, &rpcError{codeInvalidRequest, "the server was asked to shut down"}
	}
	requests := map[string]func(pr *program, path string, at p.Pos) any{
		"textDocument/definition":     s.definition,
		"textDocument/hover":          s.hover,
		"textDocument/completion":     s.completion,
		"textDocument/documentSymbol": s.outline,
		"textDocument/codeLens":       s.buttons,
	}
	f := requests[m.Method]
	if f == nil {
		return nil, &rpcError{codeNoMethod, "no method " + m.Method}
	}
	var ps documentParams
	if err := json.Unmarshal(m.Params, &ps); err != nil {
		return nil, &rpcError{codeInvalidParams, err.Error()}
	}
	path := pathOf(ps.TextDocument.URI)
	if s.docs[path] == nil {
		return nil, &rpcError{codeInvalidParams, ps.TextDocument.URI + " isn't open"}
	}
	pr := s.program(path)
	return f(pr, path, pr.lines[path].pos(path, ps.Position)), nil
}

type object = map[string]any

func (s *server) capabilities() any {
	c := object{
		"positionEncoding":       "utf-16",
		"textDocumentSync":       object{"openClose": true, "change": 1}, // the whole text each time
		"definitionProvider":     true,
		"hoverProvider":          true,
		"documentSymbolProvider": true,
		"completionProvider":     object{"triggerCharacters": []string{"."}},
	}
	if s.runTests {
		c["codeLensProvider"] = object{}
	}
	return object{"capabilities": c, "serverInfo": object{"name": "pogo", "version": s.Version}}
}

// ---- programs ----

// files is the program that path is in, not looked at yet.
func (s *server) files(path string) *program {
	if pr := s.programs[path]; pr != nil {
		return pr
	}
	pr := &program{Program: Program{Files: []string{path}}}
	if saved(path) {
		found, err := s.Program(path)
		if err != nil { // it is checked alone
			fmt.Fprintln(s.Log, "pogo lsp:", err)
		} else if pr.Program = found; !slices.Contains(found.Files, path) { // not on the disk yet
			pr.Files = append(pr.Files, path)
		}
	}
	for _, f := range pr.Files {
		if s.programs[f] == nil {
			s.programs[f] = pr
		}
	}
	s.programs[path] = pr
	return pr
}

// forget has every program's files looked up and read again.
func (s *server) forget() {
	maps.Copy(s.old, s.programs)
	clear(s.programs)
}

// program is the program that path, an open file, is in, as it is now.
func (s *server) program(path string) *program {
	pr := s.files(path)
	if pr.srcs != nil {
		return pr
	}
	pr.lines = map[string]lines{}
	for _, f := range pr.Files {
		if d := s.docs[f]; d != nil {
			pr.srcs = append(pr.srcs, p.Source{Name: f, Text: d.text})
		} else if b, err := os.ReadFile(f); err == nil { //nolint:gosec // the files of the user's own program
			pr.srcs = append(pr.srcs, p.Source{Name: f, Text: string(b)})
		}
	}
	for _, src := range pr.srcs {
		pr.lines[src.Name] = linesOf(src.Text)
	}
	if old := s.old[path]; old != nil && slices.Equal(old.srcs, pr.srcs) {
		pr.found = old.found
	}
	return pr
}

func (pr *program) analysis() *p.Analysis {
	if pr.found == nil {
		pr.found = p.Analyze(pr.srcs...)
	}
	return pr.found
}

func (s *server) uri(path string) string {
	if d := s.docs[path]; d != nil {
		return d.uri
	}
	return uriOf(path)
}

// ---- diagnostics ----

type diagnostic struct {
	Range    span   `json:"range"`
	Severity int    `json:"severity"`
	Source   string `json:"source"`
	Message  string `json:"message"`
}

const severityError, severityWarning = 1, 2

// publish sends the problems of the programs that the open files are in, where they changed.
func (s *server) publish() error {
	found := map[string][]diagnostic{}
	for path := range s.published { // cleared unless there still are some
		found[path] = []diagnostic{}
	}
	done := map[*program]bool{}
	for _, path := range slices.Sorted(maps.Keys(s.docs)) {
		pr := s.program(path)
		if done[pr] {
			continue
		}
		done[pr] = true
		for _, src := range pr.srcs {
			found[src.Name] = append([]diagnostic{}, found[src.Name]...)
		}
		for _, x := range pr.analysis().Problems {
			d := diagnostic{pr.lines[x.File].span(x.Pos, x.End), severityError, "pogo", x.Msg}
			if x.Warning {
				d.Severity = severityWarning
			}
			if !slices.Contains(found[x.File], d) { // a file may be in two programs
				found[x.File] = append(found[x.File], d)
			}
		}
	}
	clear(s.old)
	for _, path := range slices.Sorted(maps.Keys(found)) {
		msg := object{"uri": s.uri(path), "diagnostics": found[path]}
		if d := s.docs[path]; d != nil {
			msg["version"] = d.version
		}
		raw, err := json.Marshal(msg)
		if err != nil {
			return err
		}
		last, sent := s.published[path]
		if bytes.Equal(last, raw) || !sent && len(found[path]) == 0 {
			continue
		}
		if s.published[path] = raw; len(found[path]) == 0 {
			delete(s.published, path)
		}
		if err := write(s.out, &message{Method: "textDocument/publishDiagnostics", Params: raw}); err != nil {
			return err
		}
	}
	return nil
}

// ---- requests ----

func (s *server) definition(pr *program, _ string, at p.Pos) any {
	def := pr.analysis().Definition(at)
	if def == nil {
		return nil
	}
	return location{s.uri(def.File), pr.lines[def.File].span(def.Pos, def.NameEnd)}
}

func (s *server) hover(pr *program, path string, at p.Pos) any {
	code, from, to := pr.analysis().Hover(at)
	if code == "" {
		return nil
	}
	fence := "```"
	for strings.Contains(code, fence) {
		fence += "`"
	}
	return object{
		"contents": object{"kind": "markdown", "value": fence + "p\n" + code + "\n" + fence},
		"range":    pr.lines[path].span(from, to),
	}
}

// The protocol's numbers for a kind, in an outline and in a list to complete from.
var symbolKinds, completionKinds = map[p.Kind]int{
	p.KindEvent: 24, p.KindType: 23, p.KindEnum: 10, p.KindElement: 22, p.KindFunction: 12, p.KindPure: 12, p.KindMachine: 5,
	p.KindSpec: 5, p.KindState: 3, p.KindHandler: 6, p.KindVariable: 13, p.KindParameter: 13, p.KindParam: 14, p.KindField: 8,
	p.KindInterface: 11, p.KindModule: 2, p.KindTest: 6, p.KindInvariant: 17, p.KindLemma: 3, p.KindProof: 3,
}, map[p.Kind]int{
	p.KindEvent: 23, p.KindType: 22, p.KindEnum: 13, p.KindElement: 20, p.KindFunction: 3, p.KindPure: 3, p.KindMachine: 7,
	p.KindSpec: 7, p.KindState: 9, p.KindVariable: 6, p.KindParameter: 6, p.KindParam: 21, p.KindField: 5, p.KindInterface: 8,
	p.KindModule: 9, p.KindTest: 2, p.KindInvariant: 12, p.KindLemma: 9, p.KindProof: 9, p.KindKeyword: 14,
}

type completionItem struct {
	Label  string `json:"label"`
	Kind   int    `json:"kind"`
	Detail string `json:"detail,omitempty"`
}

func (s *server) completion(pr *program, _ string, at p.Pos) any {
	out := []completionItem{}
	for _, c := range p.Complete(at, pr.srcs...) {
		out = append(out, completionItem{c.Label, completionKinds[c.Kind], c.Detail})
	}
	return out
}

type documentSymbol struct {
	Name           string           `json:"name"`
	Kind           int              `json:"kind"`
	Range          span             `json:"range"`
	SelectionRange span             `json:"selectionRange"`
	Children       []documentSymbol `json:"children,omitempty"`
}

func (s *server) outline(pr *program, path string, _ p.Pos) any {
	ls := pr.lines[path]
	var convert func([]*p.Symbol) []documentSymbol
	convert = func(ss []*p.Symbol) []documentSymbol {
		out := []documentSymbol{}
		for _, x := range ss {
			out = append(out, documentSymbol{x.Name, symbolKinds[x.Kind], ls.span(x.Pos, x.End), ls.span(x.Pos, x.NameEnd), convert(x.Children)})
		}
		return out
	}
	return convert(pr.analysis().Outline(path))
}

// buttons are what an editor shows above a test: commands it runs pogo with.
func (s *server) buttons(pr *program, path string, _ p.Pos) any {
	out := []object{}
	if !s.runTests || !saved(path) {
		return out
	}
	ls := pr.lines[path]
	for _, t := range pr.analysis().Tests() {
		if t.File != path {
			continue
		}
		at := ls.position(t.Pos)
		button := func(title string, flags ...string) {
			args := slices.Concat([]string{"check"}, flags, []string{"--tests", "^" + regexp.QuoteMeta(t.Name) + "$"}, pr.Args)
			out = append(out, object{"range": span{at, at}, "command": object{"title": title, "command": "pogo.run",
				"arguments": []any{object{"title": t.Name, "cwd": pr.Dir, "args": args}}}})
		}
		button("▷ Check")
		button("Check every order", "--exhaustive")
	}
	return out
}
