package lsp

import (
	"net/url"
	"path/filepath"
	"runtime"
	"strings"
	"unicode/utf16"
	"unicode/utf8"

	"github.com/pogo-p/pogo/internal/p"
)

// position is a place as the protocol has it: from 0, the character in UTF-16 units.
type position struct {
	Line      int `json:"line"`
	Character int `json:"character"`
}

type span struct {
	Start position `json:"start"`
	End   position `json:"end"`
}

type location struct {
	URI   string `json:"uri"`
	Range span   `json:"range"`
}

// lines are a file's lines, to convert places in it.
type lines []string

func linesOf(text string) lines { return strings.Split(text, "\n") }

func (ls lines) line(n int) string {
	if n < 0 || n >= len(ls) {
		return ""
	}
	return strings.TrimSuffix(ls[n], "\r")
}

// position is where pos, which counts bytes from 1, is for the editor.
func (ls lines) position(pos p.Pos) position {
	line := ls.line(pos.Line - 1)
	n := 0
	for _, r := range line[:max(0, min(pos.Col-1, len(line)))] {
		n += utf16.RuneLen(r)
	}
	return position{max(pos.Line-1, 0), n}
}

func (ls lines) span(from, to p.Pos) span { return span{ls.position(from), ls.position(to)} }

// pos is where at is in file.
func (ls lines) pos(file string, at position) p.Pos {
	line := ls.line(at.Line)
	i := 0
	for n := 0; i < len(line) && n < at.Character; {
		r, size := utf8.DecodeRuneInString(line[i:])
		n += utf16.RuneLen(r)
		i += size
	}
	return p.Pos{File: file, Line: at.Line + 1, Col: i + 1}
}

const windows = runtime.GOOS == "windows"

// pathOf is the file that a URI names, or the URI itself for one that isn't a file: a document not saved yet.
func pathOf(uri string) string {
	u, err := url.Parse(uri)
	if err != nil || u.Scheme != "file" {
		return uri
	}
	path := u.Path
	switch {
	case u.Host != "" && u.Host != "localhost":
		path = "//" + u.Host + path
	case windows:
		path = strings.TrimPrefix(path, "/") // /c:/dir
	}
	return filepath.Clean(filepath.FromSlash(path))
}

// uriOf is the URI of a file that isn't open; an open one keeps the editor's own.
func uriOf(path string) string {
	path = filepath.ToSlash(path)
	if !strings.HasPrefix(path, "/") {
		path = "/" + path
	}
	return (&url.URL{Scheme: "file", Path: path}).String()
}

// saved says that path, from pathOf, is a file's.
func saved(path string) bool { return filepath.IsAbs(path) }
