// Package skills has the instructions that teach an AI assistant to use pogo well. `pogo skill` prints them.
package skills

import (
	"embed"
	"strings"
)

//go:embed pogo/*.md
var files embed.FS

// Skill is the instructions for one task.
type Skill struct{ Name, About, file string }

// All is every skill, in the order a user needs them.
var All = []Skill{
	{"pogo", "start here: which of these to use, and how to tell the user the result", "SKILL"},
	{"modeling", "write a small P model of code or of a design, with the rule that must hold", "modeling"},
	{"go", "Go's locks, channels, goroutines and calls in P, with examples", "go"},
	{"check", "run the model in every order, read the trace of a bug, get a search to finish", "check"},
	{"verify", "(experimental) prove a rule for any number of machines: find the invariants it needs", "verify"},
	{"lint", "mistakes in P files, and in how Go code uses context.Context", "lint"},
	{"gen", "(experimental) does a Go program stop on SIGTERM?", "gen"},
}

// Text is the skill's Markdown.
func (s Skill) Text() string {
	b, err := files.ReadFile("pogo/" + s.file + ".md")
	if err != nil {
		panic(err) // a file of the binary's own
	}
	return string(b)
}

// Find is the skill of that name, in American or British spelling.
func Find(name string) (Skill, bool) {
	name = strings.Replace(strings.ToLower(name), "modelling", "modeling", 1)
	for _, s := range All {
		if s.Name == name {
			return s, true
		}
	}
	return Skill{}, false
}
