package main

import (
	"fmt"
	"io"

	"github.com/pogo-p/pogo/skills"
)

// skillCmd prints the instructions for an AI assistant on one task, or without a name the list of them.
func skillCmd(args []string, stdout, stderr io.Writer) int {
	fs := flags("skill", stderr)
	fs.Usage = func() { skillList(stderr) }
	if err := fs.Parse(args); err != nil {
		return parseExit(fs, err, args, stderr)
	}
	switch fs.NArg() {
	case 0:
		skillList(stdout)
		return 0
	case 1:
		if s, ok := skills.Find(fs.Arg(0)); ok {
			fmt.Fprint(stdout, s.Text())
			return 0
		}
	}
	fmt.Fprintf(stderr, "pogo: no skill %q\n", fs.Args())
	skillList(stderr)
	return exitUsage
}

func skillList(w io.Writer) {
	fmt.Fprint(w, "usage: pogo skill <name>\n\nprints instructions that teach an AI assistant one task:\n")
	for _, s := range skills.All {
		fmt.Fprintf(w, "  %-9s %s\n", s.Name, s.About)
	}
}
