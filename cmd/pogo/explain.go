package main

import (
	"encoding/json"
	"fmt"
	"io"
	"os"
	"strings"

	"github.com/pogo-p/pogo/internal/config"
	"github.com/pogo-p/pogo/internal/lifecycle/infer"
)

// The --format json shapes: positions as "file:line", relative to the working directory.
type (
	xComponent struct {
		Name      string   `json:"name"`
		Run       string   `json:"run"`
		Resources []string `json:"resources,omitempty"` // shared things its code can wait on
		Sites     []xSite  `json:"sites"`
	}
	xSite struct {
		Kind     string   `json:"kind"` // effect | call
		Call     string   `json:"call"`
		At       string   `json:"at"`
		Via      []xReach `json:"via"`
		Checks   []string `json:"checks,omitempty"`
		Guard    *xGuard  `json:"guard,omitempty"` // effects only
		Fails    []string `json:"fails"`
		Handling []string `json:"handles,omitempty"`
	}
	xReach struct {
		Path  []string `json:"path"`
		Ctx   []string `json:"ctx"` // root first; empty: the call takes no ctx
		Loops []string `json:"loops,omitempty"`
		Holds []string `json:"holds,omitempty"` // open transactions and locked mutexes during the call
		Guard *xGuard  `json:"guard,omitempty"` // a //pogo:guard on this path
	}
	xGuard struct {
		Kind string `json:"kind"` // none | memory | durable | external
		Why  string `json:"why"`
	}
)

// loadComponents parses a lifecycle command's flags and infers the components of the packages it names (default
// "."); cfg is nil when the command should exit with code.
func loadComponents(cmd string, format bool, args []string, stderr io.Writer) (*config.Config, []infer.Component, int) {
	fs := flags(cmd, stderr)
	config.Flags(fs, format)
	if err := fs.Parse(args); err != nil {
		return nil, nil, parseExit(fs, err, args, stderr)
	}
	cfg, err := config.Load(".", fs)
	if err != nil {
		fail(stderr, err)
		return nil, nil, 2
	}
	comps, err := infer.Load(".", infer.Mode(cfg.Lifecycle), argsOr(fs.Args(), ".")...)
	if err != nil {
		fail(stderr, err)
		return nil, nil, 2
	}
	return cfg, comps, 0
}

// explainCmd prints what pogo reads from the Go code alone: each component, the calls it makes that leave the process,
// the ctx that reaches them, how they fail and what stops an effect repeating.
func explainCmd(args []string, stdout, stderr io.Writer) int {
	cfg, comps, code := loadComponents("explain", true, args, stderr)
	if cfg == nil {
		return code
	}
	out := explained(comps)
	if cfg.Output.Format == formatJSON {
		if err := json.NewEncoder(stdout).Encode(struct {
			Components []xComponent `json:"components"`
		}{out}); err != nil {
			fail(stderr, err)
			return 2
		}
		return 0
	}
	explainText(stdout, out)
	return 0
}

func explained(comps []infer.Component) []xComponent {
	wd, _ := os.Getwd()
	at := func(file string, line int) string { return fmt.Sprintf("%s:%d", relTo(wd, file), line) }
	out := []xComponent{}
	for _, c := range comps {
		xc := xComponent{Name: c.Name, Run: at(c.Pos.Filename, c.Pos.Line), Resources: c.Resources, Sites: []xSite{}}
		for _, s := range c.Sites {
			xs := xSite{Kind: "call", Call: s.Call, At: at(s.Pos.Filename, s.Pos.Line), Checks: s.Checks,
				Fails: s.Fails, Handling: s.Handling}
			if s.Effect {
				xs.Kind, xs.Guard = "effect", &xGuard{s.Guard.Kind, s.Guard.Why}
			}
			for _, r := range s.Reaches {
				xr := xReach{Path: r.Path, Ctx: r.Ctx, Loops: r.Repeats, Holds: r.Holds}
				if xr.Ctx == nil {
					xr.Ctx = []string{}
				}
				if r.Guard.Kind != "" {
					xr.Guard = &xGuard{r.Guard.Kind, r.Guard.Why}
				}
				xs.Via = append(xs.Via, xr)
			}
			xc.Sites = append(xc.Sites, xs)
		}
		out = append(out, xc)
	}
	return out
}

func explainText(w io.Writer, comps []xComponent) {
	var quiet []string
	list := func(label string, items []string) {
		for i, it := range items {
			if i > 0 {
				label = strings.Repeat(" ", len(label))
			}
			fmt.Fprintf(w, "%s%s\n", label, it)
		}
	}
	for _, c := range comps {
		if len(c.Sites) == 0 {
			quiet = append(quiet, c.Name)
			continue
		}
		fmt.Fprintf(w, "%s  at %s\n", c.Name, c.Run)
		list("  shares   ", c.Resources)
		for _, s := range c.Sites {
			fmt.Fprintf(w, "  %-6s %s  %s\n", s.Kind, s.Call, s.At)
			for _, r := range s.Via {
				fmt.Fprintf(w, "    via      %s\n", strings.Join(r.Path, " → "))
				ctx := "none"
				if len(r.Ctx) > 0 {
					ctx = strings.Join(r.Ctx, " → ")
				}
				fmt.Fprintf(w, "      ctx    %s\n", ctx)
				if r.Guard != nil {
					fmt.Fprintf(w, "      guard  %s: %s\n", r.Guard.Kind, r.Guard.Why)
				}
				list("      loop   ", r.Loops)
				list("      holds  ", r.Holds)
			}
			if len(s.Checks) > 0 {
				fmt.Fprintf(w, "    checks   %s\n", strings.Join(s.Checks, ", "))
			}
			if s.Guard != nil {
				fmt.Fprintf(w, "    guard    %s: %s\n", s.Guard.Kind, s.Guard.Why)
			}
			list("    fails    ", s.Fails)
			list("    handles  ", s.Handling)
		}
		fmt.Fprintln(w)
	}
	if len(quiet) > 0 {
		fmt.Fprintf(w, "no calls leaving the process: %s\n", strings.Join(quiet, ", "))
	}
}
