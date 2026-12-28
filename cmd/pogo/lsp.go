package main

import (
	"context"
	"encoding/xml"
	"errors"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/pogo-p/pogo/internal/config"
	"github.com/pogo-p/pogo/internal/lsp"
	"github.com/pogo-p/pogo/internal/model"
	"github.com/pogo-p/pogo/internal/pload"
)

// lspCmd is the language server: an editor starts it and talks to it on stdin and stdout.
func lspCmd(ctx context.Context, args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fs := flags("lsp", stderr)
	fs.Bool("stdio", true, "talk on stdin and stdout; some editors pass this flag, and there is no other way")
	if err := fs.Parse(args); err != nil {
		return parseExit(fs, err, args, stderr)
	}
	if fs.NArg() > 0 {
		fail(stderr, errors.New("lsp takes no arguments: an editor starts it and sends it the files"))
		return exitUsage
	}
	err := lsp.Serve(ctx, stdin, stdout, lsp.Options{Version: version, Program: programOf, Log: stderr})
	if err != nil && ctx.Err() == nil {
		fail(stderr, err)
		return 1
	}
	return 0
}

// programOf finds the files that file is checked with: run.paths of the .pogo.yml above it, else what the .pproj above it
// lists, else the .p files beside it. Of a model in parts it is the part's.
func programOf(file string) (lsp.Program, error) {
	dir := filepath.Dir(file)
	cfgFile, err := config.Find(dir)
	if err != nil {
		return lsp.Program{}, err
	}
	if cfgFile != "" {
		cfg, err := config.Load(filepath.Dir(cfgFile), nil)
		if err != nil {
			return lsp.Program{}, err
		}
		if cfg.OwnPaths { // the default, every file below, may be many programs
			if pr, err := configured(cfg, file); err != nil || pr.Files != nil {
				return pr, err
			}
		}
	}
	if pr := inProject(dir, file); pr.Files != nil {
		return pr, nil
	}
	pr := lsp.Program{Dir: dir}
	beside, err := os.ReadDir(dir)
	if err != nil {
		return pr, err
	}
	for _, e := range beside {
		if n := e.Name(); !e.IsDir() && filepath.Ext(n) == ".p" && !strings.HasPrefix(n, ".") {
			pr.Files = append(pr.Files, filepath.Join(dir, n))
		}
	}
	pr.Args = pr.Files
	return pr, nil
}

// configured is the program run.paths names, or its part that has file; no files if file isn't in it.
func configured(cfg *config.Config, file string) (lsp.Program, error) {
	pr := lsp.Program{Dir: cfg.Dir}
	files, err := pload.Files(cfg.Paths(), cfg.Exclude())
	if err != nil || !slices.Contains(files, file) {
		return pr, err
	}
	srcs, err := pload.Sources(files)
	if err != nil {
		return pr, err
	}
	parts, err := model.Parts(srcs)
	if err != nil {
		return pr, err
	}
	for _, pt := range parts {
		var names []string
		for _, s := range pt.Srcs {
			names = append(names, s.Name)
		}
		if slices.Contains(names, file) {
			if pr.Files = names; pt.Name != "" {
				pr.Args = []string{filepath.Dir(file)}
			}
		}
	}
	return pr, nil
}

// inProject is the program of the nearest P project file from dir up, if it has file.
func inProject(dir, file string) lsp.Program {
	home, _ := os.UserHomeDir()
	for {
		projects, _ := filepath.Glob(filepath.Join(dir, "*.pproj")) // a dir with a [ in its name finds none
		for _, pp := range projects {
			paths := projectPaths(pp, map[string]bool{})
			if files, err := pload.Files(paths, nil); err == nil && slices.Contains(files, file) {
				return lsp.Program{Files: files, Dir: dir, Args: paths}
			}
		}
		parent := filepath.Dir(dir)
		if _, err := os.Stat(filepath.Join(dir, ".git")); err == nil || dir == home || dir == parent {
			return lsp.Program{}
		}
		dir = parent
	}
}

// projectPaths are the files and directories that a .pproj and the projects it includes list, those that exist.
func projectPaths(file string, seen map[string]bool) []string {
	if seen[file] {
		return nil
	}
	seen[file] = true
	var project struct {
		Files    []string `xml:"InputFiles>PFile"`
		Includes []string `xml:"IncludeProject"`
	}
	b, err := os.ReadFile(file) //nolint:gosec // beside the user's own program
	if err != nil || xml.Unmarshal(b, &project) != nil {
		return nil
	}
	at := func(path string) string {
		return filepath.Join(filepath.Dir(file), filepath.FromSlash(strings.TrimSpace(path)))
	}
	var out []string
	for _, f := range project.Files {
		if _, err := os.Stat(at(f)); err == nil {
			out = append(out, at(f))
		}
	}
	for _, inc := range project.Includes {
		out = append(out, projectPaths(at(inc), seen)...)
	}
	return out
}
