// Package pload finds and reads .p files for the CLI: directories and single files.
package pload

import (
	"io/fs"
	"os"
	"path/filepath"
	"strings"

	"github.com/pogo-p/pogo/internal/p"
)

// OutDir is where pogo writes bug traces; Load skips it.
const OutDir = "pogo-out"

// Load reads .p files and directories (as Files lists them), then parses them into one program.
func Load(paths, exclude []string) (*p.Program, error) {
	files, err := Files(paths, exclude)
	if err != nil {
		return nil, err
	}
	return Read(files)
}

// Read parses files into one program.
func Read(files []string) (*p.Program, error) {
	srcs, err := Sources(files)
	if err != nil {
		return nil, err
	}
	return p.Parse(srcs...)
}

// Sources reads files.
func Sources(files []string) ([]p.Source, error) {
	srcs := make([]p.Source, len(files))
	for i, f := range files {
		b, err := os.ReadFile(f) //nolint:gosec // reading the user's .p files is the point
		if err != nil {
			return nil, err
		}
		srcs[i] = p.Source{Name: f, Text: string(b)}
	}
	return srcs, nil
}

// Files lists the .p files of paths: the files named, and every .p below a directory, skipping hidden dirs, OutDir and
// any path matching an exclude glob.
func Files(paths, exclude []string) ([]string, error) {
	var out []string
	seen := map[string]bool{}
	add := func(f string) {
		for _, g := range exclude {
			if ok, _ := filepath.Match(g, filepath.ToSlash(f)); ok {
				return
			}
		}
		if abs, err := filepath.Abs(f); err == nil && !seen[abs] {
			seen[abs] = true
			out = append(out, f)
		}
	}
	for _, path := range paths {
		st, err := os.Stat(path)
		if err != nil {
			return nil, err
		}
		switch {
		case st.IsDir():
			err := filepath.WalkDir(path, func(f string, d fs.DirEntry, err error) error {
				if err != nil {
					return err
				}
				if d.IsDir() && f != path && (strings.HasPrefix(d.Name(), ".") || d.Name() == OutDir) {
					return filepath.SkipDir
				}
				if !d.IsDir() && strings.HasSuffix(f, ".p") && !strings.HasPrefix(d.Name(), ".") { // e.g. macOS ._ metadata
					add(f)
				}
				return nil
			})
			if err != nil {
				return nil, err
			}
		default:
			add(path)
		}
	}
	return out, nil
}
