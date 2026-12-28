package smt

import (
	"compress/gzip"
	"crypto/sha256"
	"embed"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
)

//go:generate go run fetch.go

// bundled holds bin/cvc5-<os>-<arch>.gz and .sha256 when `go generate` fetched them for this platform.
//
//go:embed bin
var bundled embed.FS

var errNoCvc5 = errors.New("no cvc5: this pogo was built without it and none is on PATH; use a release binary " +
	"(https://github.com/pogo-p/pogo/releases) or build with `mise run build`")

// Find picks cvc5: the bundled one, else cvc5 on PATH (a build without `go generate`). From says which.
func Find() (bin, from string, err error) {
	bin, err = unpacked()
	if err == nil {
		return bin, "bundled", nil
	}
	if !errors.Is(err, fs.ErrNotExist) {
		return "", "", err
	}
	if bin, err := exec.LookPath("cvc5"); err == nil {
		return bin, "PATH", nil
	}
	return "", "", errNoCvc5
}

// Licenses is the bundled solver's licence texts (cvc5 and what it links: GMP is LGPL-3), empty without one.
func Licenses() string {
	b, _ := bundled.ReadFile("bin/cvc5-licenses.txt")
	return string(b)
}

var unpacked = sync.OnceValues(unpack)

// unpack writes the bundled solver into the user cache, under a directory named by its hash, unless the right
// bytes are already there.
func unpack() (string, error) {
	base := "bin/cvc5-" + runtime.GOOS + "-" + runtime.GOARCH
	sums, err := bundled.ReadFile(base + ".sha256")
	if err != nil {
		return "", err
	}
	sum := strings.Fields(string(sums))[0]
	cache, err := os.UserCacheDir()
	if err != nil {
		return "", err
	}
	exe := "pogo-cvc5" // what process lists show
	if runtime.GOOS == "windows" {
		exe += ".exe"
	}
	dir := filepath.Join(cache, "pogo", "cvc5-"+sum[:16])
	bin := filepath.Join(dir, exe)
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return "", err
	}
	for _, d := range []string{filepath.Dir(dir), dir} {
		if err := private(d); err != nil {
			return "", err
		}
	}
	if intact(bin, sum) {
		return bin, nil
	}
	gz, err := bundled.Open(base + ".gz")
	if err != nil {
		return "", err
	}
	defer func() { _ = gz.Close() }()
	zr, err := gzip.NewReader(gz)
	if err != nil {
		return "", err
	}
	tmp, err := os.CreateTemp(dir, exe+"-*")
	if err != nil {
		return "", err
	}
	defer func() { _ = os.Remove(tmp.Name()) }()
	got, err := hashOf(io.TeeReader(zr, tmp))
	if cerr := tmp.Close(); err == nil {
		err = cerr
	}
	switch {
	case err != nil:
		return "", fmt.Errorf("unpacking the bundled cvc5: %w", err)
	case got != sum:
		return "", fmt.Errorf("bundled cvc5 has hash %s, want %s", got, sum)
	}
	if err := os.Chmod(tmp.Name(), 0o700); err != nil { //nolint:gosec // an executable for this user only
		return "", err
	}
	// Windows doesn't replace a program that runs: another pogo that started with this one was first
	if err := os.Rename(tmp.Name(), bin); err != nil && !intact(bin, sum) {
		return "", err
	}
	return bin, nil
}

// intact: bin is there, with the hash sum.
func intact(bin, sum string) bool {
	if fi, err := os.Lstat(bin); err != nil || !fi.Mode().IsRegular() {
		return false
	}
	f, err := os.Open(bin) //nolint:gosec // our own cache path
	if err != nil {
		return false
	}
	defer func() { _ = f.Close() }()
	got, err := hashOf(f)
	return err == nil && got == sum
}

// private refuses a cache directory another user could swap the solver in: a symlink, someone else's, or writable
// by group or others.
func private(dir string) error {
	fi, err := os.Lstat(dir)
	if err != nil {
		return err
	}
	if !fi.IsDir() || !mine(fi) {
		return fmt.Errorf("%s: not a private directory of this user (%v); remove it or fix its owner and mode", dir, fi.Mode())
	}
	return nil
}

func hashOf(r io.Reader) (string, error) {
	h := sha256.New()
	if _, err := io.Copy(h, r); err != nil {
		return "", err
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}
