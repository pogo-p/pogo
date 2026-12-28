//go:build ignore

// fetch downloads the pinned cvc5 release for $GOOS/$GOARCH (go generate sets them), checks its digest and writes
// bin/cvc5-<os>-<arch>.gz, its .sha256 and bin/cvc5-licenses.txt for the embed. CVC5_ZIP names a local copy of the
// release zip instead.
package main

import (
	"archive/zip"
	"bytes"
	"cmp"
	"compress/gzip"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io"
	"net/http"
	"os"
	"path"
	"runtime"
	"strings"
	"time"
)

// version and the GitHub release digests of its static builds; bumping cvc5 means changing these.
const version = "1.5.0"

var releases = map[string]struct{ zip, sha string }{
	"linux/amd64":   {"cvc5-Linux-x86_64-static.zip", "1627d6a1debbb64d1f7ae3659233d8e14e1ac53db22c1f4e5663da8972ddd6a6"},
	"linux/arm64":   {"cvc5-Linux-arm64-static.zip", "c45433d352b5ca1af8ccbccd222cc2e2fa4e7b0d83a7a86372e02e2d49883f7e"},
	"darwin/amd64":  {"cvc5-macOS-x86_64-static.zip", "5eafe31654d60024bc8c125241a21ed815acffcf996cbadb894530773e9637c1"},
	"darwin/arm64":  {"cvc5-macOS-arm64-static.zip", "6958a0816f2dffda05ba1fa576e4614fceeaf58651132c5e5100860f304694de"},
	"windows/amd64": {"cvc5-Win64-x86_64-static.zip", "0a7a62acbe96f09834ff1b537594a7d459ad96db0cd722eaf85456515ad80043"},
	"windows/arm64": {"cvc5-Win64-arm64-static.zip", "ecb6ba6cb7b7081ed19029793eb8f08e7d74874f2fbfe51ce06fa224c2551cab"},
}

func main() {
	if err := fetch(); err != nil {
		fmt.Fprintln(os.Stderr, "fetch cvc5:", err)
		os.Exit(1)
	}
}

func fetch() error {
	goos, goarch := cmp.Or(os.Getenv("GOOS"), runtime.GOOS), cmp.Or(os.Getenv("GOARCH"), runtime.GOARCH)
	rel, ok := releases[goos+"/"+goarch]
	if !ok {
		fmt.Fprintf(os.Stderr, "fetch cvc5: no build for %s/%s; pogo will look for cvc5 on PATH\n", goos, goarch)
		return nil
	}
	base := "bin/cvc5-" + goos + "-" + goarch
	if old, err := os.ReadFile(base + ".sha256"); err == nil && strings.HasSuffix(strings.TrimSpace(string(old)), rel.sha) {
		return nil // already this release
	}
	zipped, err := download(rel.zip)
	if err != nil {
		return err
	}
	if got := sum(zipped); got != rel.sha {
		return fmt.Errorf("%s has sha256 %s, want %s", rel.zip, got, rel.sha)
	}
	zr, err := zip.NewReader(bytes.NewReader(zipped), int64(len(zipped)))
	if err != nil {
		return err
	}
	var bin []byte
	var licences bytes.Buffer
	fmt.Fprintf(&licences, "pogo bundles cvc5 %s (https://github.com/cvc5/cvc5, source at the cvc5-%s tag), unmodified.\n", version, version)
	for _, f := range zr.File { // the pinned zip fixes the order
		dir, name := path.Split(f.Name)
		switch {
		case strings.HasSuffix(dir, "/bin/") && (name == "cvc5" || name == "cvc5.exe"):
			if bin, err = read(f); err != nil {
				return err
			}
		case name == "COPYING" || strings.HasSuffix(dir, "/licenses/") && name != "":
			b, err := read(f)
			if err != nil {
				return err
			}
			_, rel, _ := strings.Cut(f.Name, "/")
			fmt.Fprintf(&licences, "\n==== %s ====\n\n%s", rel, b)
		}
	}
	if bin == nil {
		return fmt.Errorf("%s has no bin/cvc5", rel.zip)
	}
	var gz bytes.Buffer
	w, _ := gzip.NewWriterLevel(&gz, gzip.BestCompression)
	if _, err := w.Write(bin); err != nil {
		return err
	}
	if err := w.Close(); err != nil {
		return err
	}
	// the .sha256 goes last: it marks the fetch complete
	for _, f := range []struct {
		name string
		b    []byte
	}{{base + ".gz", gz.Bytes()}, {"bin/cvc5-licenses.txt", licences.Bytes()}, {base + ".sha256", []byte(sum(bin) + " " + rel.sha + "\n")}} {
		if err := os.WriteFile(f.name, f.b, 0o644); err != nil {
			return err
		}
	}
	return nil
}

func download(name string) ([]byte, error) {
	if local := os.Getenv("CVC5_ZIP"); local != "" {
		return os.ReadFile(local)
	}
	url := "https://github.com/cvc5/cvc5/releases/download/cvc5-" + version + "/" + name
	c := &http.Client{Timeout: 10 * time.Minute}
	resp, err := c.Get(url)
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		return nil, fmt.Errorf("%s: %s", url, resp.Status)
	}
	return io.ReadAll(io.LimitReader(resp.Body, 200<<20))
}

func read(f *zip.File) ([]byte, error) {
	r, err := f.Open()
	if err != nil {
		return nil, err
	}
	defer r.Close()
	return io.ReadAll(r)
}

func sum(b []byte) string {
	h := sha256.Sum256(b)
	return hex.EncodeToString(h[:])
}
