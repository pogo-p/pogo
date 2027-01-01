package config

import (
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/spf13/pflag"

	"github.com/pogo-p/pogo/internal/p"
)

func write(t *testing.T, dir, body string) {
	t.Helper()
	if err := os.WriteFile(filepath.Join(dir, ".pogo.yml"), []byte(body), 0o600); err != nil {
		t.Fatal(err)
	}
}

func TestFoundFromSubdirAndMerged(t *testing.T) {
	root := t.TempDir()
	sub := filepath.Join(root, "a", "b")
	if err := os.MkdirAll(sub, 0o750); err != nil {
		t.Fatal(err)
	}
	write(t, root, `
version: "1"
run:
  paths: [models]
  exclude: ["models/old/*"]
check:
  schedules: 50
  tests:
    disable: ["tcSlow*"]
    settings:
      tcRestarts*: {schedules: 500}
`)
	c, err := Load(sub, nil)
	if err != nil {
		t.Fatal(err)
	}
	if c.Dir != root || c.Paths()[0] != filepath.Join(root, "models") || c.Check.MaxSteps != 10000 {
		t.Fatalf("config %+v", c)
	}
	if c.Options("tcRestarts_A").Schedules != 500 || c.Options("tcClean").Schedules != 50 {
		t.Fatal("per-test settings")
	}
	if c.Selected("tcSlowThing") || !c.Selected("tcClean") {
		t.Fatal("enable/disable")
	}
	if want := filepath.ToSlash(filepath.Join(root, "models/old/*")); c.Exclude()[0] != want {
		t.Fatalf("exclude %s", c.Exclude()[0])
	}
}

func TestNoFileAndEmptyFile(t *testing.T) {
	dir := t.TempDir()
	if c, err := Load(dir, nil); err != nil || c.Run.Paths[0] != "." {
		t.Fatalf("no file: %v %+v", err, c)
	}
	write(t, dir, "")
	if c, err := Load(dir, nil); err != nil || c.Output.Dir != "pogo-out" {
		t.Fatalf("empty file: %v", err)
	}
}

func TestErrors(t *testing.T) {
	for want, body := range map[string]string{
		"invalid keys: nope":      "version: \"1\"\nnope: 1\n",
		"want \"1\"":              "version: \"2\"\n",
		"output.format":           "version: \"1\"\noutput: {format: xml}\n",
		"lifecycle \"sometimes\"": "version: \"1\"\nlifecycle: sometimes\n",
		"bad glob":                "version: \"1\"\nrun: {exclude: [\"[\"]}\n",
		"choose one scheduler":    "version: \"1\"\ncheck: {exhaustive: true, pct: 2}\n",
		"of check.exhaustive":     "version: \"1\"\ncheck: {pos: true, probabilistic: 2}\n",
		"can't be negative":       "version: \"1\"\ncheck: {pct: -1}\n",
		"want lo..hi":             "version: \"1\"\ncheck: {pure-ints: 3..1}\n",
		"invalid duration":        "version: \"1\"\ncheck: {timeout: soon}\n",
		"numbers can't be":        "version: \"1\"\ncheck: {timeout: -1s}\n",
		"want race, proof":        "version: \"1\"\nverify: {strategy: guess}\n",
		"verify numbers":          "version: \"1\"\nverify: {explore-timeout: -1s}\n",
	} {
		dir := t.TempDir()
		write(t, dir, body)
		if _, err := Load(dir, nil); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("want %q, got %v", want, err)
		}
	}
}

// TestOutputDir: a config from a cloned repo can't aim traces outside its directory, nor put escapes in their path.
func TestOutputDir(t *testing.T) {
	for _, dir := range []string{"../out", "/tmp/out", "", "out\x1b[2J", "out\nok"} {
		c := Default(t.TempDir())
		c.Output.Dir = dir
		if err := c.validate(); err == nil {
			t.Errorf("output.dir %q accepted", dir)
		}
	}
}

// TestFindStopsAtRepo: a config above the repository root, or a directory named like one, is never picked up.
func TestFindStopsAtRepo(t *testing.T) {
	parent := t.TempDir()
	if err := os.WriteFile(filepath.Join(parent, ".pogo.yml"), []byte("version: \"1\"\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	repo := filepath.Join(parent, "repo")
	for _, d := range []string{filepath.Join(repo, ".git"), filepath.Join(repo, "sub", ".pogo.yml")} {
		if err := os.MkdirAll(d, 0o750); err != nil {
			t.Fatal(err)
		}
	}
	if got, err := Find(filepath.Join(repo, "sub")); err != nil || got != "" {
		t.Fatalf("Find = %q, %v; want none", got, err)
	}
}

// TestFlagsOverFile: a flag set beats the file, the file beats the default, an unset flag changes nothing; a
// scheduler flag replaces the file's scheduler; a flag beats tests.settings; memory left unset stays unset.
func TestFlagsOverFile(t *testing.T) {
	dir := t.TempDir()
	write(t, dir, `version: "1"
check:
  schedules: 50
  pct: 3
  worlds: 4
  pure-ints: 1..3
  tests: {settings: {tcBig: {schedules: 7, max-steps: 9}}}
verify: {strategy: proof-first, depth: 4, machines: 2}
`)
	fs := pflag.NewFlagSet("check", pflag.ContinueOnError)
	fs.Int("schedules", 0, "")
	fs.Bool("exhaustive", false, "")
	fs.Int("pct", 0, "")
	fs.String("tests", "", "")
	fs.String("format", "", "")
	Bind(fs, "check.", "schedules", "exhaustive", "pct")
	BindAs(fs, "output.format", "format")
	if err := fs.Parse([]string{"--schedules", "20", "--exhaustive", "--format", "json", "--tests", "tc.*"}); err != nil {
		t.Fatal(err)
	}
	c, err := Load(dir, fs)
	if err != nil {
		t.Fatal(err)
	}
	if c.Check.Schedules != 20 || !c.Check.Exhaustive || c.Check.PCT != 0 || c.Output.Format != "json" {
		t.Errorf("check %+v, format %q", c.Check, c.Output.Format)
	}
	if o := c.Options("tcBig"); o.Schedules != 20 || o.MaxSteps != 9 || o.Worlds != 4 || o.PureInts != (p.IntRange{Lo: 1, Hi: 3}) {
		t.Errorf("tcBig: %d schedules, %d steps, %d worlds, ints %s; want 20, 9, 4, 1..3", o.Schedules, o.MaxSteps, o.Worlds, o.PureInts)
	}
	if v := c.Verify; v.Strategy != p.StrategyProofFirst || v.Depth != 4 || v.Machines != 2 || v.Messages != 3 ||
		v.SearchMemory != nil {
		t.Errorf("verify %+v", v)
	}

	if c, err = loadArgs(t, dir, "--proof", "A,B"); err != nil {
		t.Fatal(err)
	}
	if !slices.Equal(c.Verify.Proofs, []string{"A", "B"}) {
		t.Errorf("proofs %q", c.Verify.Proofs)
	}
}

// TestFileEveryKey: a file named by --config sets every check and verify key, each read as its type.
func TestFileEveryKey(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "run.yml"), []byte(`version: "1"
check:
  schedules: 7
  max-steps: 99
  seed: 3
  workers: 5
  pct: 4
  coverage: true
  fail-on-maxsteps: true
  timeout: 90s
  search-memory: 0
  worlds: 2
  pure-ints: -1..4
  tests: {enable: ["tc*"], disable: [tcSlow], settings: {tcBig: {schedules: 11, max-steps: 12}}}
verify:
  strategy: proof-first
  proofs: [Safety]
  cores: true
  probe: true
  fail-fast: true
  workers: 6
  timeout: 7s
  deterministic: true
  keep-timeout: 1500ms
  split-cases: 3
  unroll: 2
  unroll-budget: 64
  depth: 4
  machines: 1
  messages: 2
  search-timeout: 1m
  explore: 500
  explore-timeout: 0s
  initial: 9
  search-memory: 128
  solver-memory: 256
output: {format: json}
`), 0o600); err != nil {
		t.Fatal(err)
	}
	c, err := loadArgs(t, t.TempDir(), "--config", filepath.Join(dir, "run.yml"))
	if err != nil {
		t.Fatal(err)
	}
	zero, search, solver := uint64(0), uint64(128), uint64(256)
	check := Check{Schedules: 7, MaxSteps: 99, Seed: 3, Workers: 5, PCT: 4, Coverage: true, FailOnMaxSteps: true,
		Timeout: 90 * time.Second, SearchMemory: &zero, Worlds: 2, PureInts: p.IntRange{Lo: -1, Hi: 4},
		Tests: Tests{Enable: []string{"tc*"}, Disable: []string{"tcSlow"}, Settings: map[string]TestTuning{"tcBig": {Schedules: 11, MaxSteps: 12}}}}
	verify := Verify{Strategy: p.StrategyProofFirst, Proofs: []string{"Safety"}, Cores: true, Probe: true, FailFast: true, Workers: 6,
		Timeout: 7 * time.Second, Deterministic: true, KeepTimeout: 1500 * time.Millisecond, SplitCases: 3, Unroll: 2, UnrollBudget: 64, Depth: 4,
		Machines: 1, Messages: 2, SearchTimeout: time.Minute, Explore: 500, Initial: 9, SearchMemory: &search,
		SolverMemory: &solver}
	if !reflect.DeepEqual(c.Check, check) {
		t.Errorf("check\n got %+v\nwant %+v", c.Check, check)
	}
	if !reflect.DeepEqual(c.Verify, verify) {
		t.Errorf("verify\n got %+v\nwant %+v", c.Verify, verify)
	}
	if c.Output.Format != "json" || c.Dir != dir {
		t.Errorf("format %q, dir %s", c.Output.Format, c.Dir)
	}
}

// loadArgs loads dir's config under a command line (--set, --format, --config, --proof), as pogo parses it.
func loadArgs(t *testing.T, dir string, args ...string) (*Config, error) {
	t.Helper()
	fs := pflag.NewFlagSet("pogo", pflag.ContinueOnError)
	Flags(fs, true)
	fs.StringSlice("proof", nil, "")
	BindAs(fs, "verify.proofs", "proof")
	if err := fs.Parse(args); err != nil {
		t.Fatal(err)
	}
	return Load(dir, fs)
}

// TestSetVerify: --set gives verify's keys over the file, each typed as its setting (durations, the strategy's
// name, a memory bound where 0 differs from unset), and Given tells them from the file's.
func TestSetVerify(t *testing.T) {
	dir := t.TempDir()
	write(t, dir, `version: "1"
verify: {strategy: proof-first, depth: 4, machines: 2, timeout: 1m}
`)
	c, err := loadArgs(t, dir, "--set", "verify.strategy=search", "--set", "verify.depth=6", "--set", "verify.search-memory=0",
		"--set", "verify.keep-timeout=5s",
		"--set", "verify.workers=3", "--format", "json")
	if err != nil {
		t.Fatal(err)
	}
	v := c.Verify
	if v.Strategy != p.StrategySearch || v.Depth != 6 || v.Machines != 2 || v.Timeout != time.Minute ||
		v.KeepTimeout != 5*time.Second || v.SearchMemory == nil || *v.SearchMemory != 0 || v.SolverMemory != nil ||
		v.Workers != 3 || c.Output.Format != "json" {
		t.Errorf("verify %+v, format %q", v, c.Output.Format)
	}
	if !c.Given("verify.depth") || c.Given("verify.machines") || c.Given("verify.timeout") {
		t.Errorf("given: depth %t, machines %t, timeout %t", c.Given("verify.depth"), c.Given("verify.machines"), c.Given("verify.timeout"))
	}
	for _, bad := range []string{"verify.strategy=guess", "verify.timeout=soon", "verify.depth=deep",
		"verify.nope=1", "verify=1"} {
		if _, err := loadArgs(t, dir, "--set", bad); err == nil {
			t.Errorf("--set %s: no error", bad)
		}
	}
	a, _ := loadArgs(t, dir, "--set", "verify.depth=6")
	b, _ := loadArgs(t, dir, "--set", "verify.depth=6")
	d, _ := loadArgs(t, dir, "--set", "verify.depth=7")
	ha, hb, hd := a.VerifyHash(4, 0, 0), b.VerifyHash(4, 0, 0), d.VerifyHash(4, 0, 0)
	if ha != hb || ha == hd || ha == a.VerifyHash(8, 0, 0) || a.VerifyHash(4, 1, 0) == a.VerifyHash(4, 0, 1) {
		t.Errorf("hashes %s %s %s", ha, hb, hd)
	}
}

// TestSet: --set key=value beats the file and tests.settings, typed as the key is; a scheduler set drops the file's;
// a key the file has no setting for, a section, or no "=" is an error; equal settings hash alike.
func TestSet(t *testing.T) {
	dir := t.TempDir()
	write(t, dir, `version: "1"
check: {schedules: 50, exhaustive: true, tests: {settings: {tcBig: {schedules: 7}}}}
`)
	load := func(sets ...string) (*Config, error) {
		var args []string
		for _, s := range sets {
			args = append(args, "--set", s)
		}
		return loadArgs(t, dir, args...)
	}
	c, err := load("check.schedules=20", "check.pct=2", "check.timeout=3s", "check.pure-ints=0..3", "check.search-memory=64")
	if err != nil {
		t.Fatal(err)
	}
	ch := c.Check
	if ch.Schedules != 20 || ch.Exhaustive || ch.PCT != 2 || ch.Timeout.String() != "3s" || ch.PureInts != (p.IntRange{Lo: 0, Hi: 3}) ||
		ch.SearchMemory == nil || *ch.SearchMemory != 64 || c.Options("tcBig").Schedules != 20 {
		t.Errorf("check %+v", ch)
	}
	for _, bad := range []string{"check.nope=1", "check=1", "check.schedules", "check.tests=1"} {
		if _, err := load(bad); err == nil || !strings.Contains(err.Error(), "--set") {
			t.Errorf("--set %s: %v", bad, err)
		}
	}
	a, _ := load("check.max-steps=9")
	b, _ := load("check.max-steps=9")
	d, _ := load("check.max-steps=10")
	if a.CheckHash(0) != b.CheckHash(0) || a.CheckHash(0) == d.CheckHash(0) || a.CheckHash(0) == a.CheckHash(1<<30) {
		t.Errorf("hashes %s %s %s %s", a.CheckHash(0), b.CheckHash(0), d.CheckHash(0), a.CheckHash(1<<30))
	}
	if !a.Given("check.max-steps") || a.Given("check.schedules") {
		t.Errorf("given: max-steps %t, schedules %t", a.Given("check.max-steps"), a.Given("check.schedules"))
	}
}
