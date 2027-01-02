// Package config builds pogo's settings once per run, golangci-lint style: the defaults, then .pogo.yml (found by
// searching up from the working directory, strict about unknown keys), then the command-line flags set.
package config

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"time"
	"unicode"

	"github.com/go-viper/mapstructure/v2"
	kyaml "github.com/knadh/koanf/parsers/yaml"
	"github.com/knadh/koanf/providers/posflag"
	"github.com/knadh/koanf/providers/rawbytes"
	"github.com/knadh/koanf/v2"
	"github.com/spf13/pflag"
	"gopkg.in/yaml.v3"

	"github.com/pogo-p/pogo/internal/p"
)

// maxWorkers bounds check.workers: each worker is a goroutine per machine, and a config may come from a cloned repo.
const maxWorkers = 1024

// Names are the file names searched for, in order, in each directory.
var Names = []string{".pogo.yml", ".pogo.yaml"}

type Config struct {
	Version string `yaml:"version"`
	Run     Run    `yaml:"run"`
	Gen     Gen    `yaml:"gen"`
	Check   Check  `yaml:"check"`
	Verify  Verify `yaml:"verify"`
	Output  Output `yaml:"output"`
	Lint    Lint   `yaml:"lint"`
	// Lifecycle: model the process's startup and shutdown from func main. auto (default): when the package has a
	// func main; on: always; off: never (a library's Run methods only).
	Lifecycle string `yaml:"lifecycle"`

	Dir      string          `yaml:"-"` // the config file's directory; relative paths resolve against it
	OwnPaths bool            `yaml:"-"` // the file sets run.paths
	flagged  map[string]bool // keys a flag set: they beat check.tests.settings
}

type Run struct {
	Paths   []string `yaml:"paths"`   // .p files or directories (default: the config's directory)
	Exclude []string `yaml:"exclude"` // globs on slash-separated paths, e.g. "testdata/*"
}

// Gen is what `pogo gen` may use.
type Gen struct {
	Memory *uint64  `yaml:"memory"` // MB for its searches; unset: half the memory available at start
	Follow []string `yaml:"follow"` // modules whose code is read like the program's own
}

type Check struct {
	Schedules      int           `yaml:"schedules"` // 0: 1000 in a random search, no cap in an exhaustive one
	MaxSteps       int           `yaml:"max-steps"`
	Seed           uint64        `yaml:"seed"`
	Workers        int           `yaml:"workers"`          // 0: 3/4 of the CPUs
	Exhaustive     bool          `yaml:"exhaustive"`       // explore every schedule instead of sampling
	PCT            int           `yaml:"pct"`              // >0: schedule by priorities with this many change points
	FairPCT        int           `yaml:"fair-pct"`         // >0: PCT for max-steps, then at random
	Probabilistic  int           `yaml:"probabilistic"`    // >0: switch machines only when this many coin flips are all tails
	POS            bool          `yaml:"pos"`              // partial-order sampling
	Coverage       bool          `yaml:"coverage"`         // report the states and handlers each machine kind reached
	FailOnMaxSteps bool          `yaml:"fail-on-maxsteps"` // a schedule still running at max-steps is a bug
	Timeout        time.Duration `yaml:"timeout"`          // per test, e.g. 10m; 0: none
	SearchMemory   *uint64       `yaml:"search-memory"`    // exhaustive: MB; unset: half the memory available at start
	Worlds         int           `yaml:"worlds"`           // tables of body-less pures listed per world; 0: all
	PureInts       p.IntRange    `yaml:"pure-ints"`        // lo..hi the ints body-less pures take and give; unset: 0..N-1
	ExpectBug      string        `yaml:"expect-bug"`       // regexp: the tests that must find a bug
	Tests          Tests         `yaml:"tests"`
}

// Verify holds `pogo verify`'s settings. The dump directory is a flag only: a cloned repo's config must not pick
// where pogo writes.
type Verify struct {
	Strategy       p.Strategy    `yaml:"strategy"`      // race (default), proof, proof-first or search
	Proofs         []string      `yaml:"proofs"`        // proof blocks to check; none: all
	Cores          bool          `yaml:"cores"`         // report unused premises and steps that never run, from unsat cores
	Probe          bool          `yaml:"probe"`         // name the facts that prove what was left unproved
	FailFast       bool          `yaml:"fail-fast"`     // stop at the first counterexample
	Workers        int           `yaml:"workers"`       // solver processes; 0: check.workers
	Timeout        time.Duration `yaml:"timeout"`       // per obligation
	Deterministic  bool          `yaml:"deterministic"` // limits in cvc5's resource units: verdicts don't depend on the machine
	KeepTimeout    time.Duration `yaml:"keep-timeout"`  // per check that a loop keeps the step's invariants; 0: timeout
	SplitCases     int           `yaml:"split-cases"`   // most cases an obligation is split in on the keys its step stores at
	Unroll         int           `yaml:"unroll"`
	UnrollBudget   int           `yaml:"unroll-budget"` // MB of queries per step past which its loops unroll less; 0: none
	Depth          int           `yaml:"depth"`
	Machines       int           `yaml:"machines"`
	Messages       int           `yaml:"messages"`
	SearchTimeout  time.Duration `yaml:"search-timeout"`
	Explore        int           `yaml:"explore"`
	ExploreTimeout time.Duration `yaml:"explore-timeout"` // explicit search, per world; 0: none
	Initial        int           `yaml:"initial"`
	SearchMemory   *uint64       `yaml:"search-memory"` // MB; unset: a quarter of the memory available at start
	SolverMemory   *uint64       `yaml:"solver-memory"` // MB; unset: half of it
}

type Tests struct {
	Enable   []string              `yaml:"enable"`  // test-name globs to run; empty runs every test
	Disable  []string              `yaml:"disable"` // globs never run, even if enabled
	Settings map[string]TestTuning `yaml:"settings"`
}

// TestTuning overrides check's numbers for one test; zero fields keep them.
type TestTuning struct {
	Schedules int `yaml:"schedules"`
	MaxSteps  int `yaml:"max-steps"`
}

type Output struct {
	Dir    string `yaml:"dir"`    // bug traces (default pogo-out)
	Format string `yaml:"format"` // text | json
}

// Lint picks the Go analyzers `pogo lint` runs, and how sure it must be.
type Lint struct {
	Enable  []string `yaml:"enable"`
	Disable []string `yaml:"disable"`
	Strict  bool     `yaml:"strict"` // warn of code that may be right for a reason lint can't see, too
}

// Default is the configuration with no file.
func Default(dir string) *Config {
	d := p.DefaultOptions()
	return &Config{
		Version: "1",
		Run:     Run{Paths: []string{"."}},
		Check:   Check{MaxSteps: d.MaxSteps, Workers: max(1, runtime.NumCPU()*3/4), Worlds: d.Worlds},
		Verify: Verify{Timeout: 30 * time.Second, KeepTimeout: 2 * time.Second, SplitCases: 8, Unroll: 8, UnrollBudget: p.DefaultUnrollBudget, Depth: 10, Machines: 3, Messages: 3,
			SearchTimeout: 10 * time.Second, Explore: 1000000, ExploreTimeout: 2 * time.Minute, Initial: p.DefaultInitial},
		Output:    Output{Dir: "pogo-out", Format: "text"},
		Lifecycle: "auto",
		Dir:       dir,
	}
}

// Find returns the first config file in dir or its parents, or "" if there is none.
func Find(dir string) (string, error) {
	dir, err := filepath.Abs(dir)
	if err != nil {
		return "", err
	}
	home, _ := os.UserHomeDir()
	for {
		for _, n := range Names {
			path := filepath.Join(dir, n)
			if st, err := os.Stat(path); err == nil && st.Mode().IsRegular() {
				return path, nil
			}
		}
		// A config above the repository or the home directory belongs to someone else (a shared parent, /tmp).
		if _, err := os.Stat(filepath.Join(dir, ".git")); err == nil || dir == home {
			return "", nil
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return "", nil
		}
		dir = parent
	}
}

// keyAnnotation on a flag is the config key it sets.
const keyAnnotation = "pogo/key"

// Flags adds --config, which Load reads, --set, and --format, bound to output.format, if asked.
func Flags(fs *pflag.FlagSet, format bool) {
	fs.StringP(configFlag, "c", "", "config file (default: .pogo.yml found from the working directory up)")
	fs.StringArray(setFlag, nil, "last resort: set a config key for this run, e.g. --set check.schedules=100 (repeatable); "+
		"tuning belongs in the config file")
	if format {
		fs.StringP("format", "f", "", "text or json")
		BindAs(fs, "output.format", "format")
	}
}

const configFlag, setFlag = "config", "set"

// Bind makes each flag of names set the key prefix+name when given (Load).
func Bind(fs *pflag.FlagSet, prefix string, names ...string) {
	for _, n := range names {
		BindAs(fs, prefix+n, n)
	}
}

// BindAs makes flag name set key when given.
func BindAs(fs *pflag.FlagSet, key, name string) {
	_ = fs.SetAnnotation(name, keyAnnotation, []string{key})
}

func annotation(f *pflag.Flag) string {
	if a := f.Annotations[keyAnnotation]; len(a) > 0 {
		return a[0]
	}
	return ""
}

// IsKey reports whether key (e.g. check.schedules) is a setting of the config file.
func IsKey(key string) bool {
	k, err := defaults(Default("."))
	return err == nil && setting(k, key)
}

// setting: key names a value in k, not a section.
func setting(k *koanf.Koanf, key string) bool { return k.Exists(key) && len(k.MapKeys(key)) == 0 }

func defaults(c *Config) (*koanf.Koanf, error) {
	b, err := yaml.Marshal(c)
	if err != nil {
		return nil, err
	}
	k := koanf.New(".")
	return k, k.Load(rawbytes.Provider(b), kyaml.Parser())
}

// Load builds the configuration: Default(dir), then the --config file, or the one Find locates from dir, then each
// --set key=value, then the flags of fs given, each setting the key it is bound to (Bind). fs may be nil.
func Load(dir string, fs *pflag.FlagSet) (*Config, error) {
	path := ""
	if fs != nil {
		path, _ = fs.GetString(configFlag)
	}
	if path == "" {
		var err error
		if path, err = Find(dir); err != nil {
			return nil, err
		}
	}
	base := dir
	if path != "" {
		base = filepath.Dir(path)
	}
	abs, err := filepath.Abs(base)
	if err != nil {
		return nil, err
	}
	c := Default(abs)
	k, err := defaults(c)
	if err != nil {
		return nil, err
	}
	dflt := k.Copy()
	if path != "" {
		raw, err := os.ReadFile(path) //nolint:gosec // the user's own config file
		if err != nil {
			return nil, err
		}
		own := koanf.New(".")
		if err := own.Load(rawbytes.Provider(raw), kyaml.Parser()); err != nil {
			return nil, fmt.Errorf("%s: %w", path, err)
		}
		if err := k.Merge(own); err != nil {
			return nil, fmt.Errorf("%s: %w", path, err)
		}
		c.OwnPaths = own.Exists("run.paths")
	}
	c.flagged = map[string]bool{}
	if fs != nil {
		var sets []string
		if fs.Lookup(setFlag) != nil {
			sets, _ = fs.GetStringArray(setFlag)
		}
		vals := map[string]string{}
		for _, s := range sets {
			key, v, ok := strings.Cut(s, "=")
			if !ok {
				return nil, fmt.Errorf("--set %q: want key=value, such as check.schedules=100", s)
			}
			if !setting(dflt, key) {
				return nil, fmt.Errorf("--set %q: no setting %s; docs/config.md lists them", s, key)
			}
			vals[key] = v
			c.flagged[key] = true
		}
		fs.Visit(func(f *pflag.Flag) {
			if key := annotation(f); key != "" {
				c.flagged[key] = true
			}
		})
		if slices.ContainsFunc(schedulers, func(key string) bool { return c.flagged[key] }) {
			for _, key := range schedulers { // the default replaces the file's choice
				if err := k.Set(key, dflt.Get(key)); err != nil {
					return nil, err
				}
			}
		}
		for key, v := range vals {
			if err := k.Set(key, v); err != nil {
				return nil, err
			}
		}
		flags := posflag.ProviderWithFlag(fs, ".", k, func(f *pflag.Flag) (string, any) {
			return annotation(f), posflag.FlagVal(fs, f)
		})
		if err := k.Load(flags, nil); err != nil {
			return nil, err
		}
	}
	err = k.UnmarshalWithConf("", c, koanf.UnmarshalConf{Tag: "yaml", DecoderConfig: &mapstructure.DecoderConfig{
		DecodeHook: mapstructure.ComposeDecodeHookFunc(emptyDuration, mapstructure.StringToTimeDurationHookFunc(),
			mapstructure.TextUnmarshallerHookFunc()),
		ErrorUnused:      true, // a misspelt key is an error, not a silent default
		WeaklyTypedInput: true,
	}})
	if inner := errors.Unwrap(err); inner != nil { // mapstructure's preamble and joined lines, on one line
		err = errors.New(strings.Join(leaves(inner), "; "))
	}
	if err == nil {
		err = c.validate()
	}
	if err != nil && path != "" {
		return nil, fmt.Errorf("%s: %w", path, err)
	}
	return c, err
}

// leaves are the messages of err's joined errors, nested or not, the top level's "” " dropped.
func leaves(err error) []string {
	j, ok := err.(interface{ Unwrap() []error })
	if !ok {
		return []string{strings.TrimPrefix(err.Error(), "'' ")}
	}
	var out []string
	for _, e := range j.Unwrap() {
		out = append(out, leaves(e)...)
	}
	return out
}

// emptyDuration reads "" as no duration, as `timeout: ""` means none.
func emptyDuration(_, to reflect.Type, data any) (any, error) {
	if s, ok := data.(string); ok && s == "" && to == reflect.TypeFor[time.Duration]() {
		return time.Duration(0), nil
	}
	return data, nil
}

func (c *Config) validate() error {
	if c.Version != "1" {
		return fmt.Errorf("version %q: want \"1\"", c.Version)
	}
	if !slices.Contains([]string{"text", "json"}, c.Output.Format) {
		return fmt.Errorf("output.format %q: want text or json", c.Output.Format)
	}
	if !slices.Contains([]string{"auto", "on", "off"}, c.Lifecycle) {
		return fmt.Errorf("lifecycle %q: want auto, on or off", c.Lifecycle)
	}
	globs := append(append(slices.Clone(c.Run.Exclude), c.Check.Tests.Enable...), c.Check.Tests.Disable...)
	for name := range c.Check.Tests.Settings {
		globs = append(globs, name)
	}
	for _, g := range globs {
		if _, err := filepath.Match(g, ""); err != nil {
			return fmt.Errorf("bad glob %q: %w", g, err)
		}
	}
	ch := c.Check
	if min(ch.Schedules, ch.MaxSteps, ch.Workers, ch.PCT, ch.FairPCT, ch.Probabilistic, ch.Worlds) < 0 || ch.Timeout < 0 {
		return errors.New("check numbers can't be negative")
	}
	if ch.Workers > maxWorkers {
		return fmt.Errorf("check.workers %d: at most %d", ch.Workers, maxWorkers)
	}
	if _, err := regexp.Compile(ch.ExpectBug); err != nil {
		return fmt.Errorf("check.expect-bug: %w", err)
	}
	v := c.Verify
	if min(v.Workers, v.Unroll, v.UnrollBudget, v.Depth, v.Machines, v.Messages, v.Explore, v.Initial) < 0 || v.Timeout < 0 ||
		v.SearchTimeout < 0 || v.ExploreTimeout < 0 {
		return errors.New("verify numbers can't be negative")
	}
	if v.Workers > maxWorkers {
		return fmt.Errorf("verify.workers %d: at most %d", v.Workers, maxWorkers)
	}
	if _, err := c.Check.Scheduler(); err != nil {
		return err
	}
	if !filepath.IsLocal(c.Output.Dir) { // a cloned repo's config must not aim pogo's writes outside it
		return fmt.Errorf("output.dir %q: must be a relative path inside the config's directory", c.Output.Dir)
	}
	if strings.ContainsFunc(c.Output.Dir, unicode.IsControl) {
		return fmt.Errorf("output.dir %q: can't hold control characters", c.Output.Dir)
	}
	return nil
}

// Paths are run.paths resolved against the config's directory.
func (c *Config) Paths() []string {
	out := make([]string, len(c.Run.Paths))
	for i, path := range c.Run.Paths {
		out[i] = c.abs(path)
	}
	return out
}

// Exclude are run.exclude globs anchored at the config's directory.
func (c *Config) Exclude() []string {
	out := make([]string, len(c.Run.Exclude))
	for i, g := range c.Run.Exclude {
		out[i] = filepath.ToSlash(c.abs(g))
	}
	return out
}

func (c *Config) abs(path string) string {
	if filepath.IsAbs(path) {
		return path
	}
	return filepath.Join(c.Dir, path)
}

// Selected reports whether the test with these names runs under tests.enable and tests.disable.
func (c *Config) Selected(names ...string) bool {
	return selected(c.Check.Tests.Enable, c.Check.Tests.Disable, names...)
}

// Selected reports whether analyzer runs under lint.enable and lint.disable.
func (l Lint) Selected(analyzer string) bool { return selected(l.Enable, l.Disable, analyzer) }

// selected: one of a thing's names matches an enable glob (or there are none), and none matches a disable glob.
func selected(enable, disable []string, names ...string) bool {
	return (len(enable) == 0 || Matches(enable, names...)) && !Matches(disable, names...)
}

// Matches reports whether one of names matches one of globs.
func Matches(globs []string, names ...string) bool {
	return slices.ContainsFunc(globs, func(g string) bool {
		return slices.ContainsFunc(names, func(name string) bool {
			ok, _ := filepath.Match(g, name)
			return ok
		})
	})
}

// schedulers are check's keys at most one of which a run sets (Scheduler): one given on the command line drops the
// file's others.
var schedulers = []string{"check.exhaustive", "check.pct", "check.fair-pct", "check.probabilistic", "check.pos"}

// Scheduler is the scheduler chosen: at most one of schedulers.
func (c Check) Scheduler() (p.Scheduler, error) {
	var on []p.Scheduler
	for _, s := range []p.Scheduler{{Kind: p.SchedPCT, N: c.PCT}, {Kind: p.SchedFairPCT, N: c.FairPCT},
		{Kind: p.SchedProbabilistic, N: c.Probabilistic}} {
		if s.N > 0 { // negatives fail validate
			on = append(on, s)
		}
	}
	if c.POS {
		on = append(on, p.Scheduler{Kind: p.SchedPOS})
	}
	if len(on) > 1 || c.Exhaustive && len(on) > 0 {
		return p.Scheduler{}, errors.New("check: choose one scheduler of " + strings.Join(schedulers, ", "))
	}
	if len(on) == 0 {
		return p.Scheduler{}, nil
	}
	return on[0], nil
}

// CheckHash identifies the settings a check run used, the exhaustive search's memory bound as resolved (bytes; 0
// for none or a random search): runs compare when theirs match.
func (c *Config) CheckHash(memory uint64) string {
	ch := c.Check
	ch.SearchMemory = &memory
	return hash(ch)
}

// VerifyHash is CheckHash for verify: its workers and memory bounds (bytes) as resolved.
func (c *Config) VerifyHash(workers int, search, solver uint64) string {
	v := c.Verify
	v.Workers, v.SearchMemory, v.SolverMemory = workers, &search, &solver
	return hash(v)
}

func hash(settings any) string {
	b, _ := yaml.Marshal(settings) // plain values: it can't fail
	h := sha256.Sum256(b)
	return hex.EncodeToString(h[:6])
}

// Given reports whether --set or a flag set key for this run.
func (c *Config) Given(key string) bool { return c.flagged[key] }

// Options is check's numbers for the test with these names, with the first matching tests.settings entry (in name
// order) applied where no flag set them.
func (c *Config) Options(names ...string) p.Options {
	sched, _ := c.Check.Scheduler() // validated on load
	o := p.Options{Schedules: c.Check.Schedules, MaxSteps: c.Check.MaxSteps, Seed: c.Check.Seed, Workers: c.Check.Workers,
		Exhaustive: c.Check.Exhaustive, Scheduler: sched, FailOnMaxSteps: c.Check.FailOnMaxSteps, Timeout: c.Check.Timeout,
		Activity: c.Check.Coverage, Worlds: c.Check.Worlds, PureInts: c.Check.PureInts}
	for _, n := range slices.Sorted(maps.Keys(c.Check.Tests.Settings)) {
		if Matches([]string{n}, names...) {
			t := c.Check.Tests.Settings[n]
			if t.Schedules > 0 && !c.Given("check.schedules") {
				o.Schedules = t.Schedules
			}
			if t.MaxSteps > 0 && !c.Given("check.max-steps") {
				o.MaxSteps = t.MaxSteps
			}
			break
		}
	}
	return o
}
