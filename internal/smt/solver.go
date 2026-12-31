// Package smt runs cvc5 (the bundled one, else cvc5 on PATH) as a child process and talks to it in SMT-LIB 2 over
// pipes.
package smt

import (
	"bufio"
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"time"

	"github.com/pogo-p/pogo/internal/term"
)

// Result is a check-sat answer.
type Result string

const (
	Sat     Result = "sat"
	Unsat   Result = "unsat"
	Unknown Result = "unknown"
)

// Error is the solver's (error "...") reply, or its crash on a query. cvc5 exits after one, so the Solver is closed with it.
type Error struct{ Msg string }

func (e *Error) Error() string { return "solver: " + e.Msg }

// Solver is one running solver process. It is not safe for concurrent use: a worker owns its own.
type Solver struct {
	Name, Version string // from get-info, e.g. "cvc5", "1.5.0"

	ctx    context.Context
	cmd    *exec.Cmd
	in     *bufio.Writer
	stdin  io.Closer
	out    *reader
	stderr *tail
	err    error         // sticky: the process is gone
	limit  time.Duration // each check-sat's, from SetTimeout
	free   func()        // gives back its place in the budget
	models bool          // started with StartOptions
}

// StartOptions are what run sends every solver, besides print-success for Do: models change cvc5's strategy, not just
// its output, so scripts replaying a session start with them.
func StartOptions() []string { return []string{"(set-option :produce-models true)"} }

// ErrOverdue is a check-sat that ran far past its time limit (cvc5 doesn't check it in every phase): the solver was
// killed, and the check's answer is unknown. Start another to go on.
var ErrOverdue = errors.New("solver: check-sat ran far past its time limit")

// Start runs the solver at bin; cancelling ctx kills it.
func Start(ctx context.Context, bin string) (*Solver, error) { return run(ctx, bin, true, true) }

// StartOnce runs the solver at bin for one check-sat: cvc5 outside incremental mode, where its preprocessing solves
// some queries many times faster, and some it answers unknown to incrementally.
func StartOnce(ctx context.Context, bin string) (*Solver, error) { return run(ctx, bin, false, true) }

// StartOnceModelless is StartOnce without models: cvc5 then takes another strategy, many times faster on some
// queries and slower on others, so a check that only needs sat or unsat may race both.
func StartOnceModelless(ctx context.Context, bin string) (*Solver, error) {
	return run(ctx, bin, false, false)
}

func run(ctx context.Context, bin string, incremental, models bool) (_ *Solver, err error) {
	pl, err := budgetOf(ctx).acquire(ctx)
	if err != nil {
		return nil, err
	}
	s := &Solver{ctx: ctx, stderr: &tail{}, free: pl.free, models: models}
	defer func() {
		if err != nil {
			s.free()
		}
	}()
	var args []string
	if incremental {
		args = []string{"--incremental"}
	}
	s.cmd = exec.CommandContext(ctx, bin, args...) //nolint:gosec // bin comes from Find: bundled or PATH
	s.cmd.Stderr = s.stderr
	s.cmd.Dir = os.TempDir() // not the checkout: a relative path the solver opens lands nowhere useful
	s.cmd.WaitDelay = time.Second
	dieWithParent(s.cmd)
	stdin, err := s.cmd.StdinPipe()
	if err != nil {
		return nil, err
	}
	stdout, err := s.cmd.StdoutPipe()
	if err != nil {
		return nil, err
	}
	if err := s.cmd.Start(); err != nil {
		return nil, err
	}
	pl.watch(s.cmd.Process.Pid)
	s.stdin, s.in, s.out = stdin, bufio.NewWriter(stdin), newReader(stdout, 1<<16)
	if err := s.Do(s.startOptions()...); err != nil {
		_ = s.Close()
		return nil, err
	}
	if s.Name, err = s.info(":name"); err == nil {
		s.Version, err = s.info(":version")
	}
	if err != nil {
		_ = s.Close()
		return nil, err
	}
	return s, nil
}

// info is a (get-info key) answer's value, e.g. "cvc5" for :name.
func (s *Solver) info(key string) (string, error) {
	r, err := s.Ask("(get-info " + key + ")")
	if err != nil || len(r.List) != 2 {
		return "", err
	}
	return term.Printable(strings.Trim(r.List[1].Atom, `"`)), nil
}

// unread is how many commands Do sends before it reads their answers, which must fit in the smallest pipe, 4 kB: else
// both sides wait for the other to read.
const unread = 1 << 8

// Do sends commands that answer success (declarations, assertions, push, pop, options). Waiting for each one's answer
// would take longer than most of them do.
func (s *Solver) Do(cmds ...string) error {
	for some := range slices.Chunk(cmds, unread) {
		if err := s.send(some...); err != nil {
			return err
		}
		var other error
		for _, c := range some { // all of them, so that the next command reads its own answer
			r, err := s.answer()
			if err != nil {
				return err
			}
			if r.Atom != "success" && other == nil {
				other = fmt.Errorf("solver: %s answered %s", c, r)
			}
		}
		if other != nil {
			return other
		}
	}
	return nil
}

// Reset clears every declaration, assertion and option, then sets those it started with: the next script runs as in
// a fresh solver, but for what cvc5 keeps internally, without waiting for a slot and memory again.
func (s *Solver) Reset() error {
	if s.err != nil {
		return s.err
	}
	// cvc5 answers (reset) with nothing, as it clears print-success: read up to get-info's answer
	_, _ = s.in.WriteString("(reset)\n(get-info :name)\n")
	if err := s.in.Flush(); err != nil {
		return s.fail(err)
	}
	for {
		r, err := s.out.next()
		if err != nil {
			return s.fail(err)
		}
		if r.IsList {
			break
		}
	}
	return s.Do(s.startOptions()...)
}

// startOptions are the options a solver starts with.
func (s *Solver) startOptions() []string {
	opts := []string{"(set-option :print-success true)"}
	if s.models {
		opts = append(opts, StartOptions()...)
	}
	return opts
}

// Check is (check-sat).
func (s *Solver) Check() (Result, error) {
	if s.limit <= 0 {
		return s.check()
	}
	over := time.AfterFunc(2*s.limit+time.Second, func() { _ = s.cmd.Process.Kill() })
	r, err := s.check()
	if !over.Stop() { // killed, whatever it answered
		s.err = ErrOverdue
		_ = s.Close()
		return Unknown, ErrOverdue
	}
	return r, err
}

// Incomplete reports, right after a Check answered unknown, whether cvc5 can't decide the query's fragment rather
// than ran out of time.
func (s *Solver) Incomplete() bool {
	why, err := s.info(":reason-unknown")
	return err == nil && why == "incomplete"
}

func (s *Solver) check() (Result, error) {
	r, err := s.Ask("(check-sat)")
	if err != nil {
		return "", err
	}
	switch res := Result(r.Atom); res {
	case Sat, Unsat, Unknown:
		return res, nil
	}
	return "", fmt.Errorf("solver: check-sat answered %s", r)
}

// SetTimeout bounds each later check-sat; the answer is unknown when it runs out. Zero removes the bound.
func (s *Solver) SetTimeout(d time.Duration) error {
	s.limit = d
	return s.Do(TimeoutCmd(d))
}

// TimeoutCmd is the command SetTimeout sends.
func TimeoutCmd(d time.Duration) string {
	return fmt.Sprintf("(set-option :tlimit-per %d)", d.Milliseconds())
}

// ResourceCmd bounds each later check-sat by cvc5's resource units, which don't depend on the machine or its load.
func ResourceCmd(units int64) string { return fmt.Sprintf("(set-option :rlimit-per %d)", units) }

// Tuning is the options for quantified queries over arrays and datatypes. cvc5 needs its extended array solver for
// constant arrays, and enumerating instances completes quantifier reasoning where matching alone answers unknown.
func Tuning() []string {
	return []string{"(set-option :arrays-exp true)", "(set-option :enum-inst true)"}
}

// PlainArrays undoes Tuning's extended array solver, which leaves unknown some queries that cvc5 proves at once without
// it, such as with a tuple of maps stored. cvc5 then refuses constant arrays.
func PlainArrays() []string { return []string{"(set-option :arrays-exp false)"} }

// RawTuning turns off cvc5's simplifier, for a query too big for it: it checks no time limit.
func RawTuning() []string { return []string{"(set-option :simplification none)"} }

// RefuteTuning is what checks that assumptions don't contradict each other need on top of Tuning: E-matching leaves
// contradicting axioms unknown that model-based instantiation refutes in no time.
func RefuteTuning() []string { return []string{mbqi} }

// LeanTuning is what a query with few assumptions takes on top of Tuning: cvc5's conflict-based instances lead it astray
// on some that matching alone proves, and the solver racing it has them.
func LeanTuning() []string { return []string{"(set-option :cbqi false)"} }

// UpdateTuning is what a query whose quantifiers read updated arrays may need on top of Tuning: cvc5 turns such a read
// into a case split, which leaves matching no pattern, and its extended rewriter takes that apart again. It slows
// other queries down.
func UpdateTuning() []string { return []string{"(set-option :ext-rewrite-quant true)"} }

// CoreTuning makes the solver keep what an unsat core needs; before set-logic.
func CoreTuning() []string { return []string{"(set-option :produce-unsat-cores true)"} }

// FiniteTuning makes cvc5 look for models whose uninterpreted sorts are finite.
func FiniteTuning() []string { return []string{"(set-option :finite-model-find true)"} }

// mbqi turns on model-based instantiation; cvc5 rejects some array queries with it.
const mbqi = "(set-option :mbqi true)"

// SearchTuning is what searching for models needs on top of Tuning: cvc5's lazy array lemmas make unrolled
// transitions exponentially slow. Model-based instantiation shows quantified init conditions sat, but cvc5 rejects
// some array queries with it.
func SearchTuning(withMBQI bool) []string {
	opts := []string{"(set-option :arrays-eager-lemmas true)"}
	if withMBQI {
		opts = append(opts, mbqi)
	}
	return opts
}

// commands are the SMT-LIB commands Ask sends; echo, include and anything else a solver offers are refused.
var commands = map[string]bool{
	"assert": true, "check-sat": true, "check-sat-assuming": true, "declare-const": true, "declare-datatype": true,
	"declare-datatypes": true, "declare-fun": true, "declare-sort": true, "define-fun": true, "define-fun-rec": true,
	"define-funs-rec": true, "define-sort": true, "exit": true, "get-assertions": true, "get-assignment": true,
	"get-info": true, "get-model": true, "get-option": true, "get-proof": true, "get-unsat-assumptions": true,
	"get-unsat-core": true, "get-value": true, "pop": true, "push": true, "reset": true, "reset-assertions": true,
	"set-info": true, "set-logic": true, "set-option": true,
}

// options are what set-option may set: none that name files (:regular-output-channel and the like).
var options = map[string]bool{
	":print-success": true, ":produce-models": true, ":produce-unsat-cores": true, ":produce-unsat-assumptions": true,
	":produce-proofs": true, ":produce-assignments": true, ":incremental": true, ":random-seed": true,
	":tlimit-per": true, ":timeout": true, ":rlimit-per": true, ":arrays-exp": true,
	":enum-inst": true, ":cbqi": true, ":ext-rewrite-quant": true, ":arrays-eager-lemmas": true, ":mbqi": true, ":finite-model-find": true,
	":simplification": true,
}

// check accepts one command from the allowed set, so text built from a program can't smuggle in a second command
// (an injected reply would also shift every later answer).
func check(cmd string) error {
	parts, err := Parse(cmd)
	if err != nil {
		return err
	}
	if len(parts) != 1 || !parts[0].IsList || len(parts[0].List) == 0 {
		return fmt.Errorf("solver: not one command: %.80s", cmd)
	}
	c := parts[0].List
	if !commands[c[0].Atom] || c[0].Atom == "set-option" && (len(c) < 2 || !options[c[1].Atom]) {
		return fmt.Errorf("solver: refused: %.80s", cmd)
	}
	return nil
}

// Symbol quotes name as an SMT-LIB symbol, |name|; a name holding | or \ can't be one.
func Symbol(name string) (string, error) {
	if strings.ContainsAny(name, `|\`) {
		return "", fmt.Errorf("solver: %q can't be an SMT-LIB symbol", name)
	}
	return "|" + name + "|", nil
}

// String quotes s as an SMT-LIB string literal, where "" is a quote.
func String(s string) (string, error) {
	var b strings.Builder
	b.WriteByte('"')
	for _, r := range s {
		switch {
		case r == '"':
			b.WriteString(`""`)
		case r >= ' ' && r <= '~' && r != '\\':
			b.WriteRune(r)
		case r <= 0x2FFFF: // SMT-LIB strings reach code point 0x2FFFF
			fmt.Fprintf(&b, `\u{%x}`, r)
		default:
			return "", fmt.Errorf("SMT-LIB strings have no %q", r)
		}
	}
	b.WriteByte('"')
	return b.String(), nil
}

// Unquote is the string an SMT-LIB string literal a stands for; false when a isn't one.
func Unquote(a string) (string, bool) {
	if len(a) < 2 || a[0] != '"' || a[len(a)-1] != '"' {
		return "", false
	}
	s := strings.ReplaceAll(a[1:len(a)-1], `""`, `"`)
	var b strings.Builder
	for i := 0; i < len(s); i++ {
		if strings.HasPrefix(s[i:], `\u{`) {
			if end := strings.IndexByte(s[i:], '}'); end > 0 {
				if r, err := strconv.ParseInt(s[i+3:i+end], 16, 32); err == nil {
					b.WriteRune(rune(r)) // 32 bits, parsed as such
					i += end
					continue
				}
			}
		}
		b.WriteByte(s[i])
	}
	return b.String(), true
}

// Values asks the model's value of each term, with let bindings expanded.
func (s *Solver) Values(terms []string) ([]Sexp, error) {
	if len(terms) == 0 {
		return nil, nil
	}
	r, err := s.Ask("(get-value (" + strings.Join(terms, " ") + "))")
	if err != nil {
		return nil, err
	}
	if !r.IsList || len(r.List) != len(terms) {
		return nil, fmt.Errorf("solver: get-value gave %d values for %d terms", len(r.List), len(terms))
	}
	out := make([]Sexp, len(terms))
	for i, pair := range r.List {
		if !pair.IsList || len(pair.List) != 2 {
			return nil, fmt.Errorf("solver: bad get-value reply %s", pair)
		}
		out[i] = unlet(pair.List[1], nil)
	}
	return out, nil
}

// Ask sends one command and reads its reply, e.g. (get-model) or (get-value (x)).
func (s *Solver) Ask(cmd string) (Sexp, error) {
	if err := s.send(cmd); err != nil {
		return Sexp{}, err
	}
	return s.answer()
}

// send sends cmds, or none if one is refused.
func (s *Solver) send(cmds ...string) error {
	if s.err != nil {
		return s.err
	}
	for _, c := range cmds {
		if err := check(c); err != nil {
			return err
		}
	}
	for _, c := range cmds {
		_, _ = s.in.WriteString(c) // a bufio write error resurfaces in Flush
		_ = s.in.WriteByte('\n')
	}
	if err := s.in.Flush(); err != nil {
		return s.fail(err)
	}
	return nil
}

// answer reads the reply to the first command sent whose reply wasn't read yet.
func (s *Solver) answer() (Sexp, error) {
	r, err := s.out.next()
	if err != nil {
		return Sexp{}, s.fail(err)
	}
	if r.IsList && len(r.List) == 2 && r.List[0].Atom == "error" {
		e := &Error{Msg: term.Printable(strings.ReplaceAll(strings.Trim(r.List[1].Atom, `"`), `""`, `"`))}
		s.err = e
		_ = s.Close()
		return Sexp{}, e
	}
	return r, nil
}

// fail records why the solver stopped answering: cancellation, or its exit with the end of its stderr. A crash is an
// Error, as it is the query that does it; not one before the solver said its name, which every query would meet.
func (s *Solver) fail(err error) error {
	switch {
	case s.ctx.Err() != nil:
		err = s.ctx.Err()
	case errors.Is(err, syscall.EPIPE), runtime.GOOS == "windows" && errors.Is(err, syscall.Errno(232)): // ERROR_NO_DATA
		// gone with commands unread: what it still said tells why
		for {
			if _, err := s.answer(); err != nil {
				return err
			}
		}
	case errors.Is(err, io.EOF), errors.Is(err, io.ErrUnexpectedEOF), errors.Is(err, io.ErrClosedPipe):
		_ = s.cmd.Wait()
		said := fmt.Sprintf("(%v): %s", s.cmd.ProcessState, term.Printable(strings.Join(strings.Fields(s.stderr.String()), " ")))
		err = errors.New("solver exited " + said)
		if s.Name != "" && crashed(s.cmd.ProcessState) {
			err = &Error{Msg: "it crashed " + said}
		}
	}
	s.err = err
	_ = s.Close()
	return err
}

// crashed says whether a process ended by its own fault, rather than being killed.
func crashed(ps *os.ProcessState) bool {
	if runtime.GOOS == "windows" { // the exit code is an NTSTATUS error, but Ctrl-C's
		code := int64(ps.ExitCode())
		return code >= 0xC0000000 && code != 0xC000013A
	}
	ws, ok := ps.Sys().(syscall.WaitStatus)
	return ok && slices.Contains([]syscall.Signal{syscall.SIGSEGV, syscall.SIGBUS, syscall.SIGABRT, syscall.SIGFPE}, ws.Signal())
}

// Close asks the solver to exit and kills it if it doesn't within a second.
func (s *Solver) Close() error {
	defer s.free()
	if s.cmd.ProcessState != nil {
		return nil
	}
	if s.err == nil {
		s.err = errors.New("solver closed")
		_, _ = s.in.WriteString("(exit)\n")
		_ = s.in.Flush()
	}
	_ = s.stdin.Close()
	kill := time.AfterFunc(time.Second, func() { _ = s.cmd.Process.Kill() })
	defer kill.Stop()
	if err := s.cmd.Wait(); err != nil && s.ctx.Err() == nil {
		return err
	}
	return nil
}

// tail keeps the last few KB a solver wrote to stderr, for error messages.
type tail struct {
	mu  sync.Mutex
	buf []byte
}

const tailSize = 4 << 10

func (t *tail) Write(p []byte) (int, error) {
	t.mu.Lock()
	defer t.mu.Unlock()
	t.buf = append(t.buf, p...)
	if over := len(t.buf) - tailSize; over > 0 {
		t.buf = append(t.buf[:0], t.buf[over:]...)
	}
	return len(p), nil
}

func (t *tail) String() string {
	t.mu.Lock()
	defer t.mu.Unlock()
	return string(t.buf)
}

// Starter starts a solver: Start, StartOnce or StartOnceModelless.
type Starter func(ctx context.Context, bin string) (*Solver, error)

// Racer is a solver to start and what to ask it.
type Racer struct {
	Start Starter
	Check func(*Solver) (Result, error)
	Along bool // starts with the racer before it, not delay after: it doesn't push back those after it
}

// Race runs each racer once the one before has run delay or answered neither sat nor unsat (an Along one with it):
// the first sat or unsat wins and the others are killed. Else it is the first answer without an error, or the first error.
func Race(ctx context.Context, bin string, delay time.Duration, racers ...Racer) (Result, error) {
	rctx, kill := context.WithCancel(ctx)
	defer kill()
	type answer struct {
		r   Result
		err error
	}
	answers := make(chan answer, len(racers))
	run := func(c Racer) {
		r, err := runOne(rctx, bin, c.Start, c.Check)
		answers <- answer{r, err}
	}
	timer := time.NewTimer(delay)
	defer timer.Stop()
	var best *answer
	for next, pending := 0, 0; pending > 0 || next < len(racers); {
		if next < len(racers) {
			go run(racers[next])
			next, pending = next+1, pending+1
			for ; next < len(racers) && racers[next].Along; next, pending = next+1, pending+1 {
				go run(racers[next])
			}
			timer.Reset(delay)
		}
		select {
		case <-timer.C:
		case a := <-answers:
			pending--
			if a.err == nil && (a.r == Sat || a.r == Unsat) {
				return a.r, nil
			}
			if best == nil || best.err != nil && a.err == nil {
				best = &a
			}
		}
	}
	return best.r, best.err // racers is never empty
}

// runOne runs check in a solver start starts, killed when it returns.
func runOne(ctx context.Context, bin string, start Starter, check func(*Solver) (Result, error)) (Result, error) {
	sctx, kill := context.WithCancel(ctx)
	s, err := start(sctx, bin)
	if err != nil {
		kill()
		return Unknown, err
	}
	defer func() { kill(); _ = s.Close() }() // killed first: Close would wait for cvc5 to tear down gracefully
	return check(s)
}
