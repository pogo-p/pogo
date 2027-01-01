package p_test

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
	"github.com/pogo-p/pogo/internal/pload"
	"github.com/pogo-p/pogo/internal/smt"
)

// TestProofErrors: the proof language's static errors.
func TestProofErrors(t *testing.T) {
	head := "event e: (x: int);\nmachine M { var v: int; start state S { on e do (p: (x: int)) {} } }\n"
	for _, c := range []struct{ src, want string }{
		{"invariant a: 1;", "type mismatch"},
		{"invariant a: forall (m: M) :: m.w == 0;", "M has no variable w"},
		{"invariant a: forall (q: e) :: q.y == 0;", "e's payload has no field y"},
		{"invariant a: forall (m: machine) :: m is T;", "unknown machine, event or state T"},
		{"invariant a: forall new (m: machine) :: true;", "take one event variable"},
		{"invariant a: forall (q: e) :: inflight q && q.x == 1;", ""},
		{"invariant a: true; invariant b: true; Proof { prove a using b; prove b using a; }", "depends on itself"},
		{"pure f(x: int): bool = x; ", "type mismatch"},
		{"invariant a: forall (m: M, q: e) :: q targets m && m is S ==> m.v >= 0;", ""},
		{"machine N { var b: bool; start state S { entry { b = forall (m: M) :: m.v > 0; } } }", "a quantifier only goes in"},
		{"machine N { var r: M; start state S { entry { assert r.v == 0; } } }", ""},
		{"machine N { var r: M; var i: int; start state S { entry { i = r.v; } } }", "has no fields"},
		{"invariant a: forall (m: M) :: started m;", ""},
		{"invariant a: forall (q: e) :: started q;", "type mismatch"},
		{"machine N { var b: bool; start state S { entry { b = started this; } } }", "started only goes in"},
		{"machine N { var b: bool; start state S { entry { b = this is M; } } }", ""},
		{"machine N { var r: M; var b: bool; start state S { entry { b = r is S; } } }", "is on a state only goes in"},
		{"machine N { start state S { on e goto S; } }\ninvariant a: forall (n: N) :: started n;", "a goto leads back into S"},
		{"machine N { start state S { entry { goto T; } } state T { entry { goto S; } } }\ninvariant a: forall (m: machine) :: started m;", "a goto leads back into S"},
		{"fun f(): int { return choose(3); }\nfun g(): int { return f(); }\ninvariant a: g() == 1;", "a proof can't call g"},
		{"fun f(): int { return 1; }\ninvariant a: f() == 1;", ""},
		{"machine N { var started: bool; start state S { entry { started = !started && started; } } }\ninvariant started: true; Proof { prove started using started; }", ""},
		{"invariant a: forall (m: M) :: waiting m || waiting m for e;", ""},
		{"invariant a: forall (q: e) :: waiting q;", "type mismatch"},
		{"invariant a: forall (m: M) :: waiting m for eNone;", "unknown event eNone"},
		{"machine N { var b: bool; start state S { entry { b = waiting this; } } }", "waiting only goes in"},
		{"machine N { var waiting: bool; start state S { entry { waiting = !waiting && waiting; } } }", ""},
		{"param waiting: bool;\ntest param (waiting in [true]) assume waiting t1 [main=M]: { M };", ""},
		{"param started: bool;\ntest param (started in [true]) assume started t1 [main=M]: { M };\ninvariant a: forall (m: M) :: started m;", ""},
		{"param waiting: bool; param n: int;\ntest param (n in [1, 2], waiting in [true]) assume n > 0 && waiting pairwise t1 [main=M]: { M };", ""},
		{"invariant a: forall (q: e, r: event, m: M) :: q before r && !(r before m) ==> q before m;", ""},
		{"invariant a: forall (q: e, m: M) :: m before q;", "M is not an event"},
		{"invariant a: forall (q: e) :: q before 3;", "type mismatch"},
		{"machine N { var b: bool; start state S { entry { b = this before this; } } }", "before only goes in"},
		{"machine N { var before: bool; start state S { entry { before = !before && before; if (before) before = false; } } }", ""},
		{"machine N { start state S { entry { before(1); } } fun before(n: int) { } }\ninvariant before: true; Proof { prove before using before; }", ""},
		{"param before: bool;\ntest param (before in [true]) assume before before [main=M]: { M };", ""},
		{"axiom forall (q: e, m: M) :: !(q before m);", "an axiom can't read what changes"},
		{"axiom forall (m: M) :: !(waiting m);", "an axiom can't read what changes"},
		{"axiom forall (m: M) :: m is S;", "an axiom can't read what changes"},
		{"axiom forall (m: M) :: m.v == 0;", "an axiom can't read what changes"},
		{"axiom forall (q: e) :: !(inflight q);", "an axiom can't read what changes"},
		{"pure busy(m: M): bool = started m;\naxiom forall (m: M) :: busy(m);", "an axiom can't read what changes"},
		{"pure low(q: e): bool;\naxiom forall (q: e) :: low(q) ==> q.x < 3;", ""},
	} {
		_, err := parse(t, head+c.src)
		switch {
		case c.want == "" && err != nil:
			t.Errorf("%s: %v", c.src, err)
		case c.want != "" && (err == nil || !strings.Contains(err.Error(), c.want)):
			t.Errorf("%s: got %v, want %q", c.src, err, c.want)
		}
	}
}

// failures renders each unproved obligation as "step: what (verdict)".
func failures(res *p.VerifyResult) []string {
	var out []string
	for _, f := range res.Failures() {
		out = append(out, f.Step+": "+f.What+" ("+string(f.Verdict)+")")
	}
	return out
}

// vacuous is how a command whose premises and goals contradict each other fails.
const vacuous = "every step: the premises and goals don't contradict each other (contradictory)"

// contradictoryFill contradicts itself, as a missing key reads one value: E-matching alone answers unknown.
const contradictoryFill = "pure fill(s: map[int, int], v: int): map[int, int];\n" +
	"axiom forall (s: map[int, int], v: int, i: int) :: (i in fill(s, v)) == (i in s) && fill(s, v)[i] == v;"

// startWarning is verify's warning of init conditions no start at P's defaults satisfies, or "".
func startWarning(res *p.VerifyResult) string {
	if i := slices.IndexFunc(res.Warnings, func(w string) bool { return strings.Contains(w, "no start with") }); i >= 0 {
		return res.Warnings[i]
	}
	return ""
}

// startWarned fails unless verify warned of the start exactly for the tutorials, in dir, that no start entry fits.
func startWarned(t *testing.T, dir string, res *p.VerifyResult) {
	t.Helper()
	want := map[string]bool{
		"6_DistributedLock": true, // a node already holds the lock at an epoch above 0
		"8_LockServer":      true, // the server already holds the lock, and every node knows the server
	}[filepath.Base(dir)]
	if got := startWarning(res) != ""; got != want {
		t.Errorf("start warning %v, want %v: %q", got, want, res.Warnings)
	}
}

// TestVerifyCorrected: the corrected copies of the tutorials pogo can't prove (testdata/pogo/verify) prove. What it
// can't prove of P's own is in pogo-testcases (p/proofs.tsv).
func TestVerifyCorrected(t *testing.T) {
	dirs, err := filepath.Glob(filepath.Join(testdataRoot, "pogo/verify/*"))
	if err != nil || len(dirs) == 0 {
		t.Fatalf("no corrected tutorials: %v", err)
	}
	for _, dir := range dirs {
		t.Run(filepath.Base(dir), func(t *testing.T) {
			t.Parallel()
			prog, err := pload.Load([]string{dir}, nil)
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 4, Timeout: 30 * time.Second})
			if err != nil {
				t.Fatal(err)
			}
			if !res.OK() {
				t.Errorf("not proved: %q, unproven premises %q", failures(res), res.Unproven)
			}
			startWarned(t, dir, res)
		})
	}
}

// TestVerifyTutorialWarnings: on P's tutorials verify warns of a start that no entry makes, where it should, and of
// nothing left unchecked.
func TestVerifyTutorialWarnings(t *testing.T) {
	dirs, err := filepath.Glob(filepath.Join(testdataRoot, "pogo/tutorial/[5-8]_*")) // 3 takes 15 s
	if err != nil || len(dirs) == 0 {
		t.Fatalf("no tutorials: %v", err)
	}
	for _, dir := range dirs {
		t.Run(filepath.Base(dir), func(t *testing.T) {
			t.Parallel()
			prog, err := pload.Load([]string{dir}, nil)
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 2 * time.Second, Strategy: p.StrategyProof})
			if err != nil {
				t.Fatal(err)
			}
			startWarned(t, dir, res)
			for _, w := range res.Warnings {
				if strings.Contains(w, "not checked that") {
					t.Error(w)
				}
			}
		})
	}
}

// TestVerifyMutations: breaking a tutorial makes pogo verify fail, at the invariant the change breaks.
func TestVerifyMutations(t *testing.T) {
	for _, m := range []struct {
		name, dir, file, old, new, want string
	}{
		{"lock kept on grant", "pogo/tutorial/6_DistributedLock", "PSrc/System.p", "held = false;", "",
			"Node.Act on eGrant: invariant safety_no_lock_while_transfer"},
		{"contradictory init", "pogo/tutorial/6_DistributedLock", "PSrc/System.p", "Theorem safety {",
			"init-condition forall (n: Node) :: !n.held;\nTheorem safety {", "initial states: the init conditions don't contradict each other"},
		{"contradictory axiom", "pogo/tutorial/6_DistributedLock", "PSrc/System.p", "Theorem safety {",
			contradictoryFill + "\nTheorem safety {",
			"initial states: the axioms and init conditions don't contradict each other"},
		{"key kept on reshard", "pogo/tutorial/7_ShardedKV", "PSrc/System.p", "kv -= (e.reshard_key);", "",
			"Node.Serving on eReshard: invariant Safety_transfer_means_no_owner"},
		{"key kept on reshard, corrected", "pogo/verify/7_ShardedKV", "PSrc/System.p", "kv -= (e.reshard_key);", "",
			"Node.Serving on eReshard: invariant Safety_transfer_means_no_owner"},
		{"accept keeps the promise", "pogo/verify/4_Paxos", "PSrc/System.p",
			"(TLA+ Paxos's Phase2b sets maxBal too)\n                highestPrepare = req.proposalId;", "(TLA+ Paxos's Phase2b sets maxBal too)",
			"Acceptor.Waiting on eAccept: invariant acceptors_accepted_below_promised"},
		{"reported value ignored", "pogo/verify/4_Paxos", "PSrc/System.p", "valueToPropose = highestAcceptedValue;",
			"valueToPropose = proposedValue;", "Proposer.Preparing on ePromise: invariant choosable_safe_at"},
		{"voting twice", "pogo/verify/5_Consensus", "PSrc/System.p", "voted = true;", "",
			"Node.RequestVoting on eRequestVote: invariant quorum_votes_vote_means_voted"},
		{"smaller vote forwarded", "pogo/tutorial/3_RingLeaderVerification", "PSrc/System.p", "} else if (le(this, n.voteFor)) {",
			"} else if (le(n.voteFor, this)) {", "Server.Proposing on eNominate: invariant lemmas_NoBypass"},
		{"abort accepted", "pogo/tutorial/2_TwoPhaseCommitVerification/Single", "PSrc/System.p", "on eAbort do {\n            goto Rejected;",
			"on eAbort do {\n            goto Accepted;", "Participant.Undecided on eAbort: invariant"},
		{"commit before all prepared", "pogo/tla", "TwoPhase.p", "if (prepared == rms()) {", "if ($) {",
			"TM.Init on ePrepared: invariant Inv_tm_committed"},
		{"distance not counted", "pogo/tla", "SpanTree.p", "Reach(p.d + 1, p.from);", "Reach(p.d, p.from);",
			"Node.Running on eDist: invariant Tree_mom_closer"},
		{"pour overflows", "pogo/search", "DieHard.p", "small = small - (5 - big);", "small = small - (4 - big);",
			"Jugs.Pour on eStep: invariant TypeOK_jugs"},
		{"unguarded routing invariant", "pogo/tla", "TwoPhase.p", "Theorem TCConsistent {",
			"Theorem TCConsistent {\n    invariant commit_only_to_rms: forall (e: eCommit, m: machine) :: e targets m ==> m is RM;",
			vacuous},
	} {
		t.Run(m.name, func(t *testing.T) {
			t.Parallel()
			prog := mutated(t, m.dir, m.file, m.old, m.new)
			// a broken invariant can't be proved under any limit: a short one only answers sooner
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 2 * time.Second})
			if err != nil {
				t.Fatal(err)
			}
			failed := failures(res)
			if res.OK() || !slices.ContainsFunc(failed, func(f string) bool { return strings.HasPrefix(f, m.want) }) {
				t.Errorf("failures %q, want one starting %q", failed, m.want)
			}
		})
	}
}

// TestVerifyRejectedConsistency: axioms that contradict each other beside axioms over sets fail every command's check
// that its premises and goals don't; cvc5 rejects one of the three, which only the retry refutes, dumped beside it.
func TestVerifyRejectedConsistency(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	prog := mutated(t, "pogo/verify/5_Consensus", "PSrc/System.p", "pure isQuorum(s: set[machine]): bool;",
		"pure isQuorum(s: set[machine]): bool;\n"+contradictoryFill)
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 2 * time.Second, Dump: dir})
	if err != nil {
		t.Fatal(err)
	}
	failed := failures(res)
	if n := strings.Count(strings.Join(failed, "\n"), vacuous); n != 3 {
		t.Errorf("%d of 3 commands' premises refuted: %q; warnings %q", n, failed, res.Warnings)
	}
	bin, _, err := smt.Find()
	if err != nil {
		t.Fatal(err)
	}
	answer := func(script string) string { // an error's text if the solver rejects it
		out, _ := exec.CommandContext(t.Context(), bin, script).CombinedOutput() //nolint:gosec // the solver under test
		return strings.TrimSpace(string(out))
	}
	retries, err := filepath.Glob(filepath.Join(dir, "*.retry.smt2"))
	if err != nil {
		t.Fatal(err)
	}
	if !slices.ContainsFunc(retries, func(retry string) bool {
		return answer(retry) == "unsat" && strings.Contains(answer(strings.Replace(retry, ".retry", "", 1)), "write-chains")
	}) {
		t.Errorf("no dumped check the solver rejects has a retry it refutes: %q", retries)
	}
}

// TestVerifyDumpPath: a newline in the program's path doesn't end the comment that names it in a dumped script, which
// would run what follows as solver commands.
func TestVerifyDumpPath(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	prog, err := p.Parse(p.Source{Name: "a\n(echo \"planted\")\n/t.p",
		Text: "machine M { start state S { } }\nTheorem T { invariant t: forall (m: M) :: m == m; }"})
	if err != nil {
		t.Fatal(err)
	}
	if _, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategyProof, Workers: 2, Timeout: time.Second, Dump: dir}); err != nil {
		t.Fatal(err)
	}
	dumped, err := filepath.Glob(filepath.Join(dir, "*.smt2"))
	if err != nil {
		t.Fatal(err)
	}
	named := 0
	for _, name := range dumped {
		b, err := os.ReadFile(name) //nolint:gosec // the test's own files
		if err != nil {
			t.Fatal(err)
		}
		if strings.Contains(string(b), "planted") {
			named++
		}
		if strings.Contains(string(b), "\n(echo") {
			t.Errorf("%s runs a command from the path:\n%.300s", filepath.Base(name), b)
		}
	}
	if named == 0 {
		t.Errorf("none of %d scripts names the program", len(dumped))
	}
}

// TestVerifySameQueries: two runs give the solver the same queries, so neither their time nor their verdicts vary by them.
func TestVerifySameQueries(t *testing.T) {
	t.Parallel()
	prog, err := parse(t, `event eGo: int; event eBack: machine;
spec Low observes eGo { var low: int; var sum: int; var seen: set[int]; start state S { on eGo do (n: int) { if (n < low) { low = n; } sum = sum + n; seen += (n); goto T; } }
  state T { on eGo do (n: int) { sum = sum - n; low = 0; goto S; } } }
spec High observes eGo { var high: int; var last: int; start state S { on eGo do (n: int) { if (n > high) { high = n; } last = n; } } }
fun add(n: int, k: int): int { var a: int; var b: int; var c: int; a = n; b = k; if (n > k) { c = a + b; } else { c = a - b; } return c; }
machine Main { var a: int; var b: int; var c: map[int, int]; var d: set[int]; var f: bool;
  start state S { entry { send this, eGo, 1; }
    on eGo do (n: int) { var x: int; var y: int; var z: int;
      foreach (x in d) { if (x > n) { a = a + x; c[x] = n; } else { b = b + 1; f = !f; } y = add(x, n); }
      while (z < n) { z = z + 1; y = y + z; if (y == 3) { b = 0; goto T; } }
      a = y; send this, eBack, this; } ignore eBack; }
  state T { entry { a = add(a, b); d = default(set[int]); } ignore eGo; on eBack goto S with (m: machine) { b = 0; } } }
Theorem Same { invariant same: forall (m: Main) :: m == m; }
Proof P { prove Same; }`)
	if err != nil {
		t.Fatal(err)
	}
	var runs [2]map[string]string
	for i := range runs {
		dir := t.TempDir()
		if _, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 8, Timeout: time.Second, Deterministic: true,
			Strategy: p.StrategyProof, Dump: dir}); err != nil {
			t.Fatal(err)
		}
		runs[i] = map[string]string{}
		scripts, _ := filepath.Glob(filepath.Join(dir, "*.smt2"))
		for _, s := range scripts {
			b, err := os.ReadFile(s) //nolint:gosec // the test's own files
			if err != nil {
				t.Fatal(err)
			}
			runs[i][filepath.Base(s)] = string(b)
		}
	}
	differ := 0
	for name, s := range runs[0] {
		if runs[1][name] != s {
			differ++
		}
	}
	if differ > 0 || len(runs[0]) != len(runs[1]) || len(runs[0]) == 0 {
		t.Errorf("%d of %d queries differ, %d in the second run", differ, len(runs[0]), len(runs[1]))
	}
}

// TestVerifyDeterministic: with Deterministic, the limits are cvc5 resource units, sent to every solver and dumped with
// each script, and the verdicts are the same at one worker as at eight.
func TestVerifyDeterministic(t *testing.T) {
	t.Parallel()
	prog, err := pload.Load([]string{filepath.Join(testdataRoot, "pogo/verify/6_DistributedLock/PSrc")}, nil)
	if err != nil {
		t.Fatal(err)
	}
	var verdicts [][]string
	for _, workers := range []int{1, 8} {
		dir := t.TempDir()
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: workers, Timeout: 3 * time.Second, Deterministic: true,
			Strategy: p.StrategyProof, Dump: dir})
		if err != nil {
			t.Fatal(err)
		}
		if !res.OK() {
			t.Errorf("%d workers: %q", workers, failures(res))
		}
		var vs []string
		for _, r := range res.Results {
			for _, o := range r.Obligations {
				vs = append(vs, string(o.Verdict))
			}
		}
		verdicts = append(verdicts, vs)
		scripts, _ := filepath.Glob(filepath.Join(dir, "*.smt2"))
		timeouts := 0 // obligations' 3 s: consistency checks have 1
		for _, s := range scripts {
			b, err := os.ReadFile(s) //nolint:gosec // the test's own files
			if err != nil || !strings.Contains(string(b), "(set-option :rlimit-per ") {
				t.Fatalf("%s: no resource limit (%v):\n%.400s", s, err, b)
			}
			if strings.Contains(string(b), "(set-option :rlimit-per 1200000)") {
				timeouts++
			}
		}
		if timeouts == 0 {
			t.Errorf("none of %d scripts has 3 s of units", len(scripts))
		}
	}
	if !slices.Equal(verdicts[0], verdicts[1]) {
		t.Errorf("verdicts differ by workers:\n%q\n%q", verdicts[0], verdicts[1])
	}
}

// TestVerifyMachineVarConsistency: cvc5 rejects the consistency checks of variables holding machines with model-based
// instantiation, so they are asked in forms it takes: none goes unchecked, and a contradiction is still refuted.
func TestVerifyMachineVarConsistency(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ name, vars, inits, invs, want string }{
		{"machine", "var of: Proc;", "", "", ""},
		{"set", "var of: Proc; var q: set[Proc];", "", "invariant u: forall (t: Turn, p: Proc) :: p in t.q ==> t.of == p;", ""},
		{"seq", "var q: seq[machine];", "", "", ""}, // an array inside a datatype: no function can stand for it
		{"machine, contradictory inits", "var of: Proc;",
			"init-condition turn() is Turn; init-condition forall (t: Turn) :: t.of is Proc; init-condition forall (t: Turn) :: !(t.of is Proc);",
			"", "initial states: the init conditions don't contradict each other"},
		{"seq, contradictory inits", "var q: seq[Proc];",
			"init-condition turn() is Turn; init-condition forall (t: Turn) :: sizeof(t.q) > 0;\n" +
				"init-condition forall (t: Turn, i: int) :: 0 <= i && i < sizeof(t.q) ==> t.q[i] != t.q[0];",
			"", "initial states: the init conditions don't contradict each other"},
		{"machine, contradictory invariants", "var of: Proc;", "",
			"invariant u: forall (t: Turn) :: t.of is Proc; invariant w: forall (t: Turn) :: !(t.of is Proc); invariant z: turn() is Turn;", vacuous},
	} {
		t.Run(c.name, func(t *testing.T) {
			prog, err := parse(t, "pure turn(): Turn;\nmachine Turn { "+c.vars+" start state Serving { } }\n"+
				"machine Proc { start state Watching { } }\n"+c.inits+"\nTheorem T { invariant t: forall (p: Proc) :: p == p; "+c.invs+" }")
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: time.Second, Strategy: p.StrategyProof})
			if err != nil {
				t.Fatal(err)
			}
			if i := slices.IndexFunc(res.Warnings, func(w string) bool { return strings.Contains(w, "not checked that") }); i >= 0 {
				t.Error(res.Warnings[i])
			}
			contradicts := func(f string) bool { return strings.Contains(f, "contradict") }
			failed := failures(res)
			if c.want == "" && slices.ContainsFunc(failed, contradicts) ||
				c.want != "" && !slices.ContainsFunc(failed, func(f string) bool { return strings.HasPrefix(f, c.want) }) {
				t.Errorf("failures %q, want %q", failed, c.want)
			}
		})
	}
}

// TestVerifyDefaultStart: verify warns, naming them, of init conditions no start at P's default values satisfies, but
// not of a variable the start entry sets, itself or by an event it raises.
func TestVerifyDefaultStart(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ name, entry, inits, want string }{
		{"starts at -1", "", "init-condition forall (m: M) :: m.n == -1;", "t.p:3:16: no start "},
		{"starts at 0", "", "init-condition forall (m: M) :: m.n == 0;", ""},
		{"entry sets -1", "entry { n = -1; }", "init-condition forall (m: M) :: m.n == -1;", ""},
		{"what it raises sets -1", "entry { raise eA; } on eA do { raise eB; } on eB do { n = -1; }",
			"init-condition forall (m: M) :: m.n == -1;", ""},
		{"what it doesn't raise sets -1", "entry { raise eA; } on eA do { } on eB do { n = -1; }",
			"init-condition forall (m: M) :: m.n == -1;", "t.p:3:16: no start "},
		{"one of two", "", "init-condition forall (m: M) :: !m.b;\ninit-condition forall (m: M) :: m.b;", "t.p:4:16: no start "},
		{"only together", "", "init-condition f() == 0 || forall (m: M) :: m.b;\ninit-condition f() == 1 || forall (m: M) :: m.b;",
			"t.p:3:25: no start with a machine of every kind, their variables at P's default values, satisfies the init conditions together"},
		{"no machine yet", "", "init-condition !exists (m: M) :: m == m;", "t.p:3:16: no start with a machine of every kind"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			prog, err := parse(t, "pure f(): int; event eA; event eB;\nmachine M { var n: int; var b: bool; start state S { "+c.entry+" } }\n"+
				c.inits+"\nTheorem T { invariant t: forall (m: M) :: m == m; }")
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: time.Second, Strategy: p.StrategyProof})
			if err != nil {
				t.Fatal(err)
			}
			if w := startWarning(res); (w == "") != (c.want == "") || !strings.HasPrefix(w, c.want) {
				t.Errorf("warnings %q, want one starting %q", res.Warnings, c.want)
			}
		})
	}
}

// mutated loads a copy of testdata dir with old replaced by repl in file; old "" leaves it as is.
func mutated(t *testing.T, dir, file, old, repl string) *p.Program {
	t.Helper()
	tmp := t.TempDir()
	if err := os.CopyFS(tmp, os.DirFS(filepath.Join(testdataRoot, dir))); err != nil {
		t.Fatal(err)
	}
	if old != "" {
		root, err := os.OpenRoot(tmp)
		if err != nil {
			t.Fatal(err)
		}
		defer func() { _ = root.Close() }()
		src, err := root.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(string(src), old) {
			t.Fatalf("%s has no %q", file, old)
		}
		if err := root.WriteFile(file, []byte(strings.Replace(string(src), old, repl, 1)), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	load := tmp
	if file != "" && filepath.Dir(file) == "." { // in a folder of standalone programs
		load = filepath.Join(tmp, file)
	}
	prog, err := pload.Load([]string{load}, nil)
	if err != nil {
		t.Fatal(err)
	}
	return prog
}

// TestVerifyExit: a goto runs the state's exit, so an exit that breaks an invariant fails the step; without the
// exit the same program proves.
func TestVerifyExit(t *testing.T) {
	const prog = `
event e;
machine M {
    var x: int;
    start state A {
        entry { send this, e; }
        %s
        exit { x = %d; }
    }
    state B { }
}
init-condition forall (m: M) :: m.x == 0;
Theorem T { invariant zero: forall (m: M) :: m.x == 0; }
Proof { prove T; }
`
	for _, on := range []string{"on e goto B;", "on e do { goto B; }"} {
		for _, x := range []int{0, 1} {
			src := fmt.Sprintf(prog, on, x)
			prog, err := p.Parse(p.Source{Name: "exit.p", Text: src})
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 10 * time.Second})
			if err != nil {
				t.Fatal(err)
			}
			if got := res.OK(); got != (x == 0) {
				t.Errorf("%s, exit sets x = %d: verified %v, failures %q", on, x, got, failures(res))
			}
		}
	}
}
