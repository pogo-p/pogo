package p

import (
	"context"
	"fmt"
	"os"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/smt"
)

// The ring tutorial as pogo corrects it; testdata/pogo/tutorial has P's own
const ringTutorial = "../../testdata/pogo/verify/3_RingLeaderVerification/PSrc/System.p"

// TestEnumeratePuresRing: on 3 servers the ring tutorial's le (a total order) and btw/right (a cyclic order) have
// 6 * 2 tables, 2 up to renaming the servers. Over machine, as P's original has them, they range over null too,
// which then must be in the ring yet no one's right: no finite world.
func TestEnumeratePuresRing(t *testing.T) {
	bin, _, err := smt.Find()
	if err != nil {
		t.Skip(err)
	}
	src, err := os.ReadFile(ringTutorial)
	if err != nil {
		t.Fatal(err)
	}
	enumerate := func(src string, groups [][]int, most int) *pureWorlds {
		t.Helper()
		prog, err := Parse(Source{Name: "System.p", Text: src})
		if err != nil {
			t.Fatal(err)
		}
		s := prog.MachineByID["Server"]
		pw, err := prog.enumeratePures(t.Context(), bin, []*MachineDecl{s, s, s}, IntRange{}, groups, 1, most)
		if err != nil {
			t.Fatal(err)
		}
		return pw
	}
	if pw := enumerate(overMachines(string(src)), nil, 0); len(pw.tables) != 0 {
		t.Errorf("over machine: %d tables, want none: %s", len(pw.tables), pw.describe(0))
	}
	for _, c := range []struct {
		groups [][]int
		want   int
	}{{nil, 12}, {[][]int{{0, 1, 2}}, 2}} {
		if pw := enumerate(string(src), c.groups, 0); len(pw.tables) != c.want || pw.capped {
			t.Errorf("groups %v: %d tables (capped %v), want %d", c.groups, len(pw.tables), pw.capped, c.want)
		}
	}
	pw := enumerate(string(src), nil, 5)
	if len(pw.tables) != 5 || !pw.capped {
		t.Errorf("max 5: %d tables, capped %v", len(pw.tables), pw.capped)
	}
	if got, ok := pw.value(0, "right", []Value{MachineV{ID: 1, Name: "Server"}}); !ok || got == Null {
		t.Errorf("no right(m0) in %s", pw.describe(0))
	}
}

// TestVerifyFiniteWorld: verify warns that the ring over machine has no finite world, and not the ring over servers.
func TestVerifyFiniteWorld(t *testing.T) {
	if _, _, err := smt.Find(); err != nil {
		t.Skip(err)
	}
	src, err := os.ReadFile(ringTutorial)
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct {
		name, src string
		warns     bool
	}{{"servers", string(src), false}, {"over machine", overMachines(string(src)), true}, {"sizeof", sizeofWorld, false}} {
		prog, err := Parse(Source{Name: "System.p", Text: c.src})
		if err != nil {
			t.Fatal(err)
		}
		res, err := prog.Verify(t.Context(), VerifyOptions{Strategy: StrategyProof, Workers: 2, Timeout: 10 * time.Second})
		if err != nil {
			t.Fatal(err)
		}
		if got := len(res.Warnings) > 0 && strings.Contains(res.Warnings[0], "no finite world"); got != c.warns {
			t.Errorf("%s: warnings %q, want a finite-world warning %v", c.name, res.Warnings, c.warns)
		}
	}
}

// sizeofWorld holds with two nodes and K = 1; cvc5's finite model finding gives up on sizeof's sequences at once.
const sizeofWorld = `machine Node { start state S {} }
pure nodes(): set[machine];
pure K(): int;
init-condition forall (m: machine) :: m in nodes() == m is Node;
init-condition K() >= 1 && sizeof(nodes()) > K();
Lemma l { invariant k: K() >= 1; }
Proof P { prove l; }
`

// overMachines is the ring tutorial quantifying over machine, as P's original does.
func overMachines(src string) string { return strings.ReplaceAll(src, ": Server", ": machine") }

// ringDriver creates n servers in main's start entry; OneLeader fails when two servers win.
func ringDriver(n int) string {
	return fmt.Sprintf(`
event eWon: machine;
spec OneLeader observes eWon {
  var leader: machine;
  start state Watch {
    on eWon do (m: machine) {
      assert leader == null || leader == m, "two leaders";
      leader = m;
    }
  }
}
machine Main {
  start state Init {
    entry {
      var i: int;
      while (i < %d) {
        new Server();
        i = i + 1;
      }
    }
  }
}
test ring [main=Main]: assert OneLeader in { Main, Server };
`, n)
}

// TestCheckRing: pogo check runs the ring tutorial on every ring of 3 its axioms allow; it finds two leaders when a
// server wins on any vote no larger than itself; over machine, the axioms admit no finite ring, which check reports.
func TestCheckRing(t *testing.T) {
	if _, _, err := smt.Find(); err != nil {
		t.Skip(err)
	}
	src, err := os.ReadFile(ringTutorial)
	if err != nil {
		t.Fatal(err)
	}
	won := strings.Replace(string(src), "  state Won {\n", "  state Won {\n    entry { announce eWon, this; }\n", 1)
	for _, c := range []struct {
		name, src, bug string
	}{
		{"servers", won, ""},
		{"wins on a smaller vote", strings.Replace(won, "if (n.voteFor == this)", "if (le(n.voteFor, this))", 1), "two leaders"},
		{"over machine", overMachines(won), "the proof covers no such world"},
	} {
		t.Run(c.name, func(t *testing.T) {
			prog, err := Parse(Source{Name: "System.p", Text: c.src + ringDriver(3)})
			if err != nil {
				t.Fatal(err)
			}
			var test *TestDecl
			for tc, err := range prog.Checks() {
				if err != nil {
					t.Fatal(err)
				}
				test = tc
			}
			r := prog.Check(t.Context(), test, Options{Exhaustive: true, Workers: 2})
			switch {
			case c.bug == "" && r.Bug != nil:
				t.Fatalf("bug: %s\n%s", r.Bug.Msg, strings.Join(r.Bug.Trace, "\n"))
			case c.bug == "" && !r.Complete:
				t.Fatalf("incomplete: %+v", r)
			case c.bug != "" && (r.Bug == nil || !strings.Contains(r.Bug.Msg, c.bug)):
				t.Fatalf("want a bug %q, got %+v", c.bug, r.Bug)
			}
			t.Logf("%d states, %d schedules", r.States, r.Schedules)
		})
	}
}

// quorums configures a protocol as P's Paxos tutorial does: some quorums of As, any two sharing one.
const quorums = `
pure acceptors(): set[machine];
pure isQuorum(s: set[machine]): bool;
init-condition forall (m: machine) :: m in acceptors() == m is A;
init-condition forall (q1: set[machine], q2: set[machine]) :: isQuorum(q1) && isQuorum(q2) ==> exists (a: machine) :: a in q1 && a in q2;
init-condition forall (q: set[machine]) :: isQuorum(q) ==> forall (a: machine) :: a in q ==> a in acceptors();
init-condition exists (q: set[machine]) :: isQuorum(q);
`

const majority = `
pure isQuorum(s: set[machine]): bool;
init-condition forall (q: set[machine]) :: isQuorum(q) == (!(null in q) && 2 * sizeof(q) > 3);
`

const given = "pure f(a: A): set[machine]; init-condition forall (a: A, m: machine) :: m in f(a) ==> m is B;"

const machinesAB = `
machine A { start state S { } }
machine B { start state S { } }
`

// TestEnumeratePuresSets: pure functions over sets of machines have a value at every subset. On 3 machines 40
// families of sets meet pairwise, the empty one included: 20 = 8 (any of the 3 pairs) + 3 * 4 (a singleton, and any of
// the 2 pairs holding it), each with the whole set or without it. Up to renaming, 4 + 3 each way: 14.
func TestEnumeratePuresSets(t *testing.T) {
	bin, _, err := smt.Find()
	if err != nil {
		t.Skip(err)
	}
	abc := [][]int{{0, 1, 2}}
	for _, c := range []struct {
		name, src, kinds string
		groups           [][]int
		want             int
		err              string
	}{
		{"quorums", quorums, "AAA", nil, 39, ""},
		{"quorums up to renaming", quorums, "AAA", abc, 13, ""},
		{"quorums beside another machine", quorums, "AAAB", abc, 13, ""},
		{"majorities", majority, "AAA", nil, 1, ""},
		{"sets of one kind", "pure f(s: set[B]): bool;", "ABB", nil, 1 << 4, ""},
		{"sets of one kind up to renaming", "pure f(s: set[B]): bool;", "ABB", [][]int{{1, 2}}, 12, ""},
		{"a set given", given, "ABB", nil, 4, ""},
		{"a set given, up to renaming", given, "ABB", [][]int{{1, 2}}, 3, ""},
		{"a set of ints, each subset of lo..hi", "pure f(): set[int];", "AA", nil, 4, ""},
		{"a set of ints pinned", "pure f(): set[int]; init-condition forall (i: int) :: i in f() == (i == 1);", "AA", nil, 1, ""},
		{"no machines", "pure f(): int; pure g(m: machine): bool; init-condition f() == 0;", "", nil, 1, ""},
		{"large, no sets taken", "pure f(): set[machine]; init-condition forall (m: machine) :: m in f() == m is A;", strings.Repeat("A", 30), nil, 1, ""},
		{"a set argument in too large a world", "pure f(s: set[machine]): bool;", strings.Repeat("A", 11), nil, 0, "11 machines have 2^11"},
		{"set quantifiers in too large a world", quorums, strings.Repeat("A", 10), nil, 0, "2 nested quantifiers over sets of machines take 2^22 values"},
	} {
		t.Run(c.name, func(t *testing.T) {
			prog, err := Parse(Source{Name: "sets.p", Text: c.src + machinesAB})
			if err != nil {
				t.Fatal(err)
			}
			var kinds []*MachineDecl
			for _, k := range c.kinds {
				kinds = append(kinds, prog.MachineByID[string(k)])
			}
			pw, err := prog.enumeratePures(t.Context(), bin, kinds, IntRange{}, c.groups, 1, 0)
			if c.err != "" {
				if err == nil || !strings.Contains(err.Error(), c.err) {
					t.Fatalf("error %v, want %q", err, c.err)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if len(pw.tables) != c.want {
				t.Errorf("%d tables, want %d", len(pw.tables), c.want)
			}
			if c.src != majority {
				return
			}
			for bits := range 8 {
				s := &SetV{}
				for j := 2; j >= 0; j-- { // not in the order pw.set adds them
					if bits>>j&1 != 0 {
						s.Add(pw.ref(j))
					}
				}
				if got, ok := pw.value(0, "isQuorum", []Value{s}); !ok || got != BoolV(s.Len() >= 2) {
					t.Errorf("isQuorum(%s) = %v, %v", s, got, ok)
				}
			}
		})
	}
}

// TestEnumeratePuresSetValued: a union of sets of machines by members (testdata/pogo/repros/check-pure-set-hang.p) is listed
// at once in a world of 3 and a machine of another kind; members alone leave null free in each set, and the listing
// names the init condition keeping it out.
func TestEnumeratePuresSetValued(t *testing.T) {
	bin, _, err := smt.Find()
	if err != nil {
		t.Skip(err)
	}
	const cup = `pure cup(a: set[A], b: set[A]): set[A];
init-condition forall (a: set[A], b: set[A], n: A) :: n in cup(a, b) == (n in a || n in b);
`
	const nullFree = "init-condition forall (a: set[A], b: set[A]) :: !(default(A) in cup(a, b))"
	for _, c := range []struct {
		name, src, kinds string
		want             int
		nulls            string
	}{
		{"null kept out", cup + nullFree + ";", "AAAB", 1, ""},
		{"null free", cup, "AB", 1 << 4, nullFree},
	} {
		t.Run(c.name, func(t *testing.T) {
			prog, err := Parse(Source{Name: "cup.p", Text: c.src + machinesAB})
			if err != nil {
				t.Fatal(err)
			}
			var kinds []*MachineDecl
			for _, k := range c.kinds {
				kinds = append(kinds, prog.MachineByID[string(k)])
			}
			ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
			defer cancel()
			pw, err := prog.enumeratePures(ctx, bin, kinds, IntRange{}, nil, 1, 0)
			if err != nil {
				t.Fatal(err)
			}
			if len(pw.tables) != c.want || pw.nulls != c.nulls {
				t.Errorf("%d tables, nulls %q; want %d, %q", len(pw.tables), pw.nulls, c.want, c.nulls)
			}
			if c.nulls != "" {
				return
			}
			a, b := &SetV{}, &SetV{}
			a.Add(pw.ref(0))
			b.Add(pw.ref(2))
			if got, ok := pw.value(0, "cup", []Value{a, b}); !ok || got.String() != "{A(1), A(3)}" {
				t.Errorf("cup(%s, %s) = %v, %v", a, b, got, ok)
			}
		})
	}
}

// TestEnumeratePuresAsInterpreted: the tables listed under a condition are those of all the possible ones where the
// interpreter finds it true. No f holds at a set with null, as the interpreter leaves those out.
func TestEnumeratePuresAsInterpreted(t *testing.T) {
	bin, _, err := smt.Find()
	if err != nil {
		t.Skip(err)
	}
	const f = "pure f(s: set[machine]): bool; init-condition forall (q: set[machine]) :: f(q) ==> !(null in q);"
	const g = "pure g(a: A): set[machine]; init-condition forall (a: A) :: !(null in g(a));"
	for _, c := range []struct {
		decl, cond string
		all        int // tables without cond
	}{
		{f, "forall (q: set[machine]) :: f(q) ==> sizeof(q) >= 2", 256},
		{f, "forall (p: set[machine], q: set[machine]) :: f(p) && f(q) ==> exists (m: machine) :: m in p && m in q", 256},
		{f, "forall (p: set[machine], q: set[machine]) :: p == q || !(f(p) && f(q))", 256},
		{f, "exists (q: set[machine]) :: f(q) && (sizeof(q) == 1 || sizeof(q) == 3)", 256},
		{f, "forall (q: set[machine], m: machine) :: f(q) && m in q ==> m is A", 256},
		{f, "exists (m: machine) :: m is B && forall (q: set[machine]) :: f(q) ==> m in q", 256},
		{f, "forall (a: A, b: B, q: set[machine]) :: (a in q && !(b in q) && !(null in q)) ==> f(q) != (sizeof(q) == 1)", 256},
		{f, "forall (a: A, b: A) :: a != b ==> exists (q: set[machine]) :: f(q) && a in q && !(b in q)", 256},
		{g, "forall (a: A) :: a in g(a) && sizeof(g(a)) != 2", 64},
		{g, "forall (a: A, b: A, m: machine) :: a != b && m in g(a) ==> !(m in g(b))", 64},
		{g, "exists (b: B) :: forall (a: A) :: b in g(a) == (a in g(a))", 64},
		{g, "forall (a: A, b: A) :: g(a) == g(b)", 64},
	} {
		t.Run(c.cond, func(t *testing.T) {
			list := func(conds string) (*Program, *pureWorlds) {
				prog, err := Parse(Source{Name: "t.p", Text: c.decl + conds + machinesAB})
				if err != nil {
					t.Fatal(err)
				}
				a, b := prog.MachineByID["A"], prog.MachineByID["B"]
				pw, err := prog.enumeratePures(t.Context(), bin, []*MachineDecl{a, a, b}, IntRange{}, nil, 2, 0)
				if err != nil {
					t.Fatal(err)
				}
				return prog, pw
			}
			_, all := list("")
			if len(all.tables) != c.all {
				t.Fatalf("%d tables in all, want %d", len(all.tables), c.all)
			}
			prog, got := list("init-condition " + c.cond + ";")
			at := 0
			rp := &replaying{ty: newSorts(prog).ty,
				lookup: func(name string, args []Value) (Value, bool) { return all.value(at, name, args) }}
			ev := rp.newRun(prog, nil)
			ev.base = 1
			for _, k := range []string{"A", "A", "A", "B"} { // the first is main's place
				ev.create(prog.MachineByID[k], Null)
			}
			listed := map[string]bool{}
			for i := range got.tables {
				listed[got.describe(i)] = true
			}
			want, inits := 0, prog.Proofs.Inits
			for at = range all.tables {
				holds, why := evalProof(ev.machines[0], inits[len(inits)-1])
				if why != "" {
					t.Fatal(why)
				}
				if holds {
					want++
				}
				if d := all.describe(at); holds != listed[d] {
					t.Errorf("interpreted %v, listed %v: %s", holds, listed[d], d)
				}
			}
			if len(got.tables) != want || want == 0 || want == len(all.tables) {
				t.Errorf("%d tables listed, %d of %d interpreted", len(got.tables), want, len(all.tables))
			}
		})
	}
}

// TestCheckWorldConditions: conditions on the world that read what the solver doesn't have, or are large.
func TestCheckWorldConditions(t *testing.T) {
	if _, _, err := smt.Find(); err != nil {
		t.Skip(err)
	}
	for _, c := range []struct{ name, src string }{
		{"an axiom over a param takes the test's", `param n: int;
pure f(m: machine): int;
axiom forall (m: machine) :: f(m) == n;
machine A { start state S { entry { assert f(this) == n; } } }
machine Main { start state Init { entry { new A(); new A(); } } }
test param (n in [0, 1]) t [main=Main]: { Main, A };`},
		{"a spec the test doesn't assert is as it starts", `event eGo;
pure c(): A;
init-condition c() is A;
init-condition Watch.n == 0;
machine A { start state S { on eGo do { } } }
machine B { start state S { entry { send c(), eGo; } } }
spec Watch observes eGo { var n: int; start state W { on eGo do { n = n + 1; } } }
machine Main { start state Init { entry { new A(); new B(); } } }
test absent [main=Main]: { Main, A, B };
test asserted [main=Main]: assert Watch in { Main, A, B };`},
		{"two sets of 7 machines", `pure isQuorum(s: set[machine]): bool;
init-condition forall (q: set[machine]) :: isQuorum(q) == (!(null in q) && 2 * sizeof(q) > 7);
init-condition forall (p: set[machine], q: set[machine]) :: isQuorum(p) && isQuorum(q) ==> exists (m: machine) :: m in p && m in q;
machine A { start state S { entry { assert !isQuorum(default(set[machine])); } } }
machine Main { start state Init { entry { var i: int; while (i < 7) { new A(); i = i + 1; } } } }
test t [main=Main]: { Main, A };`},
	} {
		t.Run(c.name, func(t *testing.T) {
			prog, err := Parse(Source{Name: "t.p", Text: c.src})
			if err != nil {
				t.Fatal(err)
			}
			for tc, err := range prog.Checks() {
				if err != nil {
					t.Fatal(err)
				}
				if r := prog.Check(t.Context(), tc, Options{Schedules: 20, Workers: 2}); r.Bug != nil || r.Pures.Tables != 1 {
					t.Errorf("%s: bug %+v, %+v; want none, one table", tc.Name, r.Bug, r.Pures)
				}
			}
		})
	}
}

// TestCheckIntConditions: a condition's quantifier over ints takes those of the world where it acts as a forall, which
// can only allow more tables; one that acts as an exists takes every int, as fewer could leave no table.
func TestCheckIntConditions(t *testing.T) {
	if _, _, err := smt.Find(); err != nil {
		t.Skip(err)
	}
	const color = "pure color(m: machine): int; "
	for _, c := range []struct {
		name, src, holds string
		tables           int // on two As up to renaming, with ints 0..1
	}{
		{"forall", color + "pure isColor(m: machine, x: int): bool; init-condition forall (x: int, m: machine) :: isColor(m, x) == (color(m) == x);", "isColor(this, color(this))", 3},
		{"forall, reading state", "pure isColor(m: machine, x: int): bool; init-condition forall (x: int, a: A) :: isColor(a, x) == (a.c == x);", "isColor(this, c)", 1},
		{"forall in a pure function", color + "pure small(a: A): bool = forall (x: int) :: x > 0 ==> color(a) < x; init-condition forall (a: A) :: small(a);", "color(this) < 2", 1},
		{"forall, false at an int outside", color + "init-condition forall (x: int, a: A) :: x != color(a) + 5;", "color(this) < 2", 3},
		{"exists, negated", color + "init-condition !(exists (x: int, a: A) :: x == color(a) + 5);", "color(this) < 2", 3},
		{"exists", color + "init-condition exists (x: int, a: A) :: x == color(a) + 5;", "color(this) < 2", 3},
		{"forall, negated", color + "init-condition !(forall (x: int, a: A) :: x != color(a) + 5);", "color(this) < 2", 3},
		{"forall, a premise", color + "init-condition (forall (x: int, a: A) :: x != color(a) + 5) ==> false;", "color(this) < 2", 3},
		{"forall, a side of ==", color + "init-condition (forall (x: int, a: A) :: x != color(a) + 5) == false;", "color(this) < 2", 3},
		{"a pure function read both ways", color + "pure none(a: A): bool = forall (x: int) :: x != color(a) + 5; init-condition forall (a: A) :: !none(a) && (none(a) || true);", "color(this) < 2", 3},
	} {
		t.Run(c.name, func(t *testing.T) {
			prog, err := Parse(Source{Name: "t.p", Text: c.src + `
machine A { var c: int; start state S { entry { assert ` + c.holds + `; } } }
machine Main { start state Init { entry { new A(); new A(); } } }
test t [main=Main]: { Main, A };`})
			if err != nil {
				t.Fatal(err)
			}
			ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
			defer cancel()
			r := prog.Check(ctx, prog.Tests[0], Options{Exhaustive: true, Workers: 2, PureInts: IntRange{0, 1}})
			if r.Bug != nil || !r.Complete || r.Pures.Tables != c.tables || r.Pures.Ints != "0..1" {
				t.Errorf("bug %+v, complete %v, %+v; want none, every schedule, %d tables on ints 0..1", r.Bug, r.Complete, r.Pures, c.tables)
			}
		})
	}
}

// TestCheckSets: handlers read and loop over the sets that pure functions give, and ask them about the sets they build.
func TestCheckSets(t *testing.T) {
	if _, _, err := smt.Find(); err != nil {
		t.Skip(err)
	}
	file := func(name string) string {
		src, err := os.ReadFile("../../testdata/" + name) //nolint:gosec // test data
		if err != nil {
			t.Fatal(err)
		}
		return string(src)
	}
	twoPhase := file("pogo/tla/TwoPhase.p")
	asks := func(body string) string {
		return quorums + "machine A { start state S { entry { var s: set[machine]; " + body + " } } }"
	}
	for _, c := range []struct {
		name, src, creates, machines string
		tables                       int
		bug                          string
	}{
		{"two-phase commit", twoPhase, "new TM(); new RM(); new RM();", "TM, RM", 1, ""},
		{"commits before all prepared", strings.Replace(twoPhase, "if (prepared == rms())", "if ($)", 1),
			"new TM(); new RM(); new RM();", "TM, RM", 1, "eCommit"},
		{"consensus", file("pogo/verify/5_Consensus/PSrc/System.p"), "new Node(); new Node();", "Node", 4, ""},
		{"changes its copy", asks("s = acceptors(); s -= (this); assert this in acceptors() && sizeof(s) == 1;"), "new A(); new A();", "A", 3, ""},
		{"a set holding null", asks("s += (default(machine)); assert !isQuorum(s);"), "new A(); new A();", "A", 3, "isQuorum gets [{null}]"},
		{"a set holding a later machine", asks("s += (new B()); assert !isQuorum(s);") + "machine B { start state S { } }",
			"new A();", "A, B", 1, "isQuorum gets [{B(3)}]"},
	} {
		t.Run(c.name, func(t *testing.T) {
			prog, err := Parse(Source{Name: "System.p", Text: c.src + "\nmachine Main { start state Init { entry { " + c.creates +
				" } } }\ntest sets [main=Main]: { Main, " + c.machines + " };\n"})
			if err != nil {
				t.Fatal(err)
			}
			r := prog.Check(t.Context(), prog.Tests[0], Options{Exhaustive: true, Workers: 2})
			if r.Pures.Tables != c.tables {
				t.Errorf("%+v, want %d tables", r.Pures, c.tables)
			}
			switch {
			case c.bug == "" && (r.Bug != nil || !r.Complete):
				t.Errorf("want every schedule and no bug: %+v", r)
			case c.bug != "" && (r.Bug == nil || !strings.Contains(r.Bug.Msg, c.bug)):
				t.Errorf("want a bug %q, got %+v", c.bug, r.Bug)
			}
			t.Logf("%d states, %d schedules", r.States, r.Schedules)
		})
	}
}

// TestCheckPuresTimeout: a check out of time while the solver lists tables (about 11,000 here) stopped early; it has no bug.
func TestCheckPuresTimeout(t *testing.T) {
	if _, _, err := smt.Find(); err != nil {
		t.Skip(err)
	}
	prog, err := Parse(Source{Name: "late.p", Text: quorums + `
machine A { start state S { entry { assert !isQuorum(default(set[machine])); } } }
machine Main { start state Init { entry { new A(); new A(); new A(); new A(); new A(); } } }
test late [main=Main]: { Main, A };
`})
	if err != nil {
		t.Fatal(err)
	}
	for _, exhaustive := range []bool{false, true} {
		ctx, cancel := context.WithTimeout(t.Context(), 300*time.Millisecond)
		r := prog.Check(ctx, prog.Tests[0], Options{Exhaustive: exhaustive, Schedules: 10, Workers: 2})
		cancel()
		if r.Bug != nil || r.Complete || !r.Unchecked() {
			t.Errorf("exhaustive %v: %+v, bug %v; want no bug, and nothing checked", exhaustive, r, r.Bug)
		}
	}
}

// TestPureWorldsString: the coverage line says every table the init conditions allow ran, or that check.worlds capped them.
func TestPureWorldsString(t *testing.T) {
	for _, c := range []struct {
		pw   PureWorlds
		want string
	}{
		{PureWorlds{Worlds: 1, Tables: 2, Ints: "0..3"},
			"pure functions without a body: all 2 tables of their values the init conditions allow, over 1 set of machines main created, ints 0..3"},
		{PureWorlds{Worlds: 2, Tables: 1, Dropped: 3},
			"pure functions without a body: all 1 table of their values the init conditions allow (3 more fail the init conditions), over 2 sets of machines main created"},
		{PureWorlds{Worlds: 1, Tables: 1, Capped: true},
			"pure functions without a body: 1 table of their values (check.worlds cut some sets' listing short, 0 lists all), over 1 set of machines main created"},
		{PureWorlds{Worlds: 1, Tables: 100, Capped: true, Nulls: "init-condition !(default(N) in f())"},
			"pure functions without a body: 100 tables of their values (check.worlds cut some sets' listing short, 0 lists all; tables differ in null: if a set never holds it, add init-condition !(default(N) in f())), over 1 set of machines main created"},
	} {
		if got := c.pw.String(); got != c.want {
			t.Errorf("%+v:\n got %s\nwant %s", c.pw, got, c.want)
		}
	}
}

// TestExhaustivePureTablesLeftOut: a search is a proof only if it took every table of the pure functions' values.
func TestExhaustivePureTablesLeftOut(t *testing.T) {
	prog, err := Parse(Source{Name: "tables.p", Text: `event go; pure a(): int;
machine Main { start state S { entry { send this, go; } on go do { assert a() != 5; } } }
machine Fine { start state S { entry { send this, go; } on go do { assert a() != 10; } } }
test T [main = Main]: { Main };
test F [main = Fine]: { Fine };`})
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct {
		test        string
		worlds      int
		bug, proven bool
	}{
		{"T", 1, false, false},
		{"T", 0, true, false},
		{"F", 9, false, false},
		{"F", 10, false, true}, // as many as there are: none left out
		{"F", 0, false, true},
	} {
		r := prog.Check(t.Context(), prog.Test(c.test), Options{Exhaustive: true, Workers: 1, PureInts: IntRange{0, 9}, Worlds: c.worlds})
		if (r.Bug != nil) != c.bug || r.Proven() != c.proven {
			t.Errorf("%s, %d worlds: bug %v, proven %v, %s", c.test, c.worlds, r.Bug, r.Proven(), r.Pures)
		}
	}
}

// TestExhaustivePureTablesToldApart: where main holds a machine, in a variable in some schedules only or in its queue, a
// function giving another is another world.
func TestExhaustivePureTablesToldApart(t *testing.T) {
	for name, main := range map[string]string{
		"a variable": `machine Main { var last: machine;
  start state S { entry { var a: W; a = new W(); new W(); if ($) { last = a; } send this, eGo, null; }
    on eGo do (m: machine) { assert last == null || one() == last; } } }`,
		"its queue": `machine Main { start state S { entry { var a: W; a = new W(); new W(); send this, eGo, a; }
    on eGo do (m: machine) { assert one() == m; } } }`,
	} {
		prog, err := Parse(Source{Name: "apart.p", Text: `event eGo: machine; pure one(): W; init-condition one() is W;
machine W { start state S { } }
` + main})
		if err != nil {
			t.Fatal(err)
		}
		if r := prog.Check(t.Context(), prog.DefaultTest(), Options{Exhaustive: true, Workers: 1}); r.Bug == nil {
			t.Errorf("%s: no bug, proven %v, %s", name, r.Proven(), r.Pures)
		}
	}
}

// TestCheckWideInts: any range of ints will do for a pure function that gives one; where the ints are listed, at most
// maxListedInts.
func TestCheckWideInts(t *testing.T) {
	const machine = "event go; machine Main { start state S { entry { send this, go; } on go do { assert a() == 8000; } } } pure a(): int; init-condition a() == 8000; test T [main = Main]: { Main };\n"
	for _, c := range []struct{ name, decls, want string }{
		{"constants", "pure b(): int; init-condition b() < a();", ""},
		{"negated forall", "init-condition !(forall (n: int) :: n > a());", ""},
		{"machines", "init-condition forall (m: Main) :: a() > 0;", ""},
		{"int parameter", "pure f(n: int): bool;", "wide.p:2:6: pure f takes an int"},
		{"set of ints", "pure s(): set[int];", "wide.p:2:6: pure s gives a set[int]"},
		{"forall", "init-condition a() > 0; init-condition forall (m: Main, n: int) :: n > 8000 ==> n > a();", "wide.p:2:40: a quantifier over int"},
	} {
		t.Run(c.name, func(t *testing.T) {
			prog, err := Parse(Source{Name: "wide.p", Text: machine + c.decls})
			if err != nil {
				t.Fatal(err)
			}
			o := Options{Exhaustive: true, Workers: 1, Worlds: 3, PureInts: IntRange{-1 << 62, 1 << 62}}
			r := prog.Check(t.Context(), prog.Tests[0], o)
			if c.want == "" && r.Bug != nil || c.want != "" && (r.Bug == nil || !strings.Contains(r.Bug.Msg, c.want) || !strings.Contains(r.Bug.Msg, "at most 64 ints")) {
				t.Errorf("bug %v, want %q", r.Bug, c.want)
			}
			o.PureInts = IntRange{7990, 7990 + maxListedInts - 1}
			if r := prog.Check(t.Context(), prog.Tests[0], o); r.Bug != nil {
				t.Errorf("%s: %s", o.PureInts, r.Bug.Msg)
			}
		})
	}
}
