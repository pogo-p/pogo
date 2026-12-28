package p_test

import (
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
	"github.com/pogo-p/pogo/internal/pload"
)

// pausing has steps that choose, create, send, announce, receive, raise and go to another state between pauses, and
// change in place what they were given: a payload, a received one and the start's.
const pausing = `
type tMsg = (from: machine, xs: seq[int]);
event eAsk: tMsg; event eReply: tMsg; event eDone: seq[int]; event eNext: int;
spec Sums observes eDone {
  var seen: seq[int];
  start hot state Waiting { on eDone do (xs: seq[int]) { xs += (0, 9); seen += (sizeof(seen), sizeof(xs)); if (sizeof(seen) == 2) { goto Over; } } }
  state Over { ignore eDone; }
}
fun one(): seq[int] { var xs: seq[int]; xs += (0, 5); return xs; }
fun copy(xs: seq[int]): seq[int] { xs += (0, 0); xs -= (0); return xs; }
fun ask(dst: machine, me: machine, xs: seq[int]): seq[int] {
  var got: seq[int];
  send dst, eAsk, (from = me, xs = copy(xs));
  receive { case eReply: (m: tMsg) { m.xs += (0, choose(2)); got = m.xs; } }
  return got;
}
machine Echo {
  var count: int;
  start state S {
    entry (xs: seq[int]) { xs += (0, 1); count = sizeof(xs); send this, eDone, xs; assert sizeof(xs) == count; }
    ignore eDone;
    on eAsk do (m: tMsg) {
      var me: machine;
      me = this;
      if ($) { m.xs += (0, count); }
      count = count + 1;
      send m.from, eReply, (from = me, xs = m.xs);
      m.xs += (0, 7);
      announce eDone, m.xs;
    }
  }
}
machine Main {
  var log: map[int, seq[int]];
  start state S {
    entry {
      var e: machine; var f: machine; var xs: seq[int];
      xs = one();
      e = new Echo(one());
      xs = ask(e, this, xs);
      f = new Echo(xs);
      log[0] = xs;
      log[0] += (0, 3);
      if (choose(3) == 2) { xs = ask(f, this, log[0]); }
      log[1] = xs;
      raise eNext, sizeof(log[1]);
    }
    on eNext do (n: int) { log[1] += (0, n); send this, eDone, log[1]; goto End, copy(log[0]); }
    exit { send this, eDone, one(); announce eDone, one(); }
  }
  state End {
    entry (xs: seq[int]) { xs += (0, 4); assert sizeof(xs) == sizeof(log[0]) + 1; LAST }
    ignore eDone;
  }
}
test tc [main=Main]: assert Sums in { Main, Echo };
`

// TestSeenSet: a state is skipped once explored with as many steps left, and, where cycles matter, only once every
// schedule out of it has been.
func TestSeenSet(t *testing.T) {
	const states = 10000 // enough for every shard's table to grow
	for _, live := range []bool{false, true} {
		s := p.NewSeenSet(live)
		for i := range uint64(states) {
			fp := i * 0x9e3779b97f4a7c15 // 0 included
			if s.Visit(fp, 5) {
				t.Fatalf("live %t: new state %d was skipped", live, i)
			}
			if again := s.Visit(fp, 5); again == live {
				t.Fatalf("live %t: state %d, being explored, skipped: %t", live, i, again)
			}
			if s.Visit(fp, 7) == live || s.Visit(fp, 4) {
				t.Fatalf("live %t: state %d with more or fewer steps left", live, i)
			}
			s.Finish(fp, 4)
		}
		for i := range uint64(states) {
			if fp := i * 0x9e3779b97f4a7c15; !s.Visit(fp, 4) || s.Visit(fp, 3) {
				t.Fatalf("live %t: state %d, explored after 4 steps, wasn't kept so", live, i)
			}
		}
		if s.Len() != states {
			t.Errorf("live %t: %d states, want %d", live, s.Len(), states)
		}
	}
}

// TestExhaustiveGoesBack: going back to saved states explores what running every schedule from the start does, with the
// same counts, bugs and traces, whether a state is saved itself or replayed to from one before it.
func TestExhaustiveGoesBack(t *testing.T) {
	same := func(t *testing.T, prog *p.Program, o p.Options) (want p.Result) {
		t.Helper()
		o.Exhaustive, o.Workers, o.Activity = true, 1, true
		for tc, err := range prog.Checks() {
			if err != nil {
				return want // for another test to judge
			}
			want = prog.Check(t.Context(), tc, p.WithSaves(o, -1))
			for _, n := range []int{0, 1, 3} {
				if got := prog.Check(t.Context(), tc, p.WithSaves(o, n)); !reflect.DeepEqual(got, want) {
					t.Errorf("%s, %d states saved:\n%+v, bug %+v\nwant\n%+v, bug %+v", tc.Name, n, got, got.Bug, want, want.Bug)
				}
			}
		}
		return want
	}
	for name, last := range map[string]string{"pausing": "", "pausing, with a bug": "assert sizeof(xs) < 5;"} {
		t.Run(name, func(t *testing.T) {
			prog, err := parse(t, strings.Replace(pausing, "LAST", last, 1))
			if err != nil {
				t.Fatal(err)
			}
			same(t, prog, p.Options{})
			if r := same(t, prog, p.Options{NoReduce: true}); (r.Bug != nil) != (last != "") || r.Schedules < 1000 {
				t.Errorf("%d schedules, bug %+v: going back isn't put to the test", r.Schedules, r.Bug)
			}
			same(t, prog, p.Options{MaxSteps: 9})
		})
	}
	o := p.Options{Schedules: 200, MaxSteps: 300}
	for _, tut := range tutorials {
		t.Run(tut.dir, func(t *testing.T) {
			t.Parallel()
			same(t, loadTutorial(t, tut.dir, tut.include), o)
		})
	}
	for dir := range regressionDirs(t) {
		t.Run(filepath.Base(dir), func(t *testing.T) {
			t.Parallel()
			if prog, err := pload.Load([]string{dir}, nil); err == nil {
				same(t, prog, o)
			}
		})
	}
}
