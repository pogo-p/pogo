package p_test

import (
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
)

// TestHandlerLeaves: a goto or raise ends its handler at once, wherever it stands, and the next handler runs its loops
// and calls to the end.
func TestHandlerLeaves(t *testing.T) {
	const loops = "foreach (x in xs) { while (true) { if (x == 2) { LEAVE } break; } }"
	for name, body := range map[string]string{
		"at the top":           "LEAVE",
		"in loops":             loops,
		"in a function":        "Leave(1);",
		"in a receive":         "send this, eIn; receive { case eIn: { " + loops + " } }",
		"in a function's wait": "send this, eIn; Wait();",
		"after a function":     "n = Two(); LEAVE",
		"in a loop's function": "foreach (x in xs) { n = Two(); if (x == 3) { Leave(n); } }",
	} {
		for what, leave := range map[string]string{"goto": "goto Next, 7;", "raise": "raise eOn, 7;"} {
			t.Run(name+", "+what, func(t *testing.T) {
				src := `event eIn; event eOn: int;
spec Ends observes eOn { start hot state Waiting { on eOn goto Done; } cold state Done { ignore eOn; } }
machine Main {
  var xs: seq[int]; var n: int;
  start state S {
    entry { var x: int; xs += (0, 1); xs += (1, 2); xs += (2, 3); ` + body + ` assert false, "went on"; }
    on eOn goto Next;
    exit { n = Two(); }
  }
  state Next {
    entry (v: int) {
      var sum: int; var x: int;
      foreach (x in xs) { if (x == 2) { continue; } sum = sum + x; }
      assert v == 7 && sum == 4 && Two() == 2;
      announce eOn, v;
    }
    ignore eIn;
  }
  fun Two(): int { var i: int; while (true) { i = i + 1; if (i == 2) { return i; } } return 0; }
  fun Leave(by: int) { if (by > 0) { LEAVE } assert false, "went on in Leave"; }
  fun Wait() { receive { case eIn: { Leave(1); } } assert false, "went on in Wait"; }
}
test Leaves [main=Main]: assert Ends in { Main };`
				prog, err := parse(t, strings.ReplaceAll(src, "LEAVE", leave))
				if err != nil {
					t.Fatal(err)
				}
				for tc, err := range prog.Checks() {
					if err != nil {
						t.Fatal(err)
					}
					for _, o := range []p.Options{{Schedules: 5, Workers: 1}, {Exhaustive: true, Workers: 1}, {Exhaustive: true, Workers: 1, NoReduce: true}} {
						if r := prog.Check(t.Context(), tc, o); r.Bug != nil {
							t.Errorf("%+v: %+v", o, r.Bug)
						}
					}
				}
			})
		}
	}
}

// TestHaltTakenInReceive: halt ends a machine that waits in a receive, wherever that is.
func TestHaltTakenInReceive(t *testing.T) {
	const receive = "receive { case eIn: { } }"
	for name, state := range map[string]string{
		"entry":    "entry { " + receive + " }",
		"handler":  "on eGo do { " + receive + " }",
		"function": "on eGo do { Wait(); }",
		"exit":     "on eGo goto T; exit { " + receive + " }",
		"with":     "on eGo goto T with { " + receive + " }",
	} {
		t.Run(name, func(t *testing.T) {
			prog, err := parse(t, `event eIn; event eGo;
machine Main { start state S { entry { var k: machine; k = new Kid(); send k, eGo; send k, halt; } } }
machine Kid { start state S { `+state+` } state T { entry { assert false, "went on"; } }
  fun Wait() { `+receive+` assert false, "went on in Wait"; } }`)
			if err != nil {
				t.Fatal(err)
			}
			for _, o := range []p.Options{{Schedules: 50, Workers: 1}, {Exhaustive: true, Workers: 1}, {Exhaustive: true, Workers: 1, NoReduce: true}} {
				if r := prog.Check(t.Context(), prog.DefaultTest(), o); r.Bug != nil {
					t.Errorf("%+v: %+v", o, r.Bug)
				}
			}
		})
	}
}

// TestLongInbox: events are taken in the order sent, past a deferred one, however many wait.
func TestLongInbox(t *testing.T) {
	prog, err := parse(t, `event eLate; event eN: int; event eEnd;
machine Main {
  start state S { entry { var b: machine; var i: int;
    b = new B(); send b, eLate;
    while (i < 100) { send b, eN, i; i = i + 1; }
    send b, eEnd; } }
}
machine B {
  var next: int;
  start state Early {
    defer eLate;
    on eN do (i: int) { assert i == next; next = next + 1; if (next == 20) { goto Late; } }
  }
  state Late {
    on eLate do { assert next == 20; }
    on eN do (i: int) { assert i == next; next = next + 1; }
    on eEnd do { assert next == 100; }
  }
}`)
	if err != nil {
		t.Fatal(err)
	}
	if r := prog.Check(t.Context(), prog.DefaultTest(), p.Options{Schedules: 500, Workers: 1}); r.Bug != nil {
		t.Errorf("%+v", r.Bug)
	}
}

// TestPassedOver: an event a machine leaves in its queue is taken once it waits where it takes it.
func TestPassedOver(t *testing.T) {
	const kept = " on eIn do { assert false, \"taken\"; } }"
	for name, states := range map[string]string{
		"after a receive":     "start state S { entry { send this, eIn; send this, eUp; receive { case eUp: { } } }" + kept,
		"after a null event":  "start state S { entry { send this, eIn; } defer eIn; on null goto T; } state T {" + kept,
		"after another event": "start state S { entry { send this, eIn; send this, eUp; } defer eIn; on eUp goto T; } state T {" + kept,
		"by a receive":        "start state S { entry { send this, eIn; send this, eUp; } defer eIn; on eUp do { receive { case eIn: { assert false, \"taken\"; } } } }",
		"through two states":  "var n: int; start state S { entry { if (n == 0) { send this, eIn; send this, eUp; } } defer eIn; on eUp do { n = 1; goto T; } } state T { defer eIn; entry { send this, eUp; } on eUp goto U; } state U {" + kept,
	} {
		t.Run(name, func(t *testing.T) {
			prog, err := parse(t, "event eIn; event eUp; machine Main { "+states+" }\ntest tc [main=Main]: { Main };")
			if err != nil {
				t.Fatal(err)
			}
			for _, o := range []p.Options{{Schedules: 5, Workers: 1}, {Exhaustive: true, Workers: 1}, {Exhaustive: true, Workers: 1, NoReduce: true}} {
				if r := prog.Check(t.Context(), prog.Tests[0], o); r.Bug == nil || !strings.Contains(r.Bug.Msg, "taken") {
					t.Errorf("%+v: %+v", o, r.Bug)
				}
			}
		})
	}
}
