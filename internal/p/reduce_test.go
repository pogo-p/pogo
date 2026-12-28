package p_test

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
	"github.com/pogo-p/pogo/internal/pload"
)

// searchMemory keeps a search that grows without end from taking the machine down.
const searchMemory = 1 << 30

// bothWays explores tc with the reduction, by workers that share when they must and at every chance, and without it, and
// fails the test unless the verdicts match.
func bothWays(t *testing.T, prog *p.Program, tc *p.TestDecl, o p.Options) p.Result {
	t.Helper()
	o.Exhaustive, o.SearchMemory = true, searchMemory
	with, sharing := prog.Check(t.Context(), tc, o), prog.Check(t.Context(), tc, p.Sharing(o))
	o.NoReduce = true
	without := prog.Check(t.Context(), tc, o)
	for _, got := range []p.Result{with, sharing} {
		if got.Bug == nil && !got.Complete || without.Bug == nil && !without.Complete {
			continue // one of them says nothing
		}
		if (got.Bug == nil) != (without.Bug == nil) || got.Bug != nil && strings.HasPrefix(got.Bug.Msg, "internal error") {
			t.Errorf("%s: with the reduction %+v, without %+v", tc.Name, got.Bug, without.Bug)
		}
	}
	return with
}

// TestReduceVerdicts: what the exhaustive search leaves out hides no bug and makes none.
func TestReduceVerdicts(t *testing.T) {
	const never = `event eStart; event eTick; event eTock;
spec Never observes eStart { start state S { on eStart goto H; } hot state H { ignore eStart; } }
`
	const both = `
fun both(): seq[bool] { var s: seq[bool]; s += (0, true); s += (1, false); return s; }
`
	const pickEnds = `event eStart; event eEnd; event eTick;` + both + `fun only(b: bool): seq[bool] { var s: seq[bool]; s += (0, b); return s; }
spec Ends observes eStart, eEnd { start state S { on eStart goto H; } hot state H { on eEnd goto Over; } state Over { ignore eStart, eEnd; } }`
	const copies = `event eStart; event eEnd; event eTick; event eNext;
spec Ends observes eStart, eEnd { start state S { on eStart goto H; } hot state H { on eEnd goto Over; } state Over { ignore eStart, eEnd; } }
machine W { start state S { ignore eTick; } }
machine Main { var ws: set[machine]; var last: machine;
  start state S { entry { var a: W; var b: W; a = new W(); b = new W(); last = a;
    if ($) { ws += (a); ws += (b); } else { ws += (b); ws += (a); } announce eStart; send this, eTick; }`
	const knowsSelf = `event eGo; event eTick; fun Id(): int;
machine W { var n: int; start state S { on eGo do { n = 1; send this, eTick; } on eTick do { assert Id() `
	const inTurn = `; } } }
machine Main { start state S { entry { var a: W; var b: W; a = new W(); b = new W(); if ($) { send a, eGo; } else { send b, eGo; } } } }`
	const picksCopy = `event ePick: set[machine]; event eGo;
pure one(): W;
init-condition one() is W;
machine W { start state S { on eGo do { assert this `
	const inWorld = ` one(); } } }
machine Main { start state S { entry { var s: set[machine]; s += (new W()); s += (new W()); send this, ePick, s; }
  on ePick do (s: set[machine]) { send choose(s), eGo; } } }
test tc [main=Main]: { Main, W };`
	const coins = `event eTick; event eStart; event eDone: bool;
spec Ends observes eStart, eDone { start state S { on eStart goto H; ignore eDone; } hot state H { on eDone do (real: bool) { if (real) { goto Over; } } }
  cold state Over { ignore eStart, eDone; } }
machine L { var real: bool; start state S { entry (r: bool) { real = r; send this, eTick; }
  on eTick do { if (`
	const flipped = `) { announce eDone, real; } send this, eTick; } } }
machine Main { start state S { entry { announce eStart; new L(true); new L(false); } } }
test tc [main=Main]: assert Ends in { Main, L };`
	const heats = `event eHeat; event eWarm; event eCool; event eTick;
spec Live observes eHeat, eWarm, eCool { start cold state C { on eHeat goto H; ignore eWarm, eCool; }
  hot state H { on eCool goto C; on eWarm goto W; ignore eHeat; } state W { on eHeat goto H; on eCool goto C; ignore eWarm; } }`
	const splits = `event eOne; event eTwo; event eOther;
spec Pair observes eOne, eTwo, eOther { start state S { on eOne goto Mid; ignore eOther; }
  state Mid { on eTwo goto S; on eOther do { assert false, "between"; } } }
machine B { start state S { entry { announce eOther; } } }
machine Main { start state S { entry { new B(); announce eOne; if ($) { } goto X; } }`
	for _, c := range []struct{ name, src, bug string }{
		{"which machine a set gives", `event eP; event eGo; event eEnd; event eUp; event eLast; event eB: machine;
machine W { start state S { entry (m: machine) { send m, eUp; } } }
machine T { start state S { on eB do (m: machine) { send m, eGo; send m, eEnd; } } }
machine Main { var mine: machine; var ws: set[machine]; var same: bool; var n: int;
  start state S { entry { var a: machine; var b: machine; var t: machine; a = new W(this); b = new W(this); t = new T();
    receive { case eUp: { } } receive { case eUp: { } } ws += (a); ws += (b); send t, eB, this;
    if ($) { mine = a; } else { mine = b; send this, eP; } goto Pick; } }
  state Pick { defer eP, eEnd, eGo; entry { var c: machine; c = choose(ws); if (c == mine) { send this, eP; }
    receive { case eGo: { same = c == mine; } } goto Count; } }
  state Count { on eP do { n = n + 1; } on eEnd do { send this, eLast; } on eLast do { assert !(n == 1 && same), "found"; } } }
test tc [main=Main]: { Main, W, T };`, "found"},
		{"which machine a map gives", `event eP; event eGo; event eEnd; event eUp; event eLast; event eB: machine;
machine W { start state S { entry (m: machine) { send m, eUp; } } }
machine T { start state S { on eB do (m: machine) { send m, eGo; send m, eEnd; } } }
machine Main { var mine: machine; var ws: map[machine, int]; var same: bool; var n: int;
  start state S { entry { var a: machine; var b: machine; var t: machine; a = new W(this); b = new W(this); t = new T();
    receive { case eUp: { } } receive { case eUp: { } } ws[a] = 0; ws[b] = 0; send t, eB, this;
    if ($) { mine = a; } else { mine = b; send this, eP; } goto Pick; } }
  state Pick { defer eP, eEnd, eGo; entry { var c: machine; c = choose(ws); if (c == mine) { send this, eP; }
    receive { case eGo: { same = c == mine; } } goto Count; } }
  state Count { on eP do { n = n + 1; } on eEnd do { send this, eLast; } on eLast do { assert !(n == 1 && same), "found"; } } }
test tc [main=Main]: { Main, W, T };`, "found"},
		{"a loop of gotos no choice leaves", `machine Main { start state S { entry { goto A; } }
  state A { entry { if ($) { goto B; } goto A; } } state B { entry { if ($) { goto A; } goto B; } } }
test tc [main=Main]: { Main };`, "infinite loop"},
		{"a loop of gotos one of two choices leaves for another", `event eGo; machine W { start state S { ignore eGo; } }
machine Main { var w: W; var n: int; start state S { entry { w = new W(); goto A; } }
  state A { entry { if ($) { send w, eGo; goto B; } if ($) { return; } goto A; } } state B { entry { n = choose(3); if (n == 3) { goto S; } goto B; } } }
test tc [main=Main]: { Main, W };`, "infinite loop"},
		{"a loop of gotos a variable keeps it in", `machine Main { var stay: bool; start state S { entry { stay = $; goto A; } }
  state A { entry { if ($ && !stay) { return; } goto A; } } }
test tc [main=Main]: { Main };`, "infinite loop"},
		{"a loop of gotos no choice leaves, entered after a send", `event eGo; machine W { start state S { ignore eGo; } }
machine Main { start state S { entry { var w: W; w = new W(); if ($) { send w, eGo; } goto A; } }
  state A { entry { goto B; } } state B { entry { if ($) { goto A; } goto A; } } }
test tc [main=Main]: { Main, W };`, "infinite loop"},
		{"a loop of gotos only one of two alike machines can leave", `event eGo: machine;
machine W { var peer: machine; start state S { on eGo do (m: machine) { peer = m; if ($) { goto A; } } }
  state A { entry { if (peer == this) { goto B; } } } state B { entry { if ($) { goto A; } goto A; } } }
machine Main { start state S { entry { var a: W; var b: W; a = new W(); b = new W(); send a, eGo, a; send b, eGo, a; } } }
test tc [main=Main]: { Main, W };`, "infinite loop"},
		{"a loop of gotos only one of two machines told apart can leave", `event eGo: machine;
machine W { var peer: machine; start state S { on eGo do (m: machine) { peer = m; if ($) { goto A; } } }
  state A { entry { if (peer == this) { goto B; } } } state B { entry { if ($) { goto A; } goto A; } } }
machine Main { start state S { entry { var ws: set[machine]; var w: machine; ws += (new W()); ws += (new W()); foreach (w in ws) { send w, eGo, ws[0]; } } } }
test tc [main=Main]: { Main, W };`, "infinite loop"},
		{"a loop of gotos one of two alike machines leaves for its peer's kind", `event eGo: machine; machine U { start state S { } } machine V { start state S { } }
machine W { var peer: machine; start state S { on eGo do (m: machine) { peer = m; if ($) { goto A; } } }
  state A { entry { if (peer is U) { goto B; } } } state B { entry { if ($) { goto A; } goto A; } } }
machine Main { start state S { entry { var w: machine; w = new W(); send w, eGo, new V(); w = new W(); send w, eGo, new U(); } } }
test tc [main=Main]: { Main, U, V, W };`, "infinite loop"},
		{"a loop of gotos only the machine a pure function names can leave", `pure one(): W; init-condition one() is W;
machine W { start state S { entry { if ($) { goto A; } } } state A { entry { if (one() != this) { goto B; } } } state B { entry { if ($) { goto A; } goto A; } } }
machine Main { start state S { entry { new W(); new W(); } } }
test tc [main=Main]: { Main, W };`, "infinite loop"},
		{"a loop of gotos only the machines a pure function links to another can leave", `pure linked(a: W, b: W): bool; init-condition exists (a: W, b: W) :: a != b && linked(a, b);
event eGo: W;
machine W { var w: W; start state S { on eGo do (x: W) { w = x; if ($) { goto A; } } } state A { entry { if (!linked(this, w)) { goto B; } } } state B { entry { if ($) { goto A; } goto A; } } }
machine Main { start state S { entry { var a: W; var b: W; a = new W(); b = new W(); send a, eGo, b; send b, eGo, a; } } }
test tc [main=Main]: { Main, W };`, "infinite loop"},
		{"a loop of gotos left in one table of two", `event eGo; pure stay(): bool;
machine Main { start state S { entry { send this, eGo; } on eGo do { if ($) { goto A; } goto A; } }
  state A { entry { if (stay()) { goto B; } } } state B { entry { if ($) { goto A; } goto A; } } }
test tc [main=Main]: { Main };`, "infinite loop"},
		{"a loop of gotos left in each of two worlds with one table", `pure stay(): bool;
machine W { var n: int; start state S { entry (i: int) { n = i; if ($) { goto A; } } }
  state A { entry { var k: int; k = n; n = 0; assert k < 5 || stay(); if ($) { goto B; } goto B; } } state B { entry { if ($) { goto A; } } } }
machine Main { start state S { entry { new W(choose(2)); new W(0); } } }
test tc [main=Main]: { Main, W };`, ""},
		{"a loop of gotos entered after a send that a choice leaves", `event eGo; machine W { start state S { ignore eGo; } } machine Main { start state S { entry { var w: machine; w = new W(); send w, eGo; goto A; } } state A { entry { if ($) { goto A; } goto B; } } state B { entry { if ($) { goto A; } } } } test tc [main=Main]: { Main, W };`, ""},
		{"a loop of gotos only one of two kinds can leave", `event eGo; machine V { start state S { on eGo goto A; } state A { entry { if ($) { goto B; } goto A; } } state B { entry { if ($) { goto A; } } } } machine W { start state S { on eGo goto A; } state A { entry { if ($) { goto B; } goto A; } } state B { entry { if ($) { goto A; } goto B; } } } machine Main { start state S { entry { var a: machine; var b: machine; a = new V(); b = new W(); send a, eGo; send b, eGo; } } } test tc [main=Main]: { Main, V, W };`, "infinite loop"},
		{"a loop of gotos one choice leaves", `machine Main { start state S { entry { goto A; } }
  state A { entry { if ($) { goto B; } goto A; } } state B { entry { if ($) { goto A; } if ($) { return; } goto B; } } }
test tc [main=Main]: { Main };`, ""},
		{"a loop of gotos that receives what it sends", `event eGo;
machine Main { start state S { entry { if ($) { send this, eGo; receive { case eGo: { } } } goto S; } } }
test tc [main=Main]: { Main };`, ""},
		{"each machine's coin is fair", coins + `$$` + flipped, ""},
		{"each machine's choice is fair", coins + `choose(both(), both())` + flipped + both, ""},
		{"coins that needn't be fair", coins + `$` + flipped, "loop forever"},
		{"two loops fair only together", never + `
machine Loop { start state S { entry { send this, eTick; } on eTick do { send this, eTick; } } }
machine Main { start state S { entry { new Loop(); new Loop(); announce eStart; } } }
test tc [main=Main]: assert Never in { Main, Loop };`, "loop forever"},
		{"a loop that starves the machine that ends it", never + `event eEnd;
spec Ends observes eStart, eEnd { start state S { on eStart goto H; ignore eEnd; } hot state H { on eEnd goto Over; } state Over { ignore eStart, eEnd; } }
machine Loop { start state S { entry { send this, eTick; } on eTick do { send this, eTick; } } }
machine Last { start state S { entry { announce eEnd; } } }
machine Main { start state S { entry { announce eStart; new Loop(); new Last(); } } }
test tc [main=Main]: assert Ends in { Main, Loop, Last };`, ""},
		{"a function without a body that picks the first copy", picksCopy + `!=` + inWorld, "assertion failed"},
		{"a function without a body that picks the other copy", picksCopy + `==` + inWorld, "assertion failed"},
		{"two loops that starve the machine that ends them", `event eStart; event eEnd; event eTick;
spec Ends observes eStart, eEnd { start state S { on eStart goto H; ignore eEnd; } hot state H { on eEnd goto Over; } state Over { ignore eStart, eEnd; } }
machine Loop { start state S { entry { send this, eTick; } on eTick do { send this, eTick; } } }
machine Last { start state S { entry { send this, eEnd; } on eEnd do { announce eEnd; } } }
machine Main { start state S { entry { announce eStart; new Loop(); new Last(); send this, eTick; } on eTick do { send this, eTick; } } }
test tc [main=Main]: assert Ends in { Main, Loop, Last };`, ""},
		{"a $$ that must go both ways", `event eStart; event eEnd; event eTick;
spec Ends observes eStart, eEnd { start state S { on eStart goto H; } hot state H { on eEnd goto Over; } state Over { ignore eStart, eEnd; } }
machine Main { start state S { entry { announce eStart; send this, eTick; } on eTick do { if ($$ && $$) { announce eEnd; } else { send this, eTick; } } } }
test tc [main=Main]: assert Ends in { Main };`, ""},
		{"a $ that need not", `event eStart; event eEnd; event eTick;
spec Ends observes eStart, eEnd { start state S { on eStart goto H; } hot state H { on eEnd goto Over; } state Over { ignore eStart, eEnd; } }
machine Main { start state S { entry { announce eStart; send this, eTick; } on eTick do { if ($ && $) { announce eEnd; } else { send this, eTick; } } } }
test tc [main=Main]: assert Ends in { Main };`, "loop forever"},
		{"a choice whose way out a fair run takes", pickEnds + `
machine Main { start state S { entry { announce eStart; send this, eTick; } on eTick do { if (choose(both(), only(true))) { announce eEnd; } else { send this, eTick; } } } }
test tc [main=Main]: assert Ends in { Main };`, ""},
		{"a choice whose way out it need not take", pickEnds + `
machine Main { start state S { entry { announce eStart; send this, eTick; } on eTick do { if (choose(both(), only(false))) { announce eEnd; } else { send this, eTick; } } } }
test tc [main=Main]: assert Ends in { Main };`, "loop forever"},
		{"two copies that take turns for ever", copies + `
on eTick do { var x: machine; var fair: set[machine]; fair += (last); x = choose(ws, fair);
  if (x == last) { announce eEnd; } else { last = x; send this, eTick; } } } }
test tc [main=Main]: assert Ends in { Main, W };`, "loop forever"},
		{"two copies of which a fair run takes both", copies + `
on eTick do { var x: machine; x = choose(ws, ws); if (x != last) { announce eEnd; } else { send this, eTick; } } } }
test tc [main=Main]: assert Ends in { Main, W };`, ""},
		{"a copy that comes first in a set", copies + `
on eTick do { var x: machine; foreach (x in ws) { assert x == last, "another is first"; break; } announce eEnd; } } }`, "another is first"},
		{"a copy that doesn't come first in a set", copies + `
on eTick do { var x: machine; foreach (x in ws) { assert x != last, "it is first"; break; } announce eEnd; } } }`, "it is first"},
		{"a copy that comes first, in an assert", copies + `
on eTick do { announce eEnd; last = choose(ws); send this, eNext; } on eNext do { assert last != ws[0], "the first"; } } }`, "the first"},
		{"a copy that doesn't come first, in an assert", copies + `
on eTick do { announce eEnd; last = choose(ws); send this, eNext; } on eNext do { assert last == ws[0], "not the first"; } } }`, "not the first"},
		{"a copy that comes first, by a pure function", copies + `
on eTick do { announce eEnd; last = choose(ws); send this, eNext; } on eNext do { assert last != first(ws), "the first"; } } }
pure first(s: set[machine]): machine = s[0];`, "the first"},
		{"a copy that doesn't come first, by a pure function", copies + `
on eTick do { announce eEnd; last = choose(ws); send this, eNext; } on eNext do { assert last == first(ws), "not the first"; } } }
pure first(s: set[machine]): machine = s[0];`, "not the first"},
		{"the first copy, known by its name", copies + `
on eTick do { announce eEnd; last = choose(ws); send this, eNext; } on eNext do { assert format("{0}", last) != "W(2)", "the first"; } } }`, "the first"},
		{"the first copy, known to a foreign function", knowsSelf + `!= 2` + inTurn, "assertion failed"},
		{"the other copy, known to a foreign function", knowsSelf + `!= 3` + inTurn, "assertion failed"},
		{"an event called enter", `event enter; event eA; event eB;
machine T { start state S { ignore eA; on eB do { assert false, "eB came"; } } }
machine Main { var t: T; start state Q { entry { t = new T(); if ($) { send this, enter; } else { send t, eA; } goto S; } }
  state S { on enter do { send t, eA; send t, eB; } } }`, "eB came"},
		{"a fair choice of a copy just made", `event eTick;
machine W { start state S { ignore eTick; } }
machine Main { start state S { entry { new W(); new W(); send this, eTick; }
  on eTick do { var x: machine; var s: set[machine]; s += (new W()); x = choose(s, s); send x, eTick; } } }`, ""},
		{"a cycle that swaps two copies", never + `event eTok: machine;
machine W { start state S { on eTok do (o: machine) { send o, eTok, this; } } }
machine Main { start state S { entry { var a: W; var b: W; a = new W(); b = new W(); announce eStart; send a, eTok, b; } } }
test tc [main=Main]: assert Never in { Main, W };`, "liveness: Never can loop forever"},
		{"a table of another world", `event eTick;
pure top(): int;
init-condition exists (w: W) :: w.k == top();
machine W { var k: int; start state S { entry (n: int) { k = n; send this, eTick; } on eTick do { assert top() != 2 || k == 2 || k == 1, "two"; } } }
machine Main { start state S { entry { new W(1); if ($) { new W(2); } else { new W(1); } } } }`, ""},
		{"a copy known by its name", copies + `
on eTick do { last = choose(ws); send this, eNext; } on eNext do { assert format("{0}", last) != "W(3)", "the second"; } } }`, "the second"},
		{"a copy known by its name in a text that runs code", copies + `
on eTick do { last = choose(ws); send this, eNext; } on eNext do { print format("{0}", format("{0}", last) == "W(3)" && no()); } } fun no(): bool { assert false, "the second"; return true; } }`, "the second"},
		{"the first copy a map gives", copies + `
on eTick do { announce eEnd; last = choose(ws); send this, eNext; } on eNext do { var m: map[machine, int]; var x: machine; foreach (x in ws) { m[x] = 0; } assert last != keys(m)[0], "the first"; } } }`, "the first"},
		{"any copy a map gives", copies + `
on eTick do { var m: map[machine, int]; announce eEnd; m[choose(ws)] = 0; m[last] = 1; last = choose(keys(m)); assert m[last] == 1, "the other"; } } }`, "the other"},
		{"a copy given something else", `event eTick; event eGo: int;
machine W { var got: int; start state S { on eGo do (n: int) { got = got + n; send this, eTick; } on eTick do { assert got != 3, "got 3"; } } }
machine Main { start state S { entry { var a: W; var b: W; a = new W(); b = new W(); send a, eGo, 1; send b, eGo, 2; if ($) { send a, eGo, 2; } else { send b, eGo, 2; } } } }`, "got 3"},
		{"sends that race for one inbox", `event eA; event eB; event eQuiet;
machine Race { start state S { on eA goto T; on eB do { assert false, "eB first"; } } state T { ignore eA, eB; } }
machine Sender { var r: Race; start state S { entry (p: (r: Race, a: bool)) { send this, eQuiet; if (p.a) { send p.r, eA; } else { send p.r, eB; } } ignore eQuiet; } }
machine Main { start state S { entry { var r: Race; r = new Race(); new Sender((r = r, a = true)); new Sender((r = r, a = false)); } } }`, "eB first"},
		{"a null handler an event would stop", `event eStop;
machine Idle { start state S { on null do { assert false, "nothing came"; } on eStop goto T; } state T { ignore eStop; } }
machine Main { start state S { entry { var m: Idle; m = new Idle(); send m, eStop; } } }`, "nothing came"},
		{"a send whose payload creates a machine", `event eA: machine; event eB;
machine Race { start state S { on eA goto T; on eB do { assert false, "eB first"; } } state T { ignore eA, eB; } }
machine Racer { start state S { entry (r: Race) { send r, eB; } } }
machine Main { start state S { entry { var r: Race; r = new Race(); send r, eA, new Racer(r); } } }`, "eB first"},
		{"an announce whose payload creates a machine", `event eA: machine; event eB;
spec Order observes eA, eB { start state S { on eA goto T; on eB do { assert false, "eB first"; } } state T { ignore eA, eB; } }
machine Racer { start state S { entry { announce eB; } } }
machine Main { start state S { entry { announce eA, new Racer(); } } }
test tc [main=Main]: assert Order in { Main, Racer };`, "eB first"},
		{"a choice a goto carries on", `
machine Main { var x: int; var y: int;
  start state S { entry { if ($) { x = 1; } if ($) { y = 1; } goto T; } }
  state T { entry { y = 0; if ($) { goto U; } } }
  state U { entry { assert x + y == 0, "x is set"; } } }`, "x is set"},
		{"a spec cooled in the middle of each step", heats + `
machine Main { start state S { entry { announce eHeat; send this, eTick; } on eTick do { announce eCool; announce eHeat; send this, eTick; } } }`, ""},
		{"a spec cooled, then hot at a choice", heats + `
machine Main { start state S { entry { send this, eTick; } on eTick do { announce eCool; announce eHeat; if ($) { } announce eCool; send this, eTick; } } }`, ""},
		{"a spec hot only at a choice in each step", heats + `
machine Main { start state S { entry { send this, eTick; } on eTick do { announce eHeat; if ($) { } announce eWarm; send this, eTick; } } }`, "loop forever"},
		{"a spec hot only in the middle of each step", heats + `
machine Main { start state S { entry { send this, eTick; } on eTick do { announce eHeat; announce eWarm; send this, eTick; } } }`, ""},
		{"a spec hot only as each step goes to another state", heats + `
machine Main { start state S { entry { if ($) { } announce eHeat; goto X; } } state X { entry { announce eWarm; send this, eTick; } on eTick goto S; } }`, ""},
		{"a spec hot round a loop of gotos that a choice leaves", heats + `
machine Main { start state S { entry { announce eHeat; goto U; } } state U { entry { if ($) { goto V; } goto X; } }
  state V { entry { announce eHeat; goto U; } } state X { entry { announce eCool; } } }`, ""},
		{"an announcement between two of one step", splits + `
  state X { entry { announce eTwo; } } }`, ""},
		{"an announcement between two of one step, in a loop", splits + `
  state X { entry { announce eTwo; announce eOne; if ($) { goto X; } announce eTwo; } } }`, ""},
		{"an announcement between two steps", splits + `
  state X { entry { new B(); announce eTwo; } } }`, "between"},
		{"a choice that sends only one way", `event eA; event eGo;
machine Last { start state S { on eA do { assert false, "eA came"; } } }
machine Maybe { var l: Last; start state S { entry (x: Last) { l = x; } on eGo do { if ($) { send l, eA; } } } }
machine Main { start state S { entry { var l: Last; var m: Maybe; l = new Last(); m = new Maybe(l); send m, eGo; send m, eGo; } } }`, "eA came"},
	} {
		t.Run(c.name, func(t *testing.T) {
			prog, err := parse(t, c.src)
			if err != nil {
				t.Fatal(err)
			}
			if strings.Contains(c.src, knowsSelf) {
				prog.Foreign("Id", func(c *p.Call, _ []p.Value) p.Value { return p.IntV(c.Self().ID) })
			}
			for tc, err := range prog.Checks() {
				if err != nil {
					t.Fatal(err)
				}
				for _, workers := range []int{1, 4} {
					r := bothWays(t, prog, tc, p.Options{Workers: workers})
					if c.bug == "" && (r.Bug != nil || !r.Complete) || c.bug != "" && (r.Bug == nil || !strings.Contains(r.Bug.Msg, c.bug)) {
						t.Errorf("%d workers: got %+v, want %q", workers, r.Bug, c.bug)
					}
				}
			}
		})
	}
}

// TestReduceSends: a loop of gotos that sends each time round is no infinite loop, even where nobody takes what it sends.
func TestReduceSends(t *testing.T) {
	prog, err := parse(t, `event eGo; event eTo: machine; machine W { start state S { on eTo do (m: machine) { send m, eGo; raise halt; } } }
machine Main { var w: machine; start state S { entry { w = new W(); send w, eTo, this; } on eGo goto A; }
  state A { entry { if ($) { send w, eGo; } else { send w, eGo; } goto A; } } }
test tc [main=Main]: { Main, W };`)
	if err != nil {
		t.Fatal(err)
	}
	if r := bothWays(t, prog, prog.Tests[0], p.Options{Workers: 1, MaxSteps: 50}); !r.Proven() {
		t.Errorf("%d cut, bug %+v", r.Cut, r.Bug)
	}
}

// TestReduceBounded: a bug within max-steps is found though the steps the reduction takes first would use them up.
func TestReduceBounded(t *testing.T) {
	prog, err := parse(t, `event eQ; event eT;
machine Q { start state S { ignore eQ; } }
machine Main { var a: machine; var b: machine; var c: machine; var n: int;
  start state S { entry { a = new Q(); b = new Q(); c = new Q(); send this, eT; }
    on eT do { n = n + 1; send a, eQ; send b, eQ; send c, eQ; if (n == 20 && $) { assert false, "n is 20"; } send this, eT; } } }`)
	if err != nil {
		t.Fatal(err)
	}
	if r := bothWays(t, prog, prog.DefaultTest(), p.Options{MaxSteps: 125, Workers: 1}); r.Bug == nil {
		t.Errorf("no bug in %d states, %d cut", r.States, r.Cut)
	}
}

// TestReduceRegressions: the reduction changes no verdict of P's regression programs that both searches finish.
func TestReduceRegressions(t *testing.T) {
	for dir := range regressionDirs(t) {
		t.Run(filepath.Base(dir), func(t *testing.T) {
			t.Parallel()
			prog, err := pload.Load([]string{dir}, nil)
			if err != nil {
				t.Fatal(err)
			}
			for tc, err := range prog.Checks() {
				if err != nil {
					return // for another test to judge
				}
				bothWays(t, prog, tc, p.Options{Schedules: 3000, MaxSteps: 2000, Workers: 2})
			}
		})
	}
}

// TestReduceRing: workers that go round a loop of gotos from different places leave no other machine's steps out.
func TestReduceRing(t *testing.T) {
	const n = 1000
	var b strings.Builder
	fmt.Fprintf(&b, `event eX; event eBad;
machine V { start state S { on eBad do { send this, eX; } on eX do { assert false, "missed"; } } }
machine Main { start state S { entry { var k: int; var v: V; v = new V(); k = choose(3); if (k == 0) { return; } send v, eBad; if (k == 1) { goto A0; } goto A%d; } }
`, n/2)
	for i := range n {
		fmt.Fprintf(&b, "  state A%d { entry { var b: int; b = choose(1); goto A%d; } }\n", i, (i+1)%n)
	}
	b.WriteString("}\ntest tc [main=Main]: { Main, V };")
	prog, err := parse(t, b.String())
	if err != nil {
		t.Fatal(err)
	}
	for tc, err := range prog.Checks() {
		if err != nil {
			t.Fatal(err)
		}
		for range 5 {
			if r := prog.Check(t.Context(), tc, p.Options{Exhaustive: true, SearchMemory: searchMemory, Workers: 2}); r.Bug == nil || !strings.Contains(r.Bug.Msg, "missed") {
				t.Fatalf("%d states, complete %v: %+v", r.States, r.Complete, r.Bug)
			}
		}
	}
}

// Pure functions without a body that tell three machines W apart.
const (
	pureOne  = "pure one(): W; init-condition one() is W;"
	pureNext = "pure next(w: W): W; init-condition forall (w: W) :: next(w) is W && next(w) != w && next(next(w)) != w;"
)

// swapCases are such functions, each with conditions on the order in which the machines went that some order breaks.
var swapCases = [][]string{
	{pureOne, "went[0] != one()", "went[1] != one()", "went[2] != one()", "went[0] == one()", "went[1] == one()", "went[2] == one()"},
	{pureOne + " pure other(): W; init-condition other() is W && other() != one();", "went[0] != one()", "went[0] != other()", "went[1] != one()",
		"went[1] != other()", "went[2] != one() || went[0] != other()", "went[2] != one() || went[1] != other()"},
	{pureNext, "next(went[0]) != went[1]", "next(went[0]) != went[2]", "next(went[1]) == went[2]", "next(went[1]) == went[0]"},
	{"pure linked(a: W, b: W): bool; init-condition forall (a: W, b: W) :: linked(a, b) ==> !linked(b, a); init-condition exists (a: W, b: W) :: linked(a, b);",
		"!linked(went[0], went[1])", "!linked(went[1], went[0])", "!linked(went[0], went[2])", "!linked(went[2], went[0])", "!linked(went[1], went[2])", "!linked(went[2], went[1])"},
	{"pure team(): set[W]; init-condition exists (w: W) :: w in team(); init-condition exists (w: W) :: !(w in team());",
		"went[0] in team()", "went[1] in team()", "went[2] in team()", "!(went[0] in team())", "!(went[1] in team())", "!(went[2] in team())"},
}

// TestExhaustivePureTablesSwap: machines that a pure function without a body tells apart don't change places without it, and
// those that it doesn't still do.
func TestExhaustivePureTablesSwap(t *testing.T) {
	// three machines announce in any order, and the last lets the spec look at the order
	check := func(decl, holds string, o p.Options) p.Result {
		t.Helper()
		prog, err := parse(t, `event eHi: W;
machine W { start state S { entry { announce eHi, this; } } }
spec Order observes eHi { var went: seq[W];
  start state S { on eHi do (w: W) { went += (sizeof(went), w); if (sizeof(went) == 3) { assert `+holds+`; } } } }
machine Main { start state S { entry { var i: int; while (i < 3) { new W(); i = i + 1; } } } }
test tc [main=Main]: assert Order in { Main, W };
`+decl)
		if err != nil {
			t.Fatal(err)
		}
		o.Exhaustive, o.Workers = true, 1
		return prog.Check(t.Context(), prog.Test("tc"), o)
	}
	for _, c := range swapCases {
		for _, holds := range c[1:] {
			if r := check(c[0], holds, p.Options{}); r.Bug == nil {
				t.Errorf("%s\n%s: no bug, proven %v, %s", c[0], holds, r.Proven(), r.Pures)
			}
		}
	}
	for _, c := range []struct {
		decl, asks string
		most       int
	}{
		{"", "true", 9},
		{pureOne, "went[0] == one() || went[0] != one()", 9},
		{pureNext, "next(went[0]) != went[0]", 8},
	} {
		r, all := check(c.decl, c.asks, p.Options{}), check(c.decl, c.asks, p.Options{NoReduce: true})
		t.Logf("%d states instead of %d: %s", r.States, all.States, c.asks)
		if !r.Proven() || !all.Proven() || r.States > c.most {
			t.Errorf("%s: %d states, proven %v and without reductions %v; want at most %d states", c.asks, r.States, r.Proven(), all.Proven(), c.most)
		}
	}
}

// TestExhaustiveSwapsCopies: machines of a kind that change places give no new state, unless code may tell them apart.
func TestExhaustiveSwapsCopies(t *testing.T) {
	states := func(extra string) int {
		prog, err := parse(t, `event eTick; event eAt: (w: machine, n: int);
machine W { var b: machine; var n: int; start state S { entry (dest: machine) { b = dest; send this, eTick; }
  on eTick do { n = n + 1; send b, eAt, (w = this, n = n); if (n < 3) { send this, eTick; } } } }
machine Main { var at: map[machine, int]; start state S { entry { var i: int; while (i < 3) { new W(this); i = i + 1; } }
  on eAt do (a: (w: machine, n: int)) { at[a.w] = a.n; `+extra+` } } }`)
		if err != nil {
			t.Fatal(err)
		}
		n := 0
		for tc, err := range prog.Checks() {
			if err != nil {
				t.Fatal(err)
			}
			res := prog.Check(t.Context(), tc, p.Options{Exhaustive: true, SearchMemory: searchMemory, Workers: 1})
			if res.Bug != nil || !res.Complete {
				t.Fatalf("bug %+v, complete %v", res.Bug, res.Complete)
			}
			n = res.States
		}
		return n
	}
	alike, apart := states(""), states(`if (format("{0}", a.w) == "") { raise halt; }`)
	for _, text := range []string{`print format("{0} is at {1}", a.w, a.n);`, `assert a.n < 4, "at " + format("{0}: {1}", at, format("{0}", a.w));`,
		`assert a.w in keys(at) && a.n in values(at) && sizeof(keys(at)) == sizeof(values(at)), format("{0}", keys(at));`} {
		if n := states(text); n != alike {
			t.Errorf("%d states with %s, %d without", n, text, alike)
		}
	}
	for _, code := range []string{`print format("{0}", format("{0}", a.w) == "" && choose(1) == 0);`, `assert format("{0}", a.w) != "", "no name";`,
		`assert keys(at)[0] in at;`} {
		if n := states(code); n < 2*alike {
			t.Errorf("%d states with %s, %d without: want the copies told apart", n, code, alike)
		}
	}
	t.Logf("%d states, %d with the copies told apart", alike, apart)
	if 3*alike > apart {
		t.Errorf("%d states, %d with the copies told apart: want at most a third", alike, apart)
	}
}
