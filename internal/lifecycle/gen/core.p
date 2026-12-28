//pogo:unordered
// ---- What Go does: goroutines, channels, a heap of numbered objects. The rest is Go, translated. ----

// k 0: a number (0 is nil, false and ""; from a million on, see big); 1: object v, part o; 2: from outside, unknown v (0: one nobody
// asks twice), plus o; 3: function v; 4: pogo doesn't know, unknown v, and o is the forgotten data it comes from, until the step is over;
// 5: a number, v or more; how large exactly is the forgotten data o; 6: a text, or a number that isn't whole; from 3000000 on, a key from outside
type tVal = (k: int, v: int, o: int);
type tFact = (known: bool, now: tVal, not: seq[tVal], low: bool, lo: int, high: bool, hi: int, used: bool); // used: something was computed from it that is taken for an unknown of its own; the rest is what was found out about an unknown
type tCoin = (at: int, from: int, n: int, up: bool);
type tCase = (puts: bool, ch: tVal, x: tVal, dst: int, t: int, brief: bool, room: bool); // dst: the register of what is received, or -1; t: see kinds; brief: a clock that was only just set; room: the program says that there is
// k 1: channels; 2: until a is 0; 3: others may come first, a is what they may change; 4: the stop signal, or if a is 1 one of others, which come until then; 5: close a; 6: the
// process exits; 7: a call outside, back once channel a is closed; 8: once more round a loop; 11: a call outside whose work is lost if the process ends, unless
// channel a is closed; 12: main has returned
type tWait = (k: int, cs: seq[tCase], dflt: bool, a: tVal, d: int, ok: int);
type tDefer = (f: tVal, args: seq[tVal]);
type tFrame = (pc: int, d: int, n: int, own: bool, hard: bool, fn: int, r: map[int, tVal], df: seq[tDefer]); // d, n: the caller's registers for the results; own: a deferred call; hard: see fails, a loop that this holds for goes by what it returns
// pan 1: panics and says why, with thrown if the program asks; lv, site: see apart; last: runs what tells others it ended; turns: of one in the middle of a step; cut: main may return without it
type tGo = (st: seq[tFrame], pan: int, why: string, thrown: tVal, lv: int, site: int, last: bool, turns: map[int, int], cut: bool);
// some: a big buffer holds 1, or 2 and more; full: and no more go in; closed 2: its time was up; late: what is under it may not know yet; soft: it ended by one it is under, and may not know, 2: or have ended by itself (lax); tick: core.go's Once ...; by: closed by one left out as it ended, started at by - 1; less than 0: and one has received that
type tChan = (cap: int, buf: seq[tVal], some: int, full: bool, closed: int, late: bool, soft: int, tick: int, up: int, rough: int, by: int);
type tPick = (g: int, i: int, how: int); // how 1: the buffer is full
type tShape = (how: int, n: int, plain: bool, at: seq[int]);

event eStep;
event eSignal;
event eExit;
event eGuess: bool; // whether only what is sure counts
event eLimit: string;
event eFew;
event eCantTell: string;
event eJoin: int;
event eAway; // a goroutine that others were left out for ends the process
event eLeft: int; // for the scenarios Left<n>: a goroutine of main's was left out
event eRelies; // the end of one left out may have to come first for one that others were left out for to end, or for others to go on without it
event eAim; // the goroutine asked about has started, see aim
event eFail: (what: string, sure: bool);

machine Run {
  var gs: seq[tGo];
  var heap: map[int, map[int, tVal]]; // parts that are 0 are left out; part -1: those left out are unknown. Globals are below 0
  var maps: map[int, map[tVal, tVal]];
  var chans: map[int, tChan];
  var facts: map[int, tFact];
  var next: int;         // the number of the next object
  var shared: set[int];  // objects more than one goroutine can come to
  var low: map[int, int]; // the lowest level that can
  var ghost: map[int, set[int]]; // those that goroutines left out could: of each the level it was started from * 1000 + where
  var owed: map[int, set[int]]; // what those left out changed as they ended, and where those were started; or others that had waited for that
  var after: bool;       // one waited for that
  var names: int;        // how many strings from outside are told apart
  var begun: bool;       // main; until then a panic is how a program says that it can't start
  var signalled: bool;
  var away: bool;        // main has returned, see works
  var guess: bool;      // the way here rests on what pogo doesn't know
  var alone: bool;       // the one left out that this part follows has started
  var aimed: bool;       // the one asked about has, see aim
  var trail: int;        // how far along the way of a bug that is looked for again
  var left: tPick;       // where the last goroutine that went on did, for that
  var sure: bool;        // the test Shutdown: ends at the first guess

  // while a goroutine runs: its innermost call, the others, and the rest of tGo
  var fr: tFrame;
  var st: seq[tFrame];
  var pan: int;
  var thrown: tVal;
  var lv: int;
  var site: int;
  var last: bool;
  var cut: bool;
  var args: seq[tVal];
  var cells: seq[int];   // see given
  var callee: tVal;
  var why: string;
  var fresh: seq[tGo];
  var over: bool;
  var leaked: bool;      // others may have come to what was its own
  var moved: bool;       // it went past a wait, or chose
  var turns: map[int, int]; // the loops it went round, by how deep they are
  var dirty: set[int]; var heap0: map[int, map[int, tVal]]; var chans0: map[int, tChan]; var maps0: map[int, map[tVal, tVal]]; // see touch
  var flips: tCoin;      // the last coin
  var ways1: int;        // how many ways it chose; after a few the step goes on in a next one, so that ways which come to the same are one
  var firm: bool;        // what is asked is the same each time round a loop
  var hard: bool;        // of what is called next, see tFrame
  var skim: bool;        // only what tells others that a goroutine ended is run
  var ending: int;       // where that was started, + 1

  start state Init {
    entry (s: bool) {
      sure = s;
      next = 1;
      fr = frame(0, default(seq[tVal]), -1, 0, false);
      leaked = true;
      go();
      gs += (0, saved());
      settle();
    }
    on eStep do { step(); }
  }
  state Over { ignore eStep; }

  fun saved(): tGo {
    var g: tGo;
    g = (st = st, pan = pan, why = why, thrown = thrown, lv = lv, site = site, last = last, turns = default(map[int, int]), cut = cut);
    if (fr.pc != 0) { keep(); g.st += (sizeof(st), fr); if (fr.pc < 100000) { g.turns = turns; } }
    return g;
  }
  fun load(g: tGo) {
    st = g.st; fr = st[sizeof(st) - 1]; st -= (sizeof(st) - 1); pan = g.pan; why = g.why; thrown = g.thrown; lv = g.lv; site = g.site; last = g.last; cut = g.cut;
    turns = g.turns; moved = true;
  }
  fun clear() {
    fr = default(tFrame); st = default(seq[tFrame]); pan = 0; thrown = default(tVal); lv = 0; site = 0; last = false; cut = false; args = default(seq[tVal]); why = "";
    leaked = false; moved = false; turns = default(map[int, int]); flips = default(tCoin); ways1 = 0;
  }

  // settle ends a step: what was started runs to its first wait, objects are numbered anew, and steps no other goroutine
  // can tell go on at once.
  fun settle() {
    var g: tGo; var i: int; var at: int; var ps: seq[tPick]; var some: bool; var many1: bool; var w: tWait;
    var been: set[(int, int)]; // which goroutine went on where: one that comes round again does so in a next step
    some = true;
    while (some && !over) {
      while (sizeof(fresh) > 0 && !over) {
        g = fresh[0];
        fresh -= (0);
        load(g);
        leaked = true;
        go();
        if (fr.pc != 0) { gs += (sizeof(gs), saved()); }
      }
      i = 0;
      while (i < sizeof(gs) && !over) { if (sizeof(gs[i].st) == 0) { if (i == 0 && gs[0].pan == 2) { gs[0].st += (0, idle()); } else if (i == 0) { exits(); } else { gs -= (i); } } else { i = i + 1; } }
      if (over) { break; }
      if (aimed) {
        some = false;
        foreach (g in gs) { if (g.site == aim()) { some = true; } }
        if (!some) { exits(); break; }
      }
      if (alone && only() >= 0 && once() && !sure) { // all it did is over: the rest is main's part
        some = false;
        foreach (g in gs) { if (g.lv > 0) { some = true; } }
        if (!some) { exits(); break; }
      }
      renumber();
      some = false; i = 0;
      while (i < sizeof(gs) && !some && !many1) {
        w = top(i); ps = early(i, w);
        if (sizeof(ps) > 0) {
          at = gs[i].st[sizeof(gs[i].st) - 1].pc;
          if ((i, at) in been) { many1 = true; break; }
          been += ((i, at));
          some = true; ps = placed(ps, i); if (trailing()) { follows(gs[i]); } take(pick(ps, ps), w, default(seq[tWait]), 1); many1 = ways1 > 0 || sizeof(ps) > 1;
        }
        i = i + 1;
      }
    }
    if (over) { quit(); } else { clear(); send this, eStep; }
  }
  fun idle(): tFrame { var f: tFrame; f.pc = 100000; return f; } // main ended alone: it stays, and does nothing
  fun quit() {
    clear();
    gs = default(seq[tGo]); heap = default(map[int, map[int, tVal]]); maps = default(map[int, map[tVal, tVal]]); chans = default(map[int, tChan]); facts = default(map[int, tFact]);
    shared = default(set[int]); low = default(map[int, int]); ghost = default(map[int, set[int]]); owed = default(map[int, set[int]]); after = false; next = 0; fresh = default(seq[tGo]); names = 0; trail = 0; aimed = false; left = default(tPick);
    goto Over;
  }
  fun placed(ps: seq[tPick], g: int): seq[tPick] { var i: int; while (i < sizeof(ps)) { ps[i].g = g; i = i + 1; } return ps; }
  fun top(i: int): tWait { return look(gs[i].st[sizeof(gs[i].st) - 1].pc, gs[i].st[sizeof(gs[i].st) - 1].r); }

  // go runs up to the next wait others can tell; fr.pc is 0 when the goroutine has ended.
  fun go() { run(); if (sizeof(dirty) > 0) { told(); } }
  fun run() {
    var n: int; var ps: seq[tPick]; var w: tWait;
    while (!over) {
      while (fr.pc != 0 && fr.pc < 100000 && !over) {
        if (ways1 > 2 && !skim && sizeof(dirty) == 0) { return; }
        n = n + 1;
        if (n > 3000) { moved = true; } // a loop that never waits
        if (n > 9000) { lost("what a loop does"); return; }
        exec(fr.pc);
      }
      if (fr.pc == 0 || over) { return; }
      w = look(fr.pc, fr.r);
      if (w.k == 12) { away = true; cut = true; fr = idle(); return; }
      rival(w, lv, site); peeks(w);
      if (over) { return; }
      if (skim && (w.k == 3 || w.k == 5 || w.k == 9 || w.k == 10)) { pass(w, (g = 0, i = 0, how = 0)); }
      else {
        ps = soon(w);
        if (sizeof(ps) == 0) { return; }
        pass(w, here(ps));
      }
      moved = true;
    }
  }

  fun frame(f: int, a: seq[tVal], d: int, n: int, own: bool): tFrame {
    var r: map[int, tVal]; var i: int;
    while (i < sizeof(a)) { if (a[i].k != 0 || a[i].v != 0 || a[i].o != 0) { r[i] = a[i]; } i = i + 1; }
    return (pc = entryOf(f), d = d, n = n, own = own, hard = false, fn = f, r = r, df = default(seq[tDefer]));
  }
  fun r(i: int): tVal { if (i in fr.r) { return found(fr.r[i]); } return default(tVal); }
  fun of(r: map[int, tVal], i: int): tVal { if (i in r) { return found(r[i]); } return default(tVal); }
  fun set1(i: int, v: tVal) { if (v.k == 0 && v.v == 0 && v.o == 0) { fr.r -= (i); } else { fr.r[i] = v; } }
  fun num(n: int): tVal { return (k = 0, v = n, o = 0); }
  fun bool1(b: bool): tVal { if (b) { return num(1); } return num(0); }
  fun arg(v: tVal) { args += (sizeof(args), v); }
  fun outer(): tVal { return (k = 2, v = 0, o = 0); }
  fun unheard(): tVal { return (k = 2, v = 0, o = 1); } // a function of the program that does nothing others can tell
  fun gone(n: int): tVal { print format("reads {0}", n); return made((k = 4, v = 0, o = n)); } // forgotten data is read
  fun shade(n: int): tVal { print format("reads {0}", n); return (k = 4, v = 0, o = n); } // gone, for what nobody may ask for
  fun forgot(v: tVal) { if (v.k == 4) { print format("rests on {0}", v.o); rests(); } } // the way on rests on it
  fun asked(v: tVal) { if (v.k == 2 && v.v in facts && facts[v.v].used) { rests(); } } // it is decided what v is
  // derived is something computed from v: an unknown of its own, unless more is known of v
  fun derived(v: tVal): tVal {
    if (v.k == 4) { return vague(v); }
    if (v.k != 2) { return dunno(); }
    if (v.v == 0) { return outer(); }
    if (v.v in facts) { return dunno(); }
    facts[v.v] = default(tFact); facts[v.v].used = true;
    return some();
  }
  fun plus(a: tVal, n: int): tVal { if (a.v == 0) { return a; } a.o = a.o + n; if (a.o > most() || a.o < -most()) { a.o = 0; return derived(a); } return a; }
  fun made(v: tVal): tVal { var x: tVal; x = some(); if (v.k == 4) { x.k = 4; x.o = v.o; } return x; } // something new made of v
  fun text(v: tVal): tVal { if (v == default(tVal)) { return v; } return made(v); } // the text in v
  fun vague(v: tVal): tVal { v.v = 0; return v; } // what is made of v, a k 4, and nobody asks twice
  fun either(v: tVal): bool { // whether v, unknown, is so
    moved = true;
    if (v.k != 4) { asked(v); return coin(); }
    forgot(v);
    ways1 = ways1 + 1;
    return $;
  }
  fun known(v: tVal): tVal { if (v.k == 4) { return vague(v); } return bool1(v.k == 0 || v.k == 1 && isBox(v)); }
  fun owned(v: tVal): tVal { if (v.k == 4) { return vague(v); } return bool1(v.k == 1 && !open1(v.v)); }
  fun forgotten(v: tVal): tVal { return bool1(v.k == 4); }
  fun like(v: tVal): tVal { return made(v); }
  fun dunno(): tVal { return (k = 4, v = 0, o = 0); }

  //DEBUG fun stack() { var f: tFrame; foreach (f in st) { print format("STACK {0}", f.pc); } print format("STACK {0}", fr.pc); }
  fun lost(what: string) {
    //DEBUG stack();
    if (!over) { announce eCantTell, what; } over = true; }
  fun grows(what: string) { if (guess) { lost(what); } else { limit(what); } } // forgotten data may say how many there are
  fun few() { if (!over) { announce eFew; } } // there may be more of something than this run has
  fun limit(what: string) { if (!over) { announce eLimit, what; } over = true; }
  fun join(s: int) { if (!over) { if (trailing()) { announce eExit; } else { announce eJoin, s; } } over = true; }
  fun exits() { if (!over) { announce eExit; } over = true; }
  fun fail(what: string) { if (works()) { exits(); } else { report(what); } }
  fun report(what: string) {
    if (!over) { if (guess) { announce eFail, (what = format("possible: {0}", what), sure = false); } else { announce eFail, (what = what, sure = true); } }
    over = true;
  }
  fun rests() { if (!guess) { guess = true; announce eGuess, sure; } if (sure) { over = true; } }

  // coin is either; asked for ever at one place it comes up both ways
  fun coin(): bool {
    var c: seq[tCoin]; var x: tCoin;
    moved = true; ways1 = ways1 + 1;
    if (sizeof(st) > 0) { x.from = st[sizeof(st) - 1].pc; }
    if (flips.at == fr.pc && flips.from == x.from) { x.n = flips.n + 1; }
    x.at = fr.pc;
    flips = x;
    c += (0, x); x.up = true; c += (1, x);
    if (firm) { x = choose(c); } else { x = choose(c, c); }
    return x.up;
  }

  fun firmly(): bool { var b: bool; firm = true; b = coin(); firm = false; return b; } // it may come up one way for ever

  // ---- unknowns ----
  fun some(): tVal { next = next + 1; return (k = 2, v = next - 1, o = 0); }
  fun over(n: int): tVal { var v: tVal; v = some(); bounds(v, n, true); return v; } // n or more
  fun found(v: tVal): tVal { if ((v.k == 2 || v.k == 4) && v.v in facts && facts[v.v].known) { return found1(v); } return v; }
  fun found1(v: tVal): tVal {
    var x: tVal;
    x = facts[v.v].now;
    if (v.k == 2 && v.o != 0) { if (x.k == 0) { return num(x.v + v.o); } return outer(); }
    return x;
  }
  // nilOr is all that matters of v: whether it is nil
  fun nilOr(v: tVal): tVal {
    v = found(v);
    if (v.k == 1 || v.k == 3 || (v.k == 0 && v.v != 0) || ((v.k == 2 || v.k == 4) && isNot(v, num(0)))) { return num(1); }
    return v;
  }
  // theirVar: a library's variable g is read. It holds something unknown; args: a list of one or more, the program's name; some1: not nil
  fun theirVar(g: int, args: bool, some1: bool) {
    var s: tVal;
    if (0 - g in heap) { return; }
    heap[0 - g] = default(map[int, tVal]); heap[0 - g][-1] = num(1);
    if (args) { s = solid(some()); bounds(ld(add(s, 1)), 1, true); heap[0 - g][0] = s; }
    if (some1) { heap[0 - g][0] = thing(); }
  }
  // thing is something from outside that isn't nil
  fun thing(): tVal { var c: tVal; c = some(); facts[c.v] = default(tFact); facts[c.v].not += (0, num(0)); return c; }
  fun decide(s: tVal, v: tVal) { if (s.v > 0) { facts[s.v] = (known = true, now = v, not = default(seq[tVal]), low = false, lo = 0, high = false, hi = 0, used = false); } }
  fun isNot(s: tVal, v: tVal): bool { return s.v in facts && v in facts[s.v].not; }
  // solid is a pointer, list or map from outside as an object whose parts are unknown until asked for
  fun solid(a: tVal): tVal {
    var t: tVal;
    if (a.k != 2 || a.v == 0) { return a; }
    t = obj();
    heap[t.v] = default(map[int, tVal]);
    heap[t.v][-1] = num(1);
    decide(a, t);
    return t;
  }

  // ---- memory ----
  fun obj(): tVal { next = next + 1; return (k = 1, v = next - 1, o = 0); }
  fun open1(id: int): bool { return id in heap && -1 in heap[id]; }
  fun fld(v: tVal, o: int): tVal { if (v.k == 0) { return v; } return add(v, o); } // a part of a struct's value
  fun part1(v: tVal, o: int): tVal { if (v.k == 0) { return v; } return ld(add(v, o)); }
  fun add(a: tVal, o: int): tVal { a = solid(a); if (a.k == 1) { a.o = a.o + o; } else if (a.k == 0) { a = outer(); } else if (a.k == 4) { a.v = 0; } return a; }
  fun ld(a: tVal): tVal {
    var t: tVal;
    a = solid(a);
    if (a.k == 1) {
      if (a.v in heap && a.o in heap[a.v]) { return found(heap[a.v][a.o]); }
      if (open1(a.v)) { t = some(); heap[a.v][a.o] = t; return t; }
      return default(tVal);
    }
    if (a.k == 0) { return outer(); }
    return made(a);
  }
  fun isRef(v: tVal): bool { return v.k == 1; }
  // touch: it may change id. What a goroutine that others were left out for did to what those below can come to, they can tell,
  // if it isn't as it was when the step is over.
  fun touch(id: int) {
    if (skim || after) { if (!(id in owed)) { owed[id] = default(set[int]); } if (skim) { owed[id] += (ending - 1); } }
    if (lv > 0 && !last && !skim && (id < 0 || (id in low && low[id] < lv)) && !(id in dirty)) {
      dirty += (id);
      if (id in heap) { heap0[id] = heap[id]; }
      if (id in chans) { chans0[id] = chans[id]; }
      if (id in maps) { maps0[id] = maps[id]; }
    }
  }
  // comes: a call outside comes back now, as it does beneath one the program says that of
  fun comes(): tVal { var f: tFrame; foreach (f in st) { if (told1(f.pc)) { return num(1); } } return outer(); }
  // outlives: a call that is given channel c goes on after the stop
  fun outlives(c: tVal): bool {
    forgot(c);
    if (c.k == 2) { rests(); }
    return c.k != 1 || (ender(c.v) == 0 && ticks(c.v, 4) == 0);
  }
  // rely: what the goroutine waited for has come, or it reads what it may be waiting for. met: another did it just now.
  fun rely(id: int, met: bool) {
    var so: bool; var g: tGo; var s: int;
    if (skim || over || sizeof(owed) == 0 && !after) { return; }
    so = met && after;
    while (id != 0) {
      if (id in owed) { so = true; foreach (s in owed[id]) { print format("relies on {0}", s); } }
      if (id in chans) { id = chans[id].up; } else { id = 0; }
    }
    if (so) {
      after = true; rests();
      so = lv > 0;
      foreach (g in gs) { if (g.lv > 0) { so = true; } }
      foreach (g in fresh) { if (g.lv > 0) { so = true; } }
      if (so) { announce eRelies; }
    }
  }
  fun meet(id: int) { if (lv > 0 && !last && !skim && id in low && low[id] < lv) { join(site); } }
  // missed is the one left out, started from the highest level, that might have ended the wait at a
  fun missed(a: tVal, most1: int): int {
    var l: int;
    while (a.k == 1 && a.v != 0) {
      if (a.v in ghost) { foreach (l in ghost[a.v]) { if (l > most1) { most1 = l; } } }
      if (a.v in chans) { a.v = chans[a.v].up; } else { a.v = 0; }
    }
    return most1;
  }
  // rival: one left out may be at the other end of a channel that another one waits at: then one of them stays in
  fun rival(w: tWait, l: int, s: int) {
    var c: tCase; var o: int; var least: int; var at: int;
    if (l == 0 || skim || w.k != 1) { return; }
    foreach (c in w.cs) {
      if (c.ch.k == 1 && c.ch.v in ghost && c.ch.v in chans && chans[c.ch.v].cap == 0) {
        least = -1;
        foreach (o in ghost[c.ch.v]) { if ((least < 0 || o < least) && atEnd(o % 1000, c.t, !c.puts)) { least = o; } }
        if (least >= 0) {
          at = least % 1000;
          if (least / 1000 >= l || (repeats(s) && !repeats(at))) { join(at); } else { join(s); }
          return;
        }
      }
    }
  }
  // peeks: one that looks without waiting whether one left out has ended may find that it hasn't, though here it did at once:
  // then that one stays in. Who waits for it can't tell when it ended.
  fun peeks(w: tWait) {
    var c: tCase;
    if (skim || !w.dflt) { return; }
    foreach (c in w.cs) { if (c.ch.k == 1 && c.ch.v in chans) { peek(c.ch.v); } }
  }
  fun peek(id: int) { // what is under one that ended may know it later than who waited for that one
    var e: int; e = ender(id);
    if (skim || e == 0) { return; }
    if (chans[e].by > 0) { join(chans[e].by - 1); } else if (chans[e].by < 0 && e != id) { join(-1 - chans[e].by); }
  }
  fun told() {
    var id: int; var same: bool;
    foreach (id in dirty) {
      same = (id in heap) == (id in heap0) && (!(id in heap) || heap[id] == heap0[id]);
      if (same && id in chans) { same = chans[id] == chans0[id]; }
      if (same && id in maps) { same = maps[id] == maps0[id]; }
      if (!same) {
        //DEBUG if (id in heap) { print format("tells by {0} {1}", id, heap[id]); } if (id in chans) { print format("tells by {0} {1}", id, chans[id]); } if (id in maps) { print format("tells by {0} {1}", id, maps[id]); }
        join(site);
      }
    }
    dirty = default(set[int]); heap0 = default(map[int, map[int, tVal]]); chans0 = default(map[int, tChan]); maps0 = default(map[int, map[tVal, tVal]]);
  }
  fun sto(a: tVal, v: tVal) {
    a = solid(a);
    if (a.k == 4) { forgot(a); lost("where a value is stored"); return; }
    if (a.k != 1) { return; }
    touch(a.v); if ((a.v < 0 || a.v in shared) && isRef(v)) { leaked = true; }
    if (v == default(tVal) && !open1(a.v)) {
      if (a.v in heap) { heap[a.v] -= (a.o); if (sizeof(heap[a.v]) == 0) { heap -= (a.v); } }
    } else {
      if (!(a.v in heap)) { heap[a.v] = default(map[int, tVal]); }
      heap[a.v][a.o] = v;
    }
  }
  fun came(a: tVal) { if (a.k == 1) { rely(a.v, false); } }
  fun read(a: tVal): tVal { came(a); return ld(a); }
  fun out(a: tVal, n: int): tVal { // a struct's value: a copy nobody changes
    var t: tVal; var i: int;
    a = solid(a);
    if (a.k == 1) { rely(a.v, false); }
    if (a.k != 1) { return a; }
    t = obj();
    foreach (i in offs(a, n)) { sto(add(t, i), ld(add(a, i))); }
    return t;
  }
  // offs are the parts of the n at a that may not be 0
  fun offs(a: tVal, n: int): seq[int] {
    var s: seq[int]; var o: int; var i: int;
    if (a.k == 1 && a.v in heap) {
      if (open1(a.v)) { while (i < n) { s += (i, i); i = i + 1; } }
      else { foreach (o in sorted(keys(heap[a.v]))) { if (o >= a.o && o < a.o + n) { s += (sizeof(s), o - a.o); } } }
    }
    return s;
  }
  fun into(a: tVal, v: tVal, n: int) {
    var i: int; var s: seq[int];
    a = solid(a); v = solid(v);
    if (a.k != 1) { sto(a, v); return; }
    if (v.k > 1) { while (i < n) { sto(add(a, i), ld(add(v, i))); i = i + 1; } return; }
    s = offs(v, n);
    foreach (i in offs(a, n)) { if (!(i in s)) { sto(add(a, i), num(0)); } }
    foreach (i in s) { sto(add(a, i), ld(add(v, i))); }
  }
  // equal is whether the structs a and b, of n parts, are
  fun equal(a: tVal, b: tVal, n: int): tVal {
    var i: int; var e: tVal; var s: seq[int];
    a = solid(a); b = solid(b);
    if (a.k > 1 || b.k > 1) { return mixed(a, b); }
    s = offs(a, n);
    foreach (i in offs(b, n)) { if (!(i in s)) { s += (sizeof(s), i); } }
    foreach (i in s) { e = eq(part1(a, i), part1(b, i)); if (!trial(e)) { return num(0); } }
    return num(1);
  }
  // fill is what code outside does to v, of type t (0: an interface), that it is given: see shape. sure: it is there to be filled
  fun fill(v: tVal, t: int, sure1: bool) {
    var s: tShape; var i: int; var o: int; var n: tVal;
    if (t == 0) { if (v.k != 1 || !isBox(v)) { return; } t = typeOf(v); v = ld(v); }
    s = shape(t);
    if (s.how == 0 || v.k == 0 || !sure1 && !s.plain) { return; }
    if (v.k == 4) { forgot(v); lost("what is written outside"); return; }
    v = solid(v);
    if (s.how == 5) { lost("what is written to a long array"); return; }
    if (s.how == 1) { foreach (o in s.at) { sto(add(v, o), filled(sure1)); } return; }
    if (v.k != 1) { return; }
    if (s.how == 3) { touch(v.v); maps -= (v.v); if (!sure1) { rests(); } return; }
    n = len(v); v = ld(v);
    if (n.k == 0 && n.v <= 16) {
      while (i < n.v) {
        if (s.how == 4) { fill(ld(add(v, i)), 0, sure1); }
        foreach (o in s.at) { sto(add(v, i * s.n + o), filled(sure1)); }
        i = i + 1;
      }
      return;
    }
    if (v.k != 1) { return; }
    if (s.how == 4) { lost("what is written outside"); return; }
    if (v.v in heap) { foreach (o in keys(heap[v.v])) { if (o < v.o && o != -1) { sure1 = false; } } } // those before stay
    if (!sure1) { rests(); }
    touch(v.v); heap[v.v] = default(map[int, tVal]); heap[v.v][-1] = num(1);
  }
  fun filled(sure1: bool): tVal { if (sure1) { return some(); } return dunno(); }
  fun swap(v: tVal, t: int, i: tVal, j: tVal) {
    var n: int; var o: int; var x: tVal; var y: tVal;
    if (t == 0) { t = typeOf(v); v = inside(v); }
    n = shape(t).n;
    x = at(v, i, n, false); y = at(v, j, n, false);
    while (o < n && !over) { v = ld(add(x, o)); sto(add(x, o), ld(add(y, o))); sto(add(y, o), v); o = o + 1; }
  }
  fun zero(s: tVal, n: int) { // clear of a list, the elements of which have n parts
    var l: tVal; var i: int;
    l = len(s);
    if (l.k != 0) { forgot(l); lost("which elements are cleared"); return; }
    while (i < l.v * n) { sto(add(ld(s), i), num(0)); i = i + 1; }
  }
  // a list is an object nobody changes: where its elements are, and how many
  fun list(at: tVal, n: tVal): tVal { var t: tVal; t = obj(); sto(t, at); sto(add(t, 1), n); return t; }
  fun len(s: tVal): tVal {
    var n: tVal;
    s = solid(s);
    if (s.k == 4) { return vague(s); }
    if (s.k != 1) { return s; }
    n = ld(add(s, 1));
    if (n.k == 2 && n.v > 0 && n.o == 0 && !(n.v in facts)) { facts[n.v] = default(tFact); facts[n.v].low = true; }
    return n;
  }
  fun at(s: tVal, i: tVal, n: int, looks: bool): tVal { // &s[i]
    s = solid(s);
    if (s.k == 4) { return vague(s); }
    if (s.k != 1) { return s; }
    if (i.k == 0) { return add(ld(s), i.v * n); }
    return atA(ld(s), i, n, len(s), looks);
  }
  // atA is part i of the array at s, that has l; looks: it is only read. Of a long one, those that are 0 are all alike then.
  fun atA(s: tVal, i: tVal, n: int, l: tVal, looks: bool): tVal {
    var j: int; var js: seq[int]; var o: int;
    s = solid(s);
    if (i.k == 0 || s.k != 1) { return add(s, i.v * n); }
    if (open1(s.v)) { forgot(i); return outer(); } // one of them
    if (l.k == 0 && l.v <= 12) { while (o < l.v) { js += (o, o); o = o + 1; } }
    else {
      if (!looks) { grows("a list of more than 12"); return s; }
      if (s.v in heap) { foreach (o in sorted(keys(heap[s.v]))) { if (o >= s.o && !((o - s.o) / n in js)) { js += (sizeof(js), (o - s.o) / n); } } }
      while (j in js) { j = j + 1; }
      js += (sizeof(js), j);
    }
    o = 0;
    while (o < sizeof(js)) { if (may(i, num(js[o]))) { o = o + 1; } else { js -= (o); } }
    if (sizeof(js) == 0) { return outer(); } // past the end
    asked(i); forgot(i);
    ways1 = ways1 + 1;
    j = choose(js);
    if (i.v > 0 && i.o == 0 && i.k != 5) { decide(i, num(j)); } else { rests(); }
    return add(s, j * n);
  }
  // may: as far as is known, the unknown a may be b
  fun may(a: tVal, b: tVal): bool {
    if (a.k == 5) { return b.v >= a.v; }
    if (a.k == 2) { b.v = b.v - a.o; }
    return !isNot(a, b) && !(b.k == 0 && a.v in facts && ((facts[a.v].low && b.v < facts[a.v].lo) || (facts[a.v].high && b.v > facts[a.v].hi)));
  }
  // joined is append; keep: the elements are followed, not only how many
  fun joined(a: tVal, b: tVal, n: int, keep: bool): tVal {
    var t: tVal; var i: int; var x: tVal; var y: tVal;
    a = solid(a); b = solid(b);
    if (a.k > 1) { return made(a); }
    if (b.k > 1) { return made(b); }
    x = len(a); y = len(b);
    if (keep && y == num(0)) { return a; }
    if (!keep || n == 0) { x = bin(1, x, y); if (x.k == 0 && x.v > 2) { x = (k = 5, v = 2, o = 0); } return list(num(0), x); }
    if (x.k != 0 || y.k != 0) { return many(a, b, x, y); }
    if (x.v + y.v > 12) { limit("a list of more than 12"); return a; }
    t = obj();
    while (i < x.v * n) { sto(add(t, i), ld(add(ld(a), i))); i = i + 1; }
    i = 0;
    while (i < y.v * n) { sto(add(t, x.v * n + i), ld(add(ld(b), i))); i = i + 1; }
    return list(t, num(x.v + y.v));
  }
  // grown is joined where it can be told whether the old list's memory is used: it is if there is room. Part 2 of a list is its
  // cap, if that is known not to be its length; part 3 whether it may have more, as what append made may
  fun grown(a: tVal, b: tVal, n: int): tVal {
    var x: tVal; var y: tVal; var c: tVal; var t: tVal; var i: int; var more: bool;
    a = solid(a); b = solid(b); x = len(a); y = len(b);
    if (x.k != 0 || y.k != 0 || x.v + y.v > 12 || y.v == 0) { return joined(a, b, n, true); }
    if (a.k == 1) { c = ld(add(a, 2)); more = ld(add(a, 3)) == num(1); }
    if (x.v + y.v <= c.v || (more && $)) {
      if (x.v + y.v > c.v) { rests(); }
      while (i < y.v * n) { sto(add(ld(a), x.v * n + i), ld(add(ld(b), i))); i = i + 1; }
      t = roomy(list(ld(a), num(x.v + y.v)), c);
    } else { t = joined(a, b, n, true); more = true; }
    if (more) { sto(add(t, 3), num(1)); }
    return t;
  }
  fun roomy(t: tVal, c: tVal): tVal {
    if (t.k == 1 && c.k != 0) { sto(add(t, 3), num(1)); } else if (t.k == 1 && len(t).k == 0 && c.v > len(t).v) { sto(add(t, 2), c); }
    return t;
  }
  fun cut(t: tVal, s: tVal, lo: tVal, most1: tVal): tVal { // t is s from lo on
    s = solid(s);
    if (t.k != 1 || s.k != 1) { return t; }
    if (most1 == num(-1)) {
      if (ld(add(s, 3)) != num(0)) { sto(add(t, 3), num(1)); }
      most1 = ld(add(s, 2)); if (most1 == num(0)) { most1 = len(s); }
    }
    if (most1.k == 0 && lo.k == 0) { most1.v = most1.v - lo.v; }
    return roomy(t, most1);
  }
  fun many(a: tVal, b: tVal, x: tVal, y: tVal): tVal { // one list has a length from outside
    forgot(x); forgot(y);
    if (x == num(0)) { return b; }
    if (y == num(0)) { return a; }
    if (x.k == 2 && y.k == 0 && open1(ld(a).v) || y.k == 2 && open1(ld(b).v) && x.k == 0) { limit("a list from outside made longer"); return a; }
    lost("what a list holds");
    return a;
  }
  fun part(s: tVal, lo: tVal, hi: tVal, open: bool, n: int): tVal {
    s = solid(s);
    if (s.k == 0) { return s; }
    if (s.k != 1) { return made(s); }
    if (open) { hi = len(s); }
    if (lo.k == 0 && lo.v == 0) { return list(ld(s), hi); }
    if (lo.k != 0) { return made(lo); }
    return list(add(ld(s), lo.v * n), bin(2, hi, lo));
  }
  // copied is copy
  fun copied(a: tVal, b: tVal, n: int): tVal {
    var x: tVal; var y: tVal; var i: int;
    a = solid(a); b = solid(b); x = len(a); y = len(b);
    if (x.k != 0 || y.k != 0) {
      if (n > 0) { forgot(x); forgot(y); lost("what copy copies"); }
      if (x.k == 4) { return made(x); }
      if (y.k == 4) { return made(y); }
      return outer();
    }
    if (y.v < x.v) { x = y; }
    while (i < x.v * n) { sto(add(ld(a), i), ld(add(ld(b), i))); i = i + 1; }
    return x;
  }

  // a map is an object with what is under each key; one that was in an interface has its type in o, times 1000000
  fun dict(): tVal { var t: tVal; t = obj(); maps[t.v] = default(map[tVal, tVal]); return t; }
  // which is the key of m that key stands for: a string from outside is one of those about or a new one, a struct of n parts one
  // that is equal
  fun which(m: tVal, key: tVal, n: int): tVal {
    var ks: seq[tVal]; var x: tVal; var i: int; var t: int;
    if (key.k == 1 && isBox(key)) { t = typeOf(key); n = parts(t); t = t * 1000000; key = ld(key); }
    if (n < 0) { key = lacks(n); }
    if (n > 0 && key.k < 3) {
      key = out(key, n);
      if (key.k == 2) { key = solid(some()); } else if (key.k == 0) { key = obj(); }
      if (m.k == 1 && m.v in maps) { foreach (x in inOrder(keys(maps[m.v]))) { if (x.k == 1 && x.o == t && equal((k = 1, v = x.v, o = 0), key, n) == num(1)) { return x; } } }
      key.o = t;
      return key;
    }
    if (key.k == 0 || key.k == 1 || key.k == 3 || key.k == 6) { key.o = key.o + t; return key; }
    if (key.k != 2) { forgot(key); rests(); if (key.k != 4 || key.v == 0) { key = some(); } } else if (key.o != 0) { key = derived(key); if (key.k != 2 || key.v == 0) { rests(); key = some(); } }
    if (m.k == 1 && m.v in maps) { foreach (x in keys(maps[m.v])) { if ((x.k == 0 || x.k == 6 && x.v < 3000000) && x.o == t && !isNot(key, (k = x.k, v = x.v, o = 0))) { ks += (sizeof(ks), x); } } }
    while (i <= names) { ks += (sizeof(ks), (k = 6, v = 3000000 + i, o = t)); i = i + 1; }
    ways1 = ways1 + 1;
    x = choose(ks);
    if (x.k == 6 && x.v == 3000000 + names) { if (names >= 2) { limit("more than 2 keys from outside at once"); } names = names + 1; }
    decide(key, (k = x.k, v = x.v, o = 0));
    return x;
  }
  fun lacks(n: int): tVal { if (n == -1000000) { return dunno(); } return gone(-n); } // what comparing structs would say, that aren't whole in the model
  fun get(m: tVal, key: tVal, n: int, d: int, ok: int) {
    m = solid(m);
    if (m.k > 1 || (m.k == 1 && !(m.v in maps))) { if (d >= 0) { set1(d, made(m)); } if (ok >= 0) { set1(ok, made(m)); } return; }
    key = which(m, key, n);
    if (over) { return; }
    if (m.k == 1) { rely(m.v, false); }
    if (m.k == 1 && key in maps[m.v]) { if (d >= 0) { set1(d, found(maps[m.v][key])); } if (ok >= 0) { set1(ok, num(1)); } }
    else { if (d >= 0) { set1(d, num(0)); } if (ok >= 0) { set1(ok, num(0)); } }
  }
  fun put(m: tVal, key: tVal, n: int, v: tVal) {
    m = solid(m);
    if (m.k == 0) { crash("write to a nil map"); return; }
    if (m.k != 1 || !(m.v in maps)) { return; }
    key = which(m, key, n);
    if (over) { return; }
    if (key.k == 1 && !(key in maps[m.v]) && sizeof(maps[m.v]) >= 6) { grows("more than 6 entries in a map at once"); return; }
    touch(m.v); if (m.v in shared && (isRef(v) || isRef(key))) { leaked = true; }
    maps[m.v][key] = v;
  }
  fun del(m: tVal, key: tVal, n: int) {
    m = solid(m);
    if (m.k != 1 || !(m.v in maps)) { return; }
    key = which(m, key, n);
    if (over) { return; }
    touch(m.v);
    if (key in maps[m.v]) { maps[m.v] -= (key); }
  }
  fun empty(m: tVal) { m = solid(m); if (m.k == 1 && m.v in maps) { touch(m.v); maps[m.v] = default(map[tVal, tVal]); } }
  fun size(m: tVal): tVal { m = solid(m); if (m.k == 0) { return m; } if (m.k == 1 && m.v in maps) { return num(sizeof(maps[m.v])); } return made(m); }
  fun iter(m: tVal): tVal { var t: tVal; var s: tVal; m = solid(m); t = obj(); s = dict(); sto(t, m); sto(add(t, 1), s); return t; }
  fun letters(s: tVal): tVal { if (s == num(0)) { return s; } if (s.k == 2) { return over(0); } return made((k = 4, v = 0, o = s.o)); } // how many there are in s
  fun runes(n: tVal): tVal { var t: tVal; t = obj(); sto(t, n); return t; }
  fun nextRune(it: tVal, ok: int, d1: int, d2: int) {
    var n: tVal; var x: tVal;
    n = ld(it);
    if (n.k == 0 || n.k == 5) { x = dunno(); set1(ok, bool1(n.v > 0)); if (n.k == 0) { sto(it, num(n.v - 1)); } } else { x = made(n); set1(ok, x); }
    if (d1 >= 0) { set1(d1, x); }
    if (d2 >= 0) { set1(d2, x); }
  }
  // nextOf takes any key it hasn't been at: Go's order is random
  fun nextOf(it: tVal, ok: int, d1: int, d2: int) {
    var m: tVal; var x: tVal; var s: tVal; var ks: seq[tVal];
    m = ld(it); s = ld(add(it, 1));
    if (m.k > 1 || (m.k == 1 && !(m.v in maps))) {
      set1(ok, made(m));
      if (d1 >= 0) { set1(d1, made(m)); }
      if (d2 >= 0) { set1(d2, made(m)); }
      return;
    }
    if (m.k == 1) { foreach (x in keys(maps[m.v])) { if (!(x in maps[s.v])) { ks += (sizeof(ks), x); } } }
    if (sizeof(ks) == 0) { set1(ok, num(0)); return; }
    ways1 = ways1 + 1;
    x = choose(ks);
    set1(ok, num(1));
    maps[s.v][x] = num(0);
    if (d2 >= 0) { set1(d2, found(maps[m.v][x])); }
    if (d1 >= 0) { if (x.o >= 1000000) { x = box((k = x.k, v = x.v, o = x.o - x.o / 1000000 * 1000000), x.o / 1000000); } set1(d1, x); }
  }

  // ---- values ----
  fun eq(a: tVal, b: tVal): tVal {
    var t: tVal; var n: int;
    if (a.k == 1 && b.k == 1 && isBox(a) && isBox(b)) {
      if (ld(add(a, 1)) != ld(add(b, 1))) { return num(0); }
      n = parts(typeOf(a));
      if (n < 0) { return lacks(n); }
      if (n > 0) { return equal(ld(a), ld(b), n); }
      return eq(ld(a), ld(b));
    }
    if (a == b && a.k != 5 && (a.k != 2 && a.k != 4 || a.v != 0)) { return num(1); }
    if (b.k == 2 || b.k == 4) { t = a; a = b; b = t; }
    if (a.k == 2 && b.k == 2 && a.v == b.v && a.v > 0) { return num(0); }
    if (a.k == 2 && a.o != 0) { if (b.k != 0) { return derived(a); } b.v = b.v - a.o; a.o = 0; }
    if (a.k == 2 || a.k == 4) {
      if (a.v == 0 || b.k == 2 || b.k == 4 || b.k == 5) { if (b.k == 4) { return vague(b); } if (a.k == 4) { return vague(a); } return outer(); }
      if (!may(a, b)) { return num(0); }
      if (b.k == 1 && isNot(a, num(-1))) { return num(0); }
      if (either(a)) { decide(a, b); return num(1); }
      if (!(a.v in facts)) { facts[a.v] = default(tFact); }
      if (facts[a.v].low && facts[a.v].lo == b.v && b.k == 0) { bounds(a, facts[a.v].lo + 1, true); }
      else { facts[a.v].not += (sizeof(facts[a.v].not), b); }
      return num(0);
    }
    if (b.k == 5) { t = a; a = b; b = t; }
    if (a.k == 5) { if (b.k == 0 && b.v < a.v) { return num(0); } return least(a, b); }
    if ((a.k == 0 || a.k == 6) && (b.k == 0 || b.k == 6) && (a.k == 6 && a.v >= 3000000) != (b.k == 6 && b.v >= 3000000)) { return dunno(); }
    return num(0);
  }
  // big: how large it is among those the program names is all that is known of it
  fun big(a: tVal): bool { return a.k == 0 && (a.v >= 1000000 || a.v <= -1000000); }
  fun not(a: tVal): tVal {
    if (a.k == 0) { return bool1(a.v == 0); }
    if ((a.k == 2 || a.k == 4) && a.v > 0) { return bool1(!trial(a)); }
    return a;
  }
  fun isBox(a: tVal): bool { return a.v in heap && 1 in heap[a.v] && heap[a.v][1].k == 3 && heap[a.v][1].v < 0; } // its type
  fun box(v: tVal, t: int): tVal { var b: tVal; b = obj(); heap[b.v] = default(map[int, tVal]); if (v != default(tVal)) { heap[b.v][0] = v; } heap[b.v][1] = (k = 3, v = -t, o = 0); return b; }
  fun typeOf(b: tVal): int { if (b.k == 1 && isBox(b)) { return -heap[b.v][1].v; } return 0; }
  fun small(n: int): tVal { if (n > most()) { return (k = 5, v = most() + 1, o = 0); } if (n < -most()) { return dunno(); } return num(n); }
  // sized is v as a number of a type from low on, that has bits of them: it goes round to the other end
  fun sized(v: tVal, bits: int, unsigned: bool): tVal {
    var m: int;
    if (v.k == 5 && (bits < 32 || !unsigned)) { return dunno(); }
    if (v.k != 0) { return v; }
    if (bits < 32) {
      if (big(v)) { return dunno(); }
      m = 1;
      while (bits > 0) { m = m * 2; bits = bits - 1; }
      v.v = v.v - v.v / m * m;
      if (v.v < 0) { v.v = v.v + m; }
      if (!unsigned && v.v >= m / 2) { v.v = v.v - m; }
      return v;
    }
    if (v.v < 0 && unsigned) { return (k = 5, v = most() + 1, o = 0); }
    return v;
  }
  fun bin(op: int, a: tVal, b: tVal): tVal { // 1 + 2 - 3 * 4 < 5 <= 6 % 7 / 8 >> 9 <<
    if (a.k == 4) { return vague(a); }
    if (b.k == 4) { return vague(b); }
    if (a.k == 2 || b.k == 2) {
      if (op == 4) { return less(a, b, 0); }
      if (op == 5) { return less(a, b, 1); }
      if (op == 1 && a.k == 2 && b.k == 0) { return plus(a, b.v); }
      if (op == 1 && b.k == 2 && a.k == 0) { return plus(b, a.v); }
      if (op == 2 && a.k == 2 && b.k == 0) { return plus(a, -b.v); }
      if (op == 2 && a.k == 2 && b.k == 2 && a.v == b.v && a.v > 0) { return num(a.o - b.o); }
      return mixed(a, b);
    }
    if (a.k == 5 || b.k == 5) {
      if (op == 1 && (a.k == 5 && (b.k == 5 || b.v >= 0) || b.k == 5 && a.v >= 0)) { if (a.k == 5) { return a; } return b; }
      if ((op == 4 || op == 5) && a.k == 5 && b.k == 0 && b.v < a.v) { return num(0); }
      if ((op == 4 || op == 5) && b.k == 5 && a.k == 0 && a.v < b.v) { return num(1); }
      return least(a, b);
    }
    if (a.k != 0 || b.k != 0) {
      if (a.k == 6 && a.v >= 3000000 || b.k == 6 && b.v >= 3000000) { return outer(); }
      if ((op == 4 || op == 5) && (a.k == 0 || a.k == 6) && (b.k == 0 || b.k == 6) && a.v <= texts() && b.v <= texts()) { return bool1(a.v < b.v || op == 5 && a.v == b.v); }
      return dunno();
    }
    if (op != 4 && op != 5 && (big(a) || big(b))) {
      if (a.v == 0 && op == 1) { return b; }
      if (b.v == 0 && (op == 1 || op == 2)) { return a; }
      if (op == 1 && a.v > 0 && b.v > 0 || op == 3 && (a.v > 0) == (b.v > 0) && a.v != 0 && b.v != 0) { return (k = 5, v = most() + 1, o = 0); }
      if (op == 3 && (a.v == 0 || b.v == 0)) { return num(0); }
      return dunno();
    }
    if (op == 1) { return small(a.v + b.v); }
    if (op == 2) { return small(a.v - b.v); }
    if (op == 3) { return small(a.v * b.v); }
    if (op == 4) { return bool1(a.v < b.v); }
    if (op == 5) { return bool1(a.v <= b.v); }
    if (op == 6 && b.v != 0) { return num(a.v - a.v / b.v * b.v); }
    if (op == 7 && b.v != 0) { return num(a.v / b.v); }
    if (op == 8 && a.v >= 0) { while (b.v > 0 && a.v > 0) { a.v = a.v / 2; b.v = b.v - 1; } return a; }
    if (op == 9 && a.v >= 0) { while (b.v > 0 && a.v <= most()) { a.v = a.v * 2; b.v = b.v - 1; } return small(a.v); }
    return dunno();
  }
  // least is what is made of a and b, one of them a k 5
  fun least(a: tVal, b: tVal): tVal { if (a.k != 5) { a = b; } if (a.o > 0) { print format("reads {0}", a.o); } return (k = 4, v = 0, o = a.o); }
  fun mixed(a: tVal, b: tVal): tVal { // computed from both
    if (a.k == 4) { return vague(a); }
    if (b.k == 4) { return vague(b); }
    if (a.k != 2) { return derived(b); }
    if (b.k == 2 && a.v != b.v) { a = derived(a); if (a.k == 4) { return a; } return derived(b); }
    return derived(a);
  }
  fun ours(b: tVal): tVal { if (b.k == 4 || (b.k == 1 && isBox(b))) { return b; } return num(0); } // one from outside holds none of lib's types
  fun inside(b: tVal): tVal { b = found(b); if (b.k == 1 && isBox(b)) { return ld(b); } if (b.k == 4) { return made(b); } return outer(); } // what an interface holds
  // asserted is v.(T): fits: v is known to be one; inner: what is in it is wanted; ok: a register, or -2 if it panics when not
  fun asserted(v: tVal, fits: bool, inner: bool, d: int, ok: int) {
    var x: tVal;
    x = v;
    if (v.k == 2 || v.k == 4 || (v.k == 1 && !isBox(v))) { fits = true; if (ok != -2) { fits = either(v); } if (inner) { x = made(v); } }
    else if (fits && inner) { x = found(ld(v)); }
    if (fits) { if (d >= 0) { set1(d, x); } if (ok >= 0) { set1(ok, num(1)); } return; }
    if (ok == -2) { crash("a type assertion that fails"); return; }
    if (d >= 0) { set1(d, num(0)); }
    if (ok >= 0) { set1(ok, num(0)); }
  }
  // less is whether a < b + d, one of them from outside: what comes out holds from then on
  fun less(a: tVal, b: tVal, d: int): tVal {
    var f: tFact;
    if (a.k == 2 && b.k == 2 && a.v == b.v && a.v > 0) { return bool1(a.o < b.o + d); }
    if (a.k == 2 && b.k == 2) { return mixed(a, b); }
    if ((a.k == 2 && a.v == 0) || (b.k == 2 && b.v == 0) || a.k == 6 || b.k == 6 || big(a) || big(b)) { return outer(); }
    if (a.k == 5 || b.k == 5) { forgot(least(a, b)); return bool1(coin()); }
    asked(a); asked(b);
    if (a.k == 2) {
      d = b.v + d - a.o;
      if (a.v in facts) { f = facts[a.v]; }
      if (f.high && f.hi < d) { return num(1); }
      if (f.low && f.lo >= d) { return num(0); }
      if (coin()) { bounds(a, d - 1, false); return num(1); }
      bounds(a, d, true);
      return num(0);
    }
    d = a.v - d - b.o;
    if (b.v in facts) { f = facts[b.v]; }
    if (f.low && f.lo > d) { return num(1); }
    if (f.high && f.hi <= d) { return num(0); }
    if (coin()) { bounds(b, d + 1, true); return num(1); }
    bounds(b, d, false);
    return num(0);
  }
  fun bounds(a: tVal, n: int, low1: bool) {
    if (!(a.v in facts)) { facts[a.v] = default(tFact); }
    if (low1) { facts[a.v].low = true; facts[a.v].lo = n; } else { facts[a.v].high = true; facts[a.v].hi = n; }
    if (facts[a.v].low && facts[a.v].high && facts[a.v].lo == facts[a.v].hi) { decide(a, num(facts[a.v].lo)); }
  }
  // trial is which way a branch goes
  fun trial(v: tVal): bool {
    if (v.k == 0) { return v.v != 0; }
    if (v.k == 2) { moved = true; asked(v); if (coin()) { decide(v, num(1)); return true; } decide(v, num(0)); return false; }
    if (v.k == 4) { if (either(v)) { decide(v, num(1)); return true; } decide(v, num(0)); return false; }
    return true;
  }
  // fails: the outside fails, or brings nothing; asked for ever at one place it may do so each time. so: that keeps a loop from looking whether to stop
  fun fails(so: bool): bool { if (!so || sure || !firmly()) { return false; } rests(); return true; }
  // failure is what comes of it at g, the same each time: an error, or else what one is asked
  fun failure(g: int, err: bool): tVal {
    if (!(0 - g in heap)) {
      heap[0 - g] = default(map[int, tVal]); heap[0 - g][0] = num(1);
      if (err) { heap[0 - g][1] = thing(); } else { heap[0 - g][1] = some(); }
    }
    return ld((k = 1, v = 0 - g, o = 1));
  }
  // ends is trial for what leaves a loop, known by at, that ends some time; way: when it does
  fun ends(v: tVal, way: bool, at: int): bool {
    var b: bool;
    if (v.k != 4) { return trial(v); }
    moved = true; ways1 = ways1 + 1;
    forgot(v);
    b = quits(at, false) == way;
    if (b) { decide(v, num(1)); } else { decide(v, num(0)); }
    return b;
  }
  // quits: whether the loop at is left now; it is some time, unless it is begun again for ever: then must says that it was
  fun quits(at: int, must: bool): bool {
    var c: seq[tCoin]; var d: seq[tCoin]; var x: tCoin;
    if (sizeof(st) > 0) { x.from = st[sizeof(st) - 1].pc; }
    x.at = at; x.up = true; c += (0, x); d += (0, x);
    x.up = false;
    if (!must) { c += (1, x); }
    x = choose(c, d);
    return x.up;
  }
  // stays is trial for what leaves a loop and is the same each round
  fun stays(v: tVal): bool { var b: bool; firm = true; b = trial(v); firm = false; return b; }
  // round goes round a loop once more: at a wait of its own if it could do so for ever without one.
  fun round(head: int, at1: int, level: int, ends: bool) { // ends: it goes round only so many times
    var k: int; var x: int;
    fr.pc = head;
    if (ends) { return; }
    k = sizeof(st) * 10 + level;
    foreach (x in keys(turns)) { if (x > k) { turns -= (x); } }
    if (moved && k in turns && turns[k] == head) { fr.pc = at1; }
    turns[k] = head;
  }
  // wide: how large v, a loop's variable, is matters no more once it is past t and the numbers a and b, all it is compared
  // with; other: it is used elsewhere too; rough: the forgotten data that says it, once it went round twice
  fun wide(v: tVal, t: int, other: bool, a: tVal, b: tVal, rough: int): tVal {
    if ((v.k != 0 && v.k != 5) || v.v >= 1000) { return v; }
    if (other && a.k == 0 && b.k == 0) { t = most(); }
    if ((a.k == 0 || a.k == 5) && a.v > t) { t = a.v; }
    if ((b.k == 0 || b.k == 5) && b.v > t) { t = b.v; }
    if (rough > 0 && t > 3 && v.v > 1) { return (k = 5, v = 2, o = rough); }
    if (v.v <= t) { return v; }
    return (k = 5, v = t + 1, o = 0);
  }

  // ---- calls ----
  fun call(f: tVal, d: int, n: int, pc: int, own: bool) {
    var a: seq[tVal]; var i: int; var id: int; var most1: int;
    fr.pc = pc;
    a = args; args = default(seq[tVal]);
    f = found(f);
    if (f.k == 0) { crash("call of a nil function"); return; }
    if (f.k == 1) { // a closure: what it captured comes after the parameters
      id = ld(f).v;
      most1 = captured(id);
      if (most1 == 0) { a += (0, ld(add(f, 1))); }
      while (i < most1) { a += (sizeof(a), ld(add(f, i + 1))); i = i + 1; }
      f = ld(f);
    }
    if (f.k != 3) {
      forgot(f);
      if (f.k == 4) { lost("which function is called"); return; }
      while (d >= 0 && i < n) { set1(d + i, some()); i = i + 1; } hard = false; // one from outside returns
      return;
    }
    keep();
    st += (sizeof(st), fr);
    fr = frame(f.v, a, d, n, own); fr.hard = hard; hard = false;
    //DEBUG print format("CALL {0} {1}", fr.pc, a);
    if (sizeof(st) > 40) { lost("a call within itself, too deep"); }
  }
  // aim is where goroutines are started of which one is followed, to find out if it may never end when those left out at the
  // sites hangs may not: see circle.go. -3: none; -4: what others can tell of any then is asked.
  fun aim(): int { return -3; }
  fun hangs(s: int): bool { return false; }
  // spawn starts a goroutine. One whose doings no other can tell but by its end may be left out: then it ended at once.
  // It is followed in other runs, one such at a time, and those find out if others can tell after all (touch).
  fun bound(f: int, v: tVal): tVal { var t: tVal; t = obj(); sto(t, (k = 3, v = f, o = 0)); sto(add(t, 1), v); sto(add(t, 2), num(-1)); return t; } // a method with what it is of
  fun spawn(s: int, f: tVal) {
    var was: seq[tFrame]; var top1: tFrame; var none: seq[tFrame]; var g: tGo; var h: tGo; var i: int; var some1: bool;
    if (lv == 0 && only() == -2 && apart(s)) { announce eLeft, s; }
    was = st; top1 = fr; st = none;
    call(f, -1, 0, top1.pc, false);
    if (sizeof(st) == 0) { if (fr.pc == 1) { st = was; return; } st = was; fr = top1; return; }
    leaked = true;
    g = (st = none, pan = 0, why = "", thrown = default(tVal), lv = lv, site = site, last = last, turns = default(map[int, int]), cut = cut || cuts(s));
    if (apart(s)) {
      while (i < sizeof(gs)) { if (gs[i].lv > lv && sizeof(gs[i].st) > 0) { some1 = true; } i = i + 1; }
      foreach (g in fresh) { if (g.lv > lv) { some1 = true; } }
      g = (st = none, pan = 0, why = "", thrown = default(tVal), lv = lv + 1, site = s, last = false, turns = default(map[int, int]), cut = cut || cuts(s));
      if (lv == 0 && !expected(s)) { lost("a goroutine started where none was expected"); return; }
      if (some1 || (lv == 0 && only() != -1 && only() != s) || (!(lv == 0 && once()) && (aim() == only() && lv > 0 || $))) {
        foreach (i in keys(fr.r)) { mark(refs(fr.r[i]), lv * 1000 + s); }
        foreach (i in globals(s)) { mark(-i, lv * 1000 + s); }
        if (skeleton(fr.fn) > 0 && !(hangs(s) && $)) {
          fr.pc = skeleton(fr.fn);
          st = none; i = pan; pan = 0;
          skim = true; ending = s + 1; run(); skim = false; ending = 0;
          pan = i;
        }
        st = was; fr = top1;
        return;
      }
    }
    if (g.lv > 8) { limit("goroutines that start one another more than 8 deep"); return; } // see low
    if (g.lv > 0 && once()) { alone = true; }
    if (s == aim()) { aimed = true; announce eAim; }
    if (repeats(s)) {
      i = 0;
      foreach (h in gs) { if (sizeof(h.st) > 0 && h.st[0].fn == fr.fn) { i = i + 1; } }
      foreach (h in fresh) { if (h.st[0].fn == fr.fn) { i = i + 1; } }
      if (i >= atOnce()) { limit("more goroutines of one kind at once"); return; }
    }
    g.st += (0, fr);
    fresh += (sizeof(fresh), g);
    st = was; fr = top1;
    if (sizeof(gs) + sizeof(fresh) > 16) { grows("more than 16 goroutines at once"); }
  }
  // handed: a library has f now, a function with n parameters. It may call it before it returns, and after.
  // given is what the library got last at one of cells, or the method f of it
  fun given(f: int): tVal {
    var v: tVal;
    v = (k = 1, v = -choose(cells), o = 0); cells = default(seq[int]);
    if (ld(v).k == 0 && ld(v).v == 0) { return num(0); }
    v = ld(add(v, 1));
    if (f > 0) { return bound(f, v); }
    return v;
  }
  fun codeOf(f: tVal): int { if (f.k == 1) { f = ld(f); } return f.v; }
  // again is a later call of what has f: it may call f, but not from f
  fun again(f: tVal, n: int) {
    var x: tFrame;
    if (over || f.k == 0) { return; }
    foreach (x in st) { if (x.fn == -2 && codeOf(x.r[0]) == codeOf(f)) { return; } }
    rests();
    if (over) { return; }
    if ($) { args += (0, f); args += (1, num(n)); call((k = 3, v = -2, o = 0), -1, 0, fr.pc, false); }
  }
  fun handed(f: tVal, n: int, s: int) {
    if (over || f.k == 0) { return; }
    rests();
    if (over) { return; }
    args += (0, f); args += (1, num(n));
    if ($) { call((k = 3, v = -2, o = 0), -1, 0, fr.pc, false); return; }
    spawn(s, (k = 3, v = -2, o = 0));
  }
  fun outers(n: int) { var i: int; while (i < n) { arg(some()); i = i + 1; } }
  fun lives(f: tFrame): seq[int] {
    if (f.pc == entryOf(f.fn)) { return keys(f.r); }
    if (f.pc == 1 && recovers(f.fn) > 0) { return live(recovers(f.fn)); }
    return live(f.pc);
  }
  fun keep() { // the registers something still reads
    var i: int; var r2: map[int, tVal];
    foreach (i in lives(fr)) { if (i in fr.r) { r2[i] = fr.r[i]; } }
    fr.r = r2;
  }
  fun ret(vs: seq[tVal]) {
    var d: int; var i: int; var own: bool;
    d = fr.d; own = fr.own;
    args = default(seq[tVal]);
    if (sizeof(st) == 0) { fr.pc = 0; return; }
    fr = st[sizeof(st) - 1];
    st -= (sizeof(st) - 1);
    if (!own && d >= 0) { while (i < sizeof(vs)) { set1(d + i, vs[i]); i = i + 1; } }
  }
  fun later(f: tVal) {
    if (sizeof(fr.df) > 16) { grows("more than 16 calls deferred"); }
    fr.df += (sizeof(fr.df), (f = f, args = args)); args = default(seq[tVal]); }
  fun laterIn(of: tVal, f: tVal) { // of: how deep in the stack the function is
    var g: tFrame;
    if (of.k != 0 || of.v < 1 || of.v > sizeof(st)) { if (of.k == 0 && of.v == sizeof(st) + 1) { later(f); } else { lost("whose end a deferred call waits for"); } return; }
    g = fr; fr = st[of.v - 1];
    later(f);
    st[of.v - 1] = fr; fr = g;
  }
  // undo runs what was deferred, the last first, then goes on at pc.
  fun undo(self: int, pc: int) {
    var x: tDefer;
    if (sizeof(fr.df) == 0) { fr.pc = pc; return; }
    if (sizeof(st) == 0 && sizeof(fr.df) <= lead(fr.fn)) { last = true; }
    x = fr.df[sizeof(fr.df) - 1];
    fr.df -= (sizeof(fr.df) - 1);
    args = x.args;
    call(x.f, -1, 0, self, true);
  }
  fun crash(what: string) {
    if (skim) { print format("relies on {0}", ending - 1); rests(); if (over) { return; } } // it may never come to its end
    print format("panics at {0}: {1}", fr.pc, what); pan = 1; thrown = default(tVal); fr.pc = 1; why = what;
  }
  fun fatal(what: string) { // nothing recovers from it, and nothing deferred runs
    crash(what);
    if (!over) { dies(format("fatal error: {0}", what)); }
  }
  fun dies(how: string) { if (begun) { fail(how); } else { exits(); } fr.pc = 0; }
  fun panics(v: tVal, says: string) { crash(says); thrown = v; }
  fun goexit() { pan = 2; fr.pc = 1; }
  // unwind is step 1 of every function.
  fun unwind() {
    if (sizeof(fr.df) > 0) { undo(1, 1); return; }
    if (pan == 0) { if (recovers(fr.fn) > 0) { fr.pc = recovers(fr.fn); } else { ret(default(seq[tVal])); } return; }
    if (sizeof(st) == 0) {
      if (pan == 1) { dies(format("panic: {0}", why)); }
      fr.pc = 0;
      return;
    }
    fr = st[sizeof(st) - 1];
    st -= (sizeof(st) - 1);
    fr.pc = 1;
  }
  fun caught(whole: bool): tVal { // whole: the program asks what it was
    var v: tVal;
    if (pan != 1 || !fr.own) { return num(0); }
    pan = 0; why = ""; v = thrown; thrown = default(tVal);
    if (!whole) { return num(1); }
    if (v == num(0)) { v = thing(); } // an error of Go's own
    return v;
  }

  // ---- channels ----
  // rough: a large buffer holds none or some; how many is forgotten data
  fun mk(cap: tVal, kept: bool, rough: int): tVal {
    var c: tVal; var n: int;
    c = obj();
    if (cap.k == 0) { n = cap.v; } else if (cap.k == 5) { n = cap.v; } else { forgot(cap); if (cap.k == 2 && !may(cap, num(0)) || $) { n = 1000; } }
    if (n > 16) { if (kept) { n = 999; } else { n = 1000; } } // 999: more than the model holds
    chans[c.v] = (cap = n, buf = default(seq[tVal]), some = 0, full = false, closed = 0, late = false, soft = 0, tick = 0, up = 0, rough = 0, by = 0);
    if (n == 1000) { chans[c.v].rough = rough; }
    return c;
  }
  fun count(id: int) { if (chans[id].rough > 0) { print format("reads {0}", chans[id].rough); print format("rests on {0}", chans[id].rough); } rests(); }
  fun shut(c: tVal) {
    if (c.k == 0) { crash("close of nil channel"); return; }
    forgot(c);
    if (c.k != 1) { lost("which channel is closed"); return; }
    touch(c.v);
    if (chans[c.v].closed > 0) { rely(c.v, false); if (!over) { crash("close of closed channel"); } return; }
    chans[c.v].closed = 1; chans[c.v].by = ending;
  }
  fun armed(c: tVal): tVal { if (c.k != 1) { return outer(); } return bool1(chans[c.v].tick > 0); }
  fun arm(c: tVal, how: tVal) { if (c.k == 1) { if (chans[c.v].tick != how.v) { touch(c.v); } chans[c.v].tick = how.v; } }

  // A context's channel is closed when one it is under is. ender is the nearest that is; until its canceller has told all (late),
  // a look may miss it. lax() > 0: when that is is forgotten data, and a look may miss it any time (soft).
  fun under(c: tVal): tVal {
    var t: tVal;
    t = mk(num(0), false, 0);
    if (c.k == 2) { chans[t.v].tick = 5; }
    if (c.k == 1) { if (chans[c.v].closed > 0) { chans[t.v].closed = chans[c.v].closed; chans[t.v].soft = chans[c.v].soft; } else { chans[t.v].up = c.v; } }
    return t;
  }
  fun ender(id: int): int { while (id != 0) { if (chans[id].closed > 0) { return id; } id = chans[id].up; } return 0; }
  fun surely(id: int): bool { var e: int; e = ender(id); if (lax() > 0) { return e == id && e != 0 && chans[e].soft == 0; } return e == id && e != 0 || (e != 0 && !chans[e].late); }
  // ticks is the nearest a clock may still end (3), the stop signal does (4), or what is outside does (5)
  fun ticks(id: int, how: int): int { while (id != 0) { if (chans[id].tick == how) { return id; } id = chans[id].up; } return 0; }
  fun due(id: int): int { var e: int; e = ticks(id, 3); if (e == 0) { e = ticks(id, 5); } return e; } // by itself, as far as the program can tell
  fun tell(id: int, e: int) { // the one waiting on id knows that e ended: so did those between
    var how: int; how = chans[e].closed;
    if (lax() > 0) { chans[id].closed = how; chans[id].soft = 0; return; }
    while (id != e) { chans[id].closed = how; chans[id].late = true; id = chans[id].up; }
  }
  fun cancel(c: tVal): tVal {
    var id: int; var x: int; var y: int;
    if (c.k != 1) { return num(0); }
    if (surely(c.v)) { return num(0); }
    touch(c.v);
    if (lax() > 0 && ender(c.v) != 0) { tell(c.v, ender(c.v)); if (chans[c.v].closed == 2 && coin()) { missed1(); chans[c.v].closed = 1; } return num(0); }
    if (ender(c.v) != 0 && $) { tell(c.v, ender(c.v)); } else { chans[c.v].closed = 1; chans[c.v].by = ending; }
    if (lax() > 0) { return num(0); }
    foreach (x in keys(chans)) {
      y = chans[x].up;
      while (y != 0 && y != c.v) { y = chans[y].up; }
      if (y == c.v && chans[x].closed == 0) { id = x; }
    }
    if (id != 0) { chans[c.v].late = true; return num(1); }
    return num(0);
  }
  fun missed1() { print format("rests on {0}", lax()); rests(); }
  fun settled(c: tVal) { if (c.k == 1) { chans[c.v].late = false; } }
  fun ended(c: tVal): tVal {
    var e: int;
    if (c.k == 0) { return num(0); }
    if (c.k != 1) { if (coin()) { return num(1); } return num(0); }
    rely(c.v, false); peek(c.v);
    e = ender(c.v);
    if (e == 0) { e = due(c.v); if (e != 0) { moved = true; if (coin()) { chans[e].closed = 2; chans[e].late = lax() == 0; } else { e = 0; } } }
    if (e == 0) { return num(0); }
    if (lax() > 0) {
      if (e != c.v || chans[c.v].soft > 0) {
        moved = true;
        if (coin()) { missed1(); return num(0); }
        if (coin() && (chans[c.v].soft == 2 || (e != c.v && (chans[c.v].tick > 2 || chans[c.v].up != e)))) { missed1(); touch(c.v); tell(c.v, e); chans[c.v].closed = 3 - chans[c.v].closed; }
        else { touch(c.v); tell(c.v, e); }
      }
      return num(chans[c.v].closed);
    }
    if (e != c.v) { if (chans[e].late) { moved = true; if (coin()) { return num(0); } } tell(c.v, e); }
    return num(chans[c.v].closed);
  }

  // ---- scheduling ----
  // mine: no other goroutine can come to v, nor one left out beside this one (its low is less then)
  fun mine(v: tVal): bool { return v.k == 0 || (v.k == 1 && v.v > 0 && !leaked && !(v.v in shared) && !(v.v in low && low[v.v] < lv)); }
  fun mineC(v: tVal): bool {
    if (!mine(v)) { return false; }
    if (v.k == 0) { return true; }
    while (v.v != 0) { if (!mine(v)) { return false; } if (!(v.v in chans)) { return true; } v.v = chans[v.v].up; }
    return true;
  }
  // soon is how w can go when no other goroutine can tell it does or change how it may; empty: others matter.
  fun soon(w: tWait): seq[tPick] {
    var none: seq[tPick]; var one: seq[tPick]; var c: tCase; var a: tPicks;
    if (w.k == 0 || w.k == 4 || w.k == 6 || w.k == 8) { return none; }
    if (w.k != 1) { if (quiet(w)) { one += (0, (g = 0, i = 0, how = 0)); } return one; }
    foreach (c in w.cs) { if (c.brief) { return none; } if (!mineC(c.ch) && (c.puts || c.ch.k != 1 || !surely(c.ch.v))) { return none; } }
    a = ways(w, default(seq[tWait]), -1);
    if (sizeof(a.must) == 0) { return none; }
    return a.can;
  }
  // early is soon for goroutine i, which isn't loaded
  fun early(i: int, w: tWait): seq[tPick] {
    var ps: seq[tPick];
    lv = gs[i].lv; cut = gs[i].cut;
    ps = soon(w);
    lv = 0; cut = false;
    return ps;
  }
  fun quiet(w: tWait): bool { // soon of what isn't channels
    var x: tVal;
    if (w.k == 3 || w.k == 5) { return mineC(w.a); }
    if (w.k == 2) { return mine(w.a) && ld(w.a) == num(0); }
    if (w.k == 10) { x = ld(w.a); return mine(w.a) || ((x.k == 0 || x.k == 5) && x.v > 0); }
    if (w.k == 11) { return cut || (w.a.k == 1 && !outlives(w.a)); }
    if (w.k == 7) { return w.a.k == 0 || (w.a.k == 1 && (ender(w.a.v) != 0 || ticks(w.a.v, 4) != 0 || due(w.a.v) != 0)); }
    // k 9: one it is under may end first, of which only a clock's end differs
    return mine(w.a) && (w.a.k != 1 || surely(w.a.v) || (due(chans[w.a.v].up) == 0 && ender(chans[w.a.v].up) == 0));
  }
  // ways are those w can go now, and those it must if nothing else comes
  fun ways(w: tWait, ws: seq[tWait], me: int): tPicks {
    var a: tPicks; var j: int; var c: tCase; var ch: tChan; var p: tPick; var now: bool; var id: int; var just: seq[tPick];
    while (j < sizeof(w.cs)) {
      c = w.cs[j];
      p = (g = me, i = j, how = 0);
      id = c.ch.v;
      forgot(c.ch);
      if (c.ch.k == 4) { lost("which channel this is"); return a; }
      if (c.ch.k == 2) { rests(); a.can += (sizeof(a.can), p); }
      if (c.ch.k == 1 && id in chans) {
        ch = chans[id];
        if (c.puts) {
          if (ch.closed > 0 || c.room) { a.can += (sizeof(a.can), p); a.must += (sizeof(a.must), p); now = true; }
          else if (ch.cap >= 1000) {
            if (!ch.full) {
              a.can += (sizeof(a.can), p); a.must += (sizeof(a.must), p);
              if (ch.some > 1 || (ch.some > 0 && ch.rough > 0)) { p.how = 1; a.can += (sizeof(a.can), p); } else { now = true; }
            }
          }
          else if (ch.cap == 999 && sizeof(ch.buf) == 2) { p.how = 2; a.can += (sizeof(a.can), p); a.must += (sizeof(a.must), p); now = true; }
          else if (sizeof(ch.buf) < ch.cap) { a.can += (sizeof(a.can), p); a.must += (sizeof(a.must), p); now = true; }
        } else if (sizeof(ch.buf) > 0 || ch.some > 0 || ender(id) != 0) {
          a.can += (sizeof(a.can), p); a.must += (sizeof(a.must), p);
          if (sizeof(ch.buf) > 0 || ch.some > 0 || surely(id)) { now = true; }
        }
        else if (c.brief && (ch.tick == 1 || ticks(id, 3) == id)) { a.can += (sizeof(a.can), p); just += (sizeof(just), p); }
        else if (ch.tick == 1 || ch.tick == 2 || due(id) != 0 || (ch.cap == 0 && sizeof(senders(ws, me, id)) > 0)) { a.can += (sizeof(a.can), p); a.must += (sizeof(a.must), p); }
      }
      j = j + 1;
    }
    if (!now) { foreach (p in just) { a.must += (sizeof(a.must), p); } }
    if (w.dflt && !now) {
      p = (g = me, i = -1, how = 0);
      if (lax() > 0) { foreach (c in w.cs) { if (!c.puts && c.ch.k == 1 && ender(c.ch.v) != 0) { p.how = 3; } } }
      a.can += (sizeof(a.can), p); a.must += (sizeof(a.must), p); }
    return a;
  }
  // pick is one of can. Those of must get their turn: a goroutine is known by what it is about to do, as its place in gs
  // moves, and of alike ones the first gets it, as one that had its turn goes to the back.
  fun pick(can: seq[tPick], must: seq[tPick]): tPick {
    var ks: seq[tKey]; var ms: seq[tKey]; var k: tKey; var p: tPick; var i: int; var all: seq[tPick];
    var of1: map[int, tKey]; var alike: map[int, int];
    all = must;
    foreach (p in can) { all += (sizeof(all), p); }
    foreach (p in all) {
      if (!(p.g in of1)) {
        k = default(tKey); k.at = order(gs[p.g]);
        if (k.at in alike) { k.n = alike[k.at]; }
        alike[k.at] = k.n + 1; of1[p.g] = k;
      }
      k = of1[p.g]; k.i = p.i; k.how = p.how;
      if (i < sizeof(must)) { if (k.n == 0) { ms += (sizeof(ms), k); } } else { ks += (sizeof(ks), k); }
      i = i + 1;
    }
    k = choose(ks, ms);
    i = 0;
    while (ks[i] != k) { i = i + 1; }
    return can[i];
  }
  fun back(i: int) { var g: tGo; if (i > 0) { g = gs[i]; gs -= (i); gs += (sizeof(gs), g); } }
  // here is pick for the goroutine that is loaded, which must take one of ps: each of them some time at this place
  fun here(ps: seq[tPick]): tPick {
    var ks: seq[tKey]; var k: tKey; var p: tPick; var i: int;
    foreach (p in ps) { k.i = p.i; k.how = p.how; k.at = fr.pc; ks += (sizeof(ks), k); }
    k = choose(ks, ks);
    while (ks[i] != k) { i = i + 1; }
    return ps[i];
  }
  fun senders(ws: seq[tWait], but: int, c: int): seq[tPick] {
    var s: seq[tPick]; var i: int; var j: int;
    while (i < sizeof(ws)) {
      if (i != but) { j = 0; while (j < sizeof(ws[i].cs)) { if (ws[i].cs[j].puts && ws[i].cs[j].ch.k == 1 && ws[i].cs[j].ch.v == c) { s += (sizeof(s), (g = i, i = j, how = 0)); } j = j + 1; } }
      i = i + 1;
    }
    return s;
  }
  fun step() {
    var ws: seq[tWait]; var i: int; var can: seq[tPick]; var must: seq[tPick]; var a: tPicks; var p: tPick; var w: tWait; var g: tGo; var c: tCase;
    while (i < sizeof(gs)) {
      if (gs[i].st[sizeof(gs[i].st) - 1].pc < 100000) { // in the middle of a step
        clear(); load(gs[i]); go(); arrived(); gs[i] = saved(); back(i);
        settle();
        return;
      }
      ws += (i, top(i)); rival(ws[i], gs[i].lv, gs[i].site); peeks(ws[i]); i = i + 1;
    }
    if (away) { // no more to ask once all that are left may be cut off
      i = 0;
      foreach (g in gs) { if (g.cut) { i = i + 1; } }
      if (i == sizeof(gs)) { exits(); }
    }
    if (over) { quit(); }
    foreach (w in ws) { // what no other can tell comes first
      can = early(sizeof(must), w);
      if (sizeof(can) > 0) { can = placed(can, sizeof(must)); if (trailing()) { follows(gs[sizeof(must)]); } take(pick(can, can), w, ws, 1); settle(); return; }
      must += (sizeof(must), p); // counts
    }
    must = default(seq[tPick]);
    i = 0;
    while (i < sizeof(gs) && !over) {
      w = ws[i];
      p = (g = i, i = 0, how = 0);
      if (w.k == 1) {
        a = ways(w, ws, i);
        foreach (p in a.can) { can += (sizeof(can), p); }
        foreach (p in a.must) { must += (sizeof(must), p); }
      }
      else if (w.k == 4) { if (!signalled) { can += (sizeof(can), p); } }
      else if ((w.k == 2 || w.k == 7) && w.a.k == 4) { forgot(w.a); lost("which one it waits for"); }
      else if ((w.k > 2 && w.k != 7) || (w.k == 2 && ld(w.a) == num(0))) { can += (sizeof(can), p); must += (sizeof(must), p); }
      i = i + 1;
    }
    if (over) { quit(); }
    if (sizeof(can) == 0) {
      //DEBUG foreach (w in ws) { print format("STUCK {0}", w); }
      foreach (g in gs) {
        i = sizeof(g.st) - 1; print format("stuck at {0}", g.st[i].pc);
        while (i > 0) { i = i - 1; print format("stuck under {0}", g.st[i].pc); }
      }
      if (aim() != -3) { quit(); return; }
      i = -1;
      foreach (w in ws) { i = missed(w.a, i); foreach (c in w.cs) { i = missed(c.ch, i); } }
      if (i >= 0) { join(i - i / 1000 * 1000); }
      if (works()) { exits(); quit(); return; }
      if (signalled || ws[0].k == 0) { fail("the process never exits"); } else { announce eExit; }
      quit();
    }
    p = pick(can, must);
    if (trailing() && !follows(gs[p.g])) { announce eExit; quit(); } // offered all the same, for what is fair
    take(p, ws[p.g], ws, 0);
    settle();
  }
  // follows: g keeps to the way that is looked for again (trail.go) if it goes on.
//TRAIL
  fun trailing(): bool { return false; }
  fun leaves(i: int, a: int, b: int): int { return i; }
  fun reaches(i: int, a: int, b: int, c: int, d: int): bool { return true; }
  fun line(pc: int): int { return 0; }
//END
  fun follows(g: tGo): bool {
    var i: int;
    left = default(tPick); left.g = trail + 1;
    left.i = line(g.st[sizeof(g.st) - 1].pc); left.how = line(0);
    if (sizeof(g.st) > 1) { left.how = line(g.st[sizeof(g.st) - 2].pc); }
    i = leaves(trail, left.i, left.how);
    if (i < 0) { left = default(tPick); return false; }
    trail = i;
    return true;
  }
  // within is where the goroutine is in the program's own code
  fun within(): int {
    var i: int;
    if (written(fr.fn) > 0) { return fr.pc; }
    i = sizeof(st) - 1;
    while (i > 0 && written(st[i].fn) == 0) { i = i - 1; }
    return st[i].pc;
  }
  fun arrived() {
    var in1: int;
    if (over || (fr.pc > 0 && fr.pc < 100000)) { return; }
    if (sizeof(st) > 0) { in1 = st[sizeof(st) - 1].pc; }
    print format("now {0} {1}", fr.pc, in1);
    if (trailing() && left.g > 0 && !reaches(left.g - 1, left.i, left.how, line(fr.pc), line(in1))) { exits(); }
    left = default(tPick);
  }
  fun take(p: tPick, w: tWait, ws: seq[tWait], soon1: int) {
    var ms: seq[tPick]; var m: tPick; var c: tCase; var x: tVal;
    clear();
    load(gs[p.g]);
    if (sizeof(st) > 0) { print format("step {0} {1} {2} {3} {4} {5} {6}", p.g, sizeof(gs), lv, fr.pc, st[sizeof(st) - 1].pc, soon1, within()); }
    else { print format("step {0} {1} {2} {3} 0 {4} {3}", p.g, sizeof(gs), lv, fr.pc, soon1); }
    if (w.k == 6) { if (lv > 0) { announce eAway; } exits(); return; }
    if (w.k == 1 && p.i >= 0 && !w.cs[p.i].puts && w.cs[p.i].ch.k == 1) { // from a goroutine that waits to send
      c = w.cs[p.i];
      if (chans[c.ch.v].cap == 0 && sizeof(chans[c.ch.v].buf) == 0 && chans[c.ch.v].tick == 0 && ender(c.ch.v) == 0 && due(c.ch.v) == 0) {
        ms = senders(ws, p.g, c.ch.v);
        m = pick(ms, ms);
        x = ws[m.g].cs[m.i].x;
        meet(c.ch.v);
        rely(c.ch.v, true);
        if (gs[m.g].lv > gs[p.g].lv) { join(gs[m.g].site); }
        if (over) { return; }
        fr.pc = fr.pc - 100000;
        leaked = true;
        got(w, p.i, x, true);
        go();
        arrived();
        gs[p.g] = saved();
        if (over) { return; }
        load(gs[m.g]);
        rely(c.ch.v, true);
        w = look(fr.pc, fr.r);
        fr.pc = fr.pc - 100000;
        leaked = true;
        if (w.d >= 0) { set1(w.d, num(m.i)); }
        go();
        gs[m.g] = saved();
        if (m.g > p.g) { back(m.g); back(p.g); } else { back(p.g); back(m.g); }
        return;
      }
    }
    pass(w, p);
    go();
    arrived();
    gs[p.g] = saved();
    back(p.g);
  }
  fun got(w: tWait, i: int, x: tVal, ok: bool) {
    if (w.d >= 0) { set1(w.d, num(i)); }
    if (w.ok >= 0) { set1(w.ok, bool1(ok)); }
    if (i >= 0 && w.cs[i].dst >= 0) { set1(w.cs[i].dst, x); }
  }
  fun lose() {
    var f: tFrame;
    print "main has returned";
    foreach (f in st) { print format("lost under {0}", f.pc); }
    report("main returned while a call may still be running that the stop doesn't end");
  }
  // pass does what the goroutine waited to do, alone
  fun pass(w: tWait, p: tPick) {
    var c: tCase; var x: tVal; var ok: bool; var id: int; var e: int;
    if (p.how == 1) { count(w.cs[p.i].ch.v); chans[w.cs[p.i].ch.v].full = true; return; }
    if (p.how == 2) { limit("a buffer with more than 2 in it"); return; }
    fr.pc = fr.pc - 100000;
    if (w.k == 4 && w.a.v == 0) { signalled = true; announce eSignal; }
    if (w.k == 5) { shut(w.a); }
    if (w.k == 11 && away && !cut && outlives(w.a) && !over) { lose(); }
    if ((w.k == 2 || w.k == 7) && w.a.k == 1) { rely(w.a.v, false); }
    if (w.k != 1) { return; }
    if (p.how == 3) { missed1(); }
    if (p.i < 0) { got(w, p.i, x, false); return; }
    c = w.cs[p.i];
    if (c.ch.k != 1) { // one a library has: it may close it
      if (!c.puts && w.ok >= 0 && !firmly()) { got(w, p.i, x, false); return; }
      got(w, p.i, some(), !c.puts);
      return;
    }
    id = c.ch.v;
    rely(id, false);
    if (c.puts) {
      if (chans[id].closed > 0) { crash("send on closed channel"); return; }
      touch(id); if (id in shared && isRef(c.x)) { leaked = true; }
      if (chans[id].cap >= 1000) { if (chans[id].some < 1 || (chans[id].some < 2 && chans[id].rough == 0)) { chans[id].some = chans[id].some + 1; } } else if (c.room && sizeof(chans[id].buf) > chans[id].cap + 1) { rests(); } else { chans[id].buf += (sizeof(chans[id].buf), c.x); }
      got(w, p.i, x, false);
      return;
    }
    ok = true;
    if (sizeof(chans[id].buf) > 0) { touch(id); x = chans[id].buf[0]; chans[id].buf -= (0); }
    else if (chans[id].some > 0) { touch(id); chans[id].full = false; if (chans[id].some == 1 && chans[id].rough == 0) { chans[id].some = 0; } else { count(id); if (coin()) { chans[id].some = chans[id].some - 1; } } moved = true; }
    else {
      e = ender(id);
      if (e != 0) { ok = false; if (chans[id].by > 0) { chans[id].by = 0 - chans[id].by; } if (e != id && chans[e].late || lax() > 0 && !surely(id)) { tell(id, e); } }
      else if (chans[id].tick == 1) { chans[id].tick = 0; x = outer(); }
      else if (chans[id].tick == 2) { x = outer(); }
      else { ok = false; e = due(id); chans[e].closed = 2; chans[e].late = lax() == 0; tell(id, e); }
    }
    got(w, p.i, x, ok);
  }

  // ---- what tells states apart for nothing ----
  fun refs(v: tVal): int { if (v.k == 1) { return v.v; } if (v.k == 0) { return 0; } v = found(v); if (v.k == 1 || v.k == 2 || v.k == 4) { return v.v; } return 0; }
  // past: the goroutine this part follows won't start any more. The rest is main's part.
  fun past() { if (!alone && !sure && !over) { exits(); } }
  fun near(x: int): int { // the nearest context over x that still tells
    var u: int; u = chans[x].up;
    while (u != 0 && !(u in num1) && !(u in ghost) && chans[u].closed == 0 && chans[u].tick < 3) { u = chans[u].up; }
    return u;
  }
  var num1: map[int, int];
  var owner: map[int, int];
  var atoms: map[int, int];
  fun reach(todo: seq[int], i: int, l: int) {
    var id: int; var o: int; var v: tVal; var x: tVal; var m: map[int, tVal];
    while (sizeof(todo) > 0) {
      id = todo[0]; todo -= (0);
      if (id == 0 || (id in owner && (owner[id] == i || id in shared) && low[id] <= l)) { continue; }
      if (id in owner) { if (owner[id] != i || i < 0) { shared += (id); } if (l < low[id]) { low[id] = l; } }
      else { if (id < 0 || i < 0) { shared += (id); } owner[id] = i; low[id] = l; if (id < 0) { num1[id] = id; } else { num1[id] = next; next = next + 1; } }
      if (id in heap) { m = heap[id]; foreach (o in sorted(keys(m))) { v = m[o]; if (v.k != 0) { o = refs(v); if (o != 0) { todo += (sizeof(todo), o); } } } }
      if (id in maps) { foreach (x in inOrder(keys(maps[id]))) { todo += (sizeof(todo), refs(x)); todo += (sizeof(todo), refs(maps[id][x])); } }
      if (id in chans) { foreach (v in chans[id].buf) { todo += (sizeof(todo), refs(v)); } }
    }
  }
  fun mark(id: int, l: int) { if (id != 0) { if (!(id in ghost)) { ghost[id] = default(set[int]); } ghost[id] += (l); } }
  // haunt: what a goroutine left out could come to, it still can
  fun haunt() {
    var l: int; var todo: seq[int]; var id: int; var o: int; var v: tVal; var x: tVal; var was: map[int, set[int]]; var ls: set[int]; var been: set[int];
    was = ghost; ghost = default(map[int, set[int]]);
    foreach (id in keys(was)) { foreach (l in was[id]) { ls += (l); } }
    foreach (l in ls) {
      todo = default(seq[int]); been = default(set[int]);
      foreach (id in keys(was)) { if (l in was[id]) { todo += (sizeof(todo), id); } }
      while (sizeof(todo) > 0) {
        id = todo[0]; todo -= (0);
        if (id == 0 || id in been) { continue; }
        been += (id);
        mark(id, l);
        if (id in heap) { foreach (o in keys(heap[id])) { todo += (sizeof(todo), refs(heap[id][o])); } }
        if (id in maps) { foreach (x in keys(maps[id])) { todo += (sizeof(todo), refs(x)); todo += (sizeof(todo), refs(maps[id][x])); } }
        if (id in chans) { foreach (v in chans[id].buf) { todo += (sizeof(todo), refs(v)); } }
      }
    }
  }
  // renumber gives objects numbers in the order the goroutines come to them, forgets the others, and finds those shared.
  fun order(g: tGo): int { // the same for alike goroutines
    var n: int; var f: tFrame; var x: tVal; var i: int;
    n = g.st[sizeof(g.st) - 1].pc - 100000;
    foreach (f in g.st) {
      n = (n * 31 + f.pc) % 1000003;
      foreach (i in keys(f.r)) { x = f.r[i]; if (x.k == 0 || x.k == 6 && x.v < 3000000) { n = n + (i * 7 + x.v) % 1009; } else { n = n + x.k * (i + 3); } }
    }
    return n;
  }
  fun renumber() {
    var ids: seq[int]; var m1: map[tVal, tVal];
    var todo: seq[int]; var i: int; var j: int; var id: int; var f: tFrame; var v: tVal; var x: tDefer; var o: int; var k: tVal; var more: bool; var u: int;
    var heap2: map[int, map[int, tVal]]; var chans2: map[int, tChan]; var maps2: map[int, map[tVal, tVal]]; var facts2: map[int, tFact]; var m: map[int, tVal]; var mm: map[tVal, tVal];
    var owed2: map[int, set[int]]; var s2: seq[tVal]; var r2: map[int, tVal]; var gs2: seq[tGo]; var c: tChan; var set2: set[int]; var low2: map[int, int]; var kids: set[int]; var m2: map[int, set[int]]; var g: tGo; var st2: seq[tFrame];
    shared = default(set[int]); low = default(map[int, int]); num1 = default(map[int, int]); owner = default(map[int, int]); atoms = default(map[int, int]);
    next = 1;
    // those at one place side by side
    while (i < sizeof(gs)) {
      g = gs[i];
      j = sizeof(gs2); id = order(g);
      if (i > 0) { while (j > 1 && todo[j - 1] > id) { j = j - 1; } }
      gs2 += (j, g); todo += (j, id);
      i = i + 1;
    }
    gs = gs2;
    clear();
    i = 0;
    while (i < sizeof(gs)) {
      todo = default(seq[int]);
      todo += (0, refs(gs[i].thrown));
      foreach (f in gs[i].st) {
        foreach (j in keys(f.r)) { v = f.r[j]; if (v.k != 0) { id = refs(v); if (id != 0) { todo += (sizeof(todo), id); } } }
        foreach (x in f.df) { todo += (sizeof(todo), refs(x.f)); foreach (v in x.args) { todo += (sizeof(todo), refs(v)); } }
      }
      reach(todo, i, gs[i].lv);
      i = i + 1;
    }
    todo = default(seq[int]);
    foreach (id in keys(heap)) { if (id < 0) { todo += (sizeof(todo), id); } }
    reach(sorted(todo), -1, 0);
    if (sizeof(ghost) > 0) { haunt(); }
    // contexts over those come to, as far as they still tell anything
    more = true;
    while (more) {
      more = false;
      foreach (id in keys(chans)) {
        if (id in num1 && chans[id].closed == 0 && chans[id].up != 0) {
          u = near(id);
          chans[id].up = u;
          if (u != 0) {
            if (chans[u].closed > 0 && !chans[u].late) {
              if (lax() > 0) { chans[id].soft = 1; if (chans[id].tick > 2) { chans[id].soft = 2; } }
              chans[id].closed = chans[u].closed; chans[id].up = 0;
            }
            else if (!(u in num1)) { num1[u] = next; next = next + 1; owner[u] = owner[id]; low[u] = low[id]; if (id in shared) { shared += (u); } more = true; }
            else {
              if ((owner[u] != owner[id] || id in shared) && !(u in shared)) { shared += (u); more = true; }
              if (low[id] < low[u]) { low[u] = low[id]; more = true; }
            }
          }
        }
      }
    }
    foreach (id in keys(chans)) { if (id in num1 && chans[id].closed == 0 && chans[id].up != 0) { kids += (chans[id].up); } }
    foreach (id in keys(ghost)) { if (id in low) { foreach (j in ghost[id]) { if (j / 1000 < low[id]) { low[id] = j / 1000; } } } }
    // all in the order of the new numbers, or one state is as many as there were ways to it
    todo = default(seq[int]); ids = default(seq[int]);
    foreach (id in keys(num1)) { if (id < 0) { todo += (sizeof(todo), id); } }
    foreach (id in sorted(todo)) { ids += (0, id); }
    foreach (id in keys(num1)) { if (id > 0) { ids += (sizeof(ids), id); } }
    foreach (id in ids) {
      u = num1[id];
      if (id in heap) {
        m = default(map[int, tVal]); more = -1 in heap[id];
        foreach (o in sorted(keys(heap[id]))) { v = shift(heap[id][o]); if (v.k != 0 || v.v != 0 || v.o != 0 || more) { m[o] = v; } }
        if (sizeof(m) > 0) { heap2[u] = m; }
      }
      if (id in maps) {
        m1 = default(map[tVal, tVal]); mm = default(map[tVal, tVal]);
        foreach (k in inOrder(keys(maps[id]))) { m1[shift(k)] = shift(maps[id][k]); }
        foreach (k in inOrder(keys(m1))) { mm[k] = m1[k]; }
        maps2[u] = mm;
      }
      if (id in chans) {
        c = chans[id];
        s2 = default(seq[tVal]);
        foreach (v in c.buf) { s2 += (sizeof(s2), shift(v)); }
        c.buf = s2;
        if (c.closed > 0) { c.up = 0; c.tick = 0; c.full = false; if (!(id in kids)) { c.late = false; if (c.by < 0) { c.by = 0; } } } else { c.late = false; }
        if (c.up != 0) { c.up = num1[c.up]; }
        chans2[u] = c;
      }
      if (id in facts && !facts[id].known) {
        s2 = default(seq[tVal]);
        foreach (v in facts[id].not) { if (v.k != 1 || v.v in num1) { s2 += (sizeof(s2), shift(v)); } }
        facts2[u] = facts[id];
        facts2[u].not = inOrder(s2);
      }
      if (id in shared) { set2 += (u); }
      if (id in owed) { owed2[u] = owed[id]; }
      if (id > 0) {
        if (id in ghost) { m2[u] = ghost[id]; }
        if (id in low && low[id] < 9) { low2[u] = low[id]; }
      }
    }
    foreach (id in keys(ghost)) { if (id < 0) { m2[id] = ghost[id]; } } // also of those with nothing in them yet
    gs2 = default(seq[tGo]);
    foreach (g in gs) {
      st2 = default(seq[tFrame]);
      foreach (f in g.st) {
        r2 = default(map[int, tVal]);
        foreach (o in sorted(keys(f.r))) { v = shift(f.r[o]); if (v.k != 0 || v.v != 0 || v.o != 0) { r2[o] = v; } }
        f.r = r2;
        o = 0;
        while (o < sizeof(f.df)) {
          x = f.df[o]; s2 = default(seq[tVal]);
          foreach (v in x.args) { s2 += (sizeof(s2), shift(v)); }
          f.df[o] = (f = shift(x.f), args = s2);
          o = o + 1;
        }
        st2 += (sizeof(st2), f);
      }
      g.st = st2; g.thrown = shift(g.thrown); gs2 += (sizeof(gs2), g);
    }
    gs = gs2; ghost = m2; owed = owed2;
    if (sizeof(heap2) + sizeof(chans2) > 200) { grows("more than 200 objects at once"); }
    heap = heap2; maps = maps2; chans = chans2; facts = facts2; shared = set2; low = low2;
    names = sizeof(atoms);
    num1 = default(map[int, int]); owner = default(map[int, int]); atoms = default(map[int, int]);
  }
  fun shift(v: tVal): tVal {
    if (v.k == 0) { return v; }
    if (v.k == 1) { if (v.v in num1) { v.v = num1[v.v]; } return v; }
    v = found(v);
    if (v.k == 4) { v.o = 0; if (v.v in num1) { v.v = num1[v.v]; } }
    if ((v.k == 1 || v.k == 2) && v.v in num1) { v.v = num1[v.v]; }
    if (v.k == 6 && v.v >= 3000000) { if (!(v.v in atoms)) { atoms[v.v] = 3000000 + sizeof(atoms); } v.v = atoms[v.v]; }
    return v;
  }
  fun sorted(xs: seq[int]): seq[int] { var x: int; var was: int; was = -1000000000; foreach (x in xs) { if (x < was) { return sorted1(xs); } was = x; } return xs; }
  fun sorted1(xs: seq[int]): seq[int] {
    var s: seq[int]; var x: int; var j: int;
    foreach (x in xs) { j = sizeof(s); while (j > 0 && s[j - 1] > x) { j = j - 1; } s += (j, x); }
    return s;
  }
  fun inOrder(xs: seq[tVal]): seq[tVal] { if (sizeof(xs) < 2) { return xs; } return inOrder1(xs); }
  fun inOrder1(xs: seq[tVal]): seq[tVal] {
    var s: seq[tVal]; var x: tVal; var j: int;
    foreach (x in xs) { j = sizeof(s); while (j > 0 && (s[j - 1].k > x.k || (s[j - 1].k == x.k && (s[j - 1].v > x.v || (s[j - 1].v == x.v && s[j - 1].o > x.o))))) { j = j - 1; } s += (j, x); }
    return s;
  }

//CODE
}
type tKey = (at: int, n: int, i: int, how: int);
type tPicks = (can: seq[tPick], must: seq[tPick]);

spec Completes observes eSignal, eExit, eGuess, eLimit, eCantTell, eJoin, eFail {
  start state Up { on eSignal goto Stopping; on eExit, eGuess, eLimit, eCantTell, eJoin goto Over; on eFail do (f: (what: string, sure: bool)) { assert !f.sure, f.what; goto Over; } }
  hot state Stopping { on eExit, eGuess, eLimit, eCantTell, eJoin goto Over; on eFail do (f: (what: string, sure: bool)) { assert !f.sure, f.what; goto Over; } ignore eSignal; }
  state Over { ignore eSignal, eExit, eGuess, eLimit, eCantTell, eJoin, eFail; }
}
spec Even observes eSignal, eExit, eGuess, eLimit, eCantTell, eJoin, eFail {
  start state Sure { on eGuess goto Guessed; on eSignal goto SureStopping; on eExit, eLimit, eCantTell, eJoin, eFail goto Over; }
  state SureStopping { on eGuess goto Stopping; on eExit, eLimit, eCantTell, eJoin, eFail goto Over; }
  state Guessed { on eSignal goto Stopping; on eExit, eLimit, eCantTell, eJoin goto Over; on eFail do (f: (what: string, sure: bool)) { assert false, f.what; } }
  hot state Stopping { on eExit, eLimit, eCantTell, eJoin goto Over; on eFail do (f: (what: string, sure: bool)) { assert false, f.what; } }
  state Over { ignore eSignal, eExit, eGuess, eLimit, eCantTell, eJoin, eFail; }
}
spec Told observes eCantTell { start state S { on eCantTell do (w: string) { assert false, format("can't tell: {0}", w); } } }
spec Apart observes eJoin { start state S { on eJoin do (s: int) { assert false, format("not apart: {0}", s); } } }
scenario Guessed observes eGuess { start state A { on eGuess do (left: bool) { if (left) { goto B; } } } cold state B { ignore eGuess; } }
machine ForSure { start state Init { entry { new Run(true); } } }
machine Maybe { start state Init { entry { new Run(false); } } }
//ASKS: what follows isn't in the files that gen writes, see file.go
// Never: the one asked about goes on for ever
spec Never observes eSignal, eAim, eExit, eLimit, eCantTell, eJoin, eFail {
  start state Up { on eSignal goto Told; on eAim goto Aimed; on eExit, eLimit, eCantTell, eJoin, eFail goto Over; }
  state Told { on eAim goto Both; on eExit, eLimit, eCantTell, eJoin, eFail goto Over; }
  state Aimed { on eSignal goto Both; on eExit, eLimit, eCantTell, eJoin, eFail goto Over; }
  hot state Both { on eExit, eLimit, eCantTell, eJoin, eFail goto Over; }
  state Over { ignore eSignal, eAim, eExit, eLimit, eCantTell, eJoin, eFail; }
}
scenario Exits observes eAway { start state A { on eAway goto B; } cold state B { ignore eAway; } }
scenario Relies observes eRelies { start state A { on eRelies goto B; } cold state B { ignore eRelies; } }
// Few and the scenarios Limit<n>: see limits in many.go
scenario Few observes eFew { start state A { on eFew goto B; } cold state B { ignore eFew; } }
test Shutdown [main = ForSure]: assert Completes in { ForSure, Run };
test Possible [main = Maybe]: assert Even in { Maybe, Run };
test All [main = Maybe]: assert Completes, Even, Told, Apart in { Maybe, Run };
test Hangs [main = Maybe]: assert Never, Told, Apart in { Maybe, Run };
test Joins [main = Maybe]: assert Apart in { Maybe, Run };
