package p

import (
	"slices"
	"strings"
	"testing"
)

const lookupSrc = `// what a client asks
type tReq = (client: Client, id: int);
enum Color { RED, BLUE = 5 }
event eReq: tReq; // from a client
event eDone;
pure server(): Server;

machine Server {
  var last: tReq;
  var n: int;
  start state Free {
    entry { n = 0; }
    on eReq do (req: tReq) {
      var n2: int;
      last = req;
      n2 = req.id + n;
      if (n2 > last.id) { send req.client, eDone; }
      goto Busy;
    }
  }
  state Busy { defer eReq; on eDone goto Free; }
  // twice x
  fun twice(x: int): int { return x + x; }
}

machine Client {
  start state Start {
    entry (cfg: (server: Server, color: Color)) {
      var x: int;
      send cfg.server, eReq, (client = this, id = 1);
      receive { case eDone: { var y: int; y = x; } }
      if (cfg.color == BLUE) { x = 1; }
    }
  }
}

spec Once observes eReq {
  var held: bool;
  start state Watching { on eReq do { held = true; } }
}

spec Served observes eReq { start hot state Owing { on eReq goto Paid; } cold state Paid { ignore eReq; } }
measure soon for Served: (Once.held, server().n) by (ev: event) :: ev is eReq;
invariant busy: forall (s: Server, c: Client) :: s is Busy ==> s.n >= 0 && !Once.held && (exists (s: Client) :: s == c);
invariant asked: forall (e: eReq) :: inflight e ==> e.id == 1 && e.client is Start;
Lemma both { invariant one: server() is Free; }
Proof { prove both using busy; }
test t [main=Client]: assert Once in { Client, Server };
`

// place is where the nth | is in src, and src without them.
func place(t *testing.T, src string) (string, Pos) {
	t.Helper()
	before, _, ok := strings.Cut(src, "|>")
	if !ok {
		t.Fatalf("no |> in %q", src)
	}
	line := strings.Count(before, "\n") + 1
	return strings.Replace(src, "|>", "", 1), Pos{"a.p", line, len(before) - strings.LastIndexByte(before, '\n')}
}

func TestLookup(t *testing.T) {
	for _, c := range []struct {
		at   string // code with |> before the name looked up
		def  string // code with |> before the declaration it leads to; "": none
		want string // in what is said of it
	}{
		{"last: |>tReq;", "type |>tReq", "// what a client asks\ntype tReq = (client: Client, id: int);"},
		{"last = |>req;", "do (|>req", "req: tReq\ntype tReq = (client: Client, id: int);"},
		{"req.|>id + n", "Client, |>id: int", "id: int"},
		{"last.|>id", "Client, |>id: int", "id: int"},
		{"+ |>n;", "var |>n: int", "var n: int;"},
		{"|>n2 = req", "var |>n2", "var n2: int;"},
		{"goto |>Busy", "state |>Busy", "state Busy // of Server"},
		{"goto |>Free;", "state |>Free", "start state Free // of Server"},
		{"on |>eReq do (req", "event |>eReq", "event eReq: tReq; // from a client\ntype tReq ="},
		{"client, |>eDone", "event |>eDone", "event eDone;"},
		{"case |>eDone", "event |>eDone", "event eDone;"},
		{"return |>x", "twice(|>x", "x: int"},
		{"fun |>twice", "fun |>twice", "// twice x\nfun twice(x: int): int"},
		{"cfg.|>color", "|>color: Color", "color: Color\nenum Color { RED, BLUE = 5 }"},
		{"== |>BLUE", "|>BLUE = 5", "BLUE = 5 // enum Color"},
		{"y = |>x", "var |>x: int;\n      send", "var x: int;"},
		{"|>y = x", "var |>y", "var y: int;"},
		{"(|>client = this", "(|>client: Client", "client: Client"},
		{"s: |>Server, c", "machine |>Server", "machine Server"},
		{"|>s is Busy", "(|>s: Server, c", "s: Server"},
		{"|>s == c", "(|>s: Client", "s: Client"},
		{"s == |>c)", "Server, |>c: Client", "c: Client"},
		{"is |>Busy", "state |>Busy", "state Busy"},
		{"s.|>n >=", "var |>n: int", "var n: int;"},
		{"!|>Once.held", "spec |>Once", "spec Once observes eReq"},
		{"Once.|>held", "var |>held", "var held: bool;"},
		{"e.|>id ==", "Client, |>id: int", "id: int"},
		{"|>server() is", "pure |>server", "pure server(): Server;"},
		{"prove |>both", "Lemma |>both", "Lemma both"},
		{"using |>busy", "invariant |>busy", "invariant busy: forall"},
		{"main=|>Client", "machine |>Client", "machine Client\n// new Client(cfg: (server: Server, color: Color))"},
		{"assert |>Once", "spec |>Once", "spec Once"},
		{"{ Client, |>Server }", "machine |>Server", "machine Server"},
		{"|>inflight e", "", "sent and not received"},
		{"|>measure soon", "", "every step lowers the numbers"},
		{"measure |>soon", "measure |>soon", "measure soon for Served: (Once.held, server().n) by (ev: event) :: ev is eReq;"},
		{"for |>Served", "spec |>Served", "spec Served observes eReq"},
		{"|>Once.held, server", "spec |>Once", "spec Once observes eReq"},
		{":: |>ev is eReq;", "(|>ev: event)", "ev: event"},
	} {
		for _, broken := range []bool{false, true} {
			src, pos := place(t, strings.Replace(lookupSrc, strings.Replace(c.at, "|>", "", 1), c.at, 1))
			if broken { // the same from a program with an error elsewhere
				src += "machine Broken { start state S { entry { x = ; } } }\n"
			}
			a := Analyze(Source{"a.p", src})
			if got := len(a.Problems) > 0 && !a.Problems[0].Warning; got != broken {
				t.Fatalf("problems: %+v", a.Problems)
			}
			def := a.Definition(pos)
			code, _, _ := a.Hover(pos)
			if code == "" {
				t.Errorf("%s: nothing known", c.at)
				continue
			}
			if !strings.HasPrefix(code, c.want) && (c.def != "" || !strings.Contains(code, c.want)) {
				t.Errorf("%s: says\n%s\nwant\n%s", c.at, code, c.want)
			}
			if c.def == "" {
				if def != nil {
					t.Errorf("%s: leads to %v", c.at, def.Pos)
				}
				continue
			}
			_, want := place(t, strings.Replace(lookupSrc, strings.Replace(c.def, "|>", "", 1), c.def, 1))
			if def == nil || def.Pos != want {
				t.Errorf("%s: leads to %+v, want %v", c.at, def, want)
			}
		}
	}
}

// TestLookupEverywhere: every name in the corpus leads somewhere, but P's own words.
func TestLookupEverywhere(t *testing.T) {
	unknown, all := 0, 0
	for dir, srcs := range corpus(t) {
		a := Analyze(srcs...)
		for name, f := range a.files {
			for i, tk := range f.toks {
				if tk.kind != tIdent || keywords[tk.text] || builtins[tk.text] || tk.text == haltEvent || tk.text == loopOld ||
					tk.text == loopVisited || tk.text == "started" || tk.text == "waiting" || tk.text == "for" || tk.text == "before" || tk.text == "measure" || tk.text == "by" || tk.text == "condition" || tk.text == "init" {
					continue
				}
				all++
				if s := a.symbol(f, i); (s == nil || !strings.HasSuffix(tk.text, s.Name)) && f.text(i+1) != "=" {
					if unknown++; unknown < 40 {
						t.Errorf("%s: %s: %s is %v", dir, name, Pos{"", tk.pos.Line, tk.pos.Col}, tk.text)
					}
				}
			}
		}
	}
	// names in a tuple that is given to an any aren't known, nor looked for here
	if unknown > 0 || all < 10000 {
		t.Errorf("%d of %d names unknown", unknown, all)
	}
}

func TestComplete(t *testing.T) {
	for _, c := range []struct {
		old, at string // what of lookupSrc is replaced by code with |> at the cursor
		want    string // names listed, all of them if it ends in "."
		not     string
	}{
		{"last = req;", "last = req.|>", "client id.", ""},
		{"last = req;", "last = req.|>;", "client id.", ""},
		{"last = req;", "last = req.i|>", "client id.", ""},
		{"last = req;", "la|>", "last req n n2 twice send goto server eReq", "Client Start"},
		{"last = req;", "last = |>", "last req n n2 twice BLUE", "goto Client"},
		{"goto Busy;", "goto |>", "Free Busy.", ""},
		{"goto Busy;", "send req.client, |>", "eReq eDone req", "goto"},
		{"goto Busy;", "assert this.|>", "last n.", ""},
		{"goto Busy;", "n2 = req.client.|>", ".", ""},
		{"defer eReq;", "defer |>;", "eReq eDone halt null.", ""},
		{"defer eReq;", "|>", "entry on exit defer ignore.", ""},
		{"var last: tReq;", "var last: |>;", "tReq Color Server int seq", "last twice"},
		{"var last: tReq;", "|>", "var state fun start", "send last"},
		{"(client = this, id = 1)", "(|>", "client id this x cfg", ""},
		{"(client = this, id = 1)", "(client = this, |>)", "id.", ""},
		{"s.n >= 0", "s.|>", "last n.", ""},
		{"last = req;", "foreach (n2 in default(seq[int])) invariant forall (kk: int) :: |> { }", "kk forall exists last", "goto"},
		{"last = req;", "foreach (n2 in default(seq[int])) invariant this.|> { }", "last n.", ""},
		{"last = req;", "foreach (n2 in default(seq[int])) invariant forall (kk: int) :: kk > 0 invariant |> { }", "forall last", "kk"},
		{"(exists (s: Client) :: s == c)", "(exists (k: Client) :: k == |>)", "k s c", ""},
		{"(exists (s: Client) :: s == c)", "(exists (k: Client) :: (k == c) && |>)", "k s c", ""},
		{"(exists (s: Client) :: s == c)", "(exists (k: Client) :: k == c) && |>", "s c forall", "k"},
		{"(exists (s: Client) :: s == c)", "same(exists (k: Client) :: k == c, |>)", "s c forall", "k"},
		{"enum Color", "pure small(kk: int, lim: int): bool = (kk > 0) && |>;\nenum Color", "kk lim", ""},
		{"invariant busy: ", "invariant busy: |> || ", "forall server", "int seq"},
		{"s.n >= 0", "|>", "s c Once inflight forall server", "x last"},
		{"s.n >= 0", "waiting |>", "s c", "x last"},
		{"s.n >= 0", "waiting c for |>", "eReq eDone.", ""},
		{"s.n >= 0", "s |>", "before targets", "by"},
		{"soon for Served", "soon |>", "for", ""},
		{"soon for Served", "soon for |>", "Served Once.", ""},
		{"(Once.held, server().n)", "|>", "Once Served inflight exists server", "int seq"},
		{"by (ev: event) :: ev is eReq", "|>", "by", ""},
		{"by (ev: event) :: ev is eReq", "by (ev: event) :: |>", "ev server", ""},
		{"s.n >= 0", "s before |>", "s c", "x last"},
		{"!Once.held", "!Once.|>", "held.", ""},
		{"e.id == 1", "e.|> == 1", "client id.", ""},
		{"e.client is Start", "e.client is |>", "Start Free Busy Client", "x"},
		{"main=Client", "main=|>", "Client Server.", ""},
		{"Once in { Client, Server }", "Once in { Client, |> }", "Client Server Once", ""},
		{"prove both", "prove |>", "both busy asked soon default.", ""},
		{"enum Color", "|>\nenum Color", "machine event invariant measure spec", "send"},
		{"// from a client", "// from |>", ".", ""},
	} {
		if !strings.Contains(lookupSrc, c.old) {
			t.Fatalf("no %q", c.old)
		}
		src, pos := place(t, strings.Replace(lookupSrc, c.old, c.at, 1))
		var got []string
		for _, x := range Complete(pos, Source{"a.p", src}) {
			got = append(got, x.Label)
		}
		want, all := strings.CutSuffix(c.want, ".")
		for _, w := range strings.Fields(want) {
			if !slices.Contains(got, w) {
				t.Errorf("%s: %s isn't among %q", c.at, w, got)
			}
		}
		for _, w := range strings.Fields(c.not) {
			if slices.Contains(got, w) {
				t.Errorf("%s: lists %s", c.at, w)
			}
		}
		if all && len(got) != len(strings.Fields(want)) {
			t.Errorf("%s: lists %q, want only %s", c.at, got, want)
		}
	}
}

func TestOutline(t *testing.T) {
	a := Analyze(Source{"a.p", lookupSrc})
	var got []string
	var walk func(ss []*Symbol, in string)
	walk = func(ss []*Symbol, in string) {
		for _, s := range ss {
			if s.compare(s.NameEnd) >= 0 || s.NameEnd.compare(s.End) > 0 {
				t.Errorf("%s: from %v, its name to %v, all to %v", s.Name, s.Pos, s.NameEnd, s.End)
			}
			got = append(got, in+s.Name)
			walk(s.Children, in+s.Name+"/")
		}
	}
	walk(a.Outline("a.p"), "")
	want := []string{"tReq", "Color", "Color/RED", "Color/BLUE", "eReq", "eDone", "server", "Server", "Server/last", "Server/n",
		"Server/Free", "Server/Free/entry", "Server/Free/on eReq", "Server/Busy", "Server/twice", "Client", "Client/Start",
		"Client/Start/entry", "Once", "Once/held", "Once/Watching", "Once/Watching/on eReq",
		"Served", "Served/Owing", "Served/Paid", "soon", "busy", "asked", "both", "both/one",
		"Proof", "t"}
	if !slices.Equal(got, want) {
		t.Errorf("got  %q\nwant %q", got, want)
	}
	if ts := a.Tests(); len(ts) != 1 || ts[0].Name != "t" {
		t.Errorf("tests %v", ts)
	}
}
