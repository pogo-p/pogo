package p

import (
	"os"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/smt"
)

// TestReplayCatchesBadEncoding: the search encodes DieHard's FillBigJug as filling 5 gallons, then the code is
// changed to fill 4, so the model's trace no longer matches what the program does; the replay must say where.
func TestReplayCatchesBadEncoding(t *testing.T) {
	src, err := os.ReadFile("../../testdata/pogo/search/DieHard.p")
	if err != nil {
		t.Fatal(err)
	}
	prog, err := Parse(Source{Name: "DieHard.p", Text: string(src)})
	if err != nil {
		t.Fatal(err)
	}
	v := &verifier{prog: prog, s: newSorts(prog)}
	var inv *Invariant
	for _, i := range prog.Proofs.Invariants {
		if i.Name == "NotSolved_big_not_4" {
			inv = i
		}
	}
	jugs := prog.MachineByID["Jugs"]
	if inv == nil || jugs == nil {
		t.Fatal("no NotSolved_big_not_4 or Jugs")
	}
	kinds := []*MachineDecl{jugs}
	u := v.unroll(kinds, 7, []*Invariant{inv})

	var fill *LitExpr
	var find func(Stmt)
	find = func(s Stmt) {
		switch s := s.(type) {
		case *Block:
			for _, x := range s.Stmts {
				find(x)
			}
		case *IfStmt:
			find(s.Then)
			if s.Else != nil {
				find(s.Else)
			}
		case *AssignStmt:
			if l, ok := s.RHS.(*LitExpr); ok && fill == nil && Equal(l.V, IntV(5)) && strings.HasSuffix(s.LHS.(*IdentExpr).Name, "big") {
				fill = l
			}
		}
	}
	find(jugs.StateByName["Pour"].On["eStep"].Fun.Body)
	if fill == nil {
		t.Fatal("no big = 5")
	}
	fill.V = IntV(4)

	bin, _, err := smt.Find()
	if err != nil {
		t.Skip(err)
	}
	found, _, err := u.run(t.Context(), bin, u.v.prelude(kinds), 20*time.Second, "", false)
	if err != nil {
		t.Fatal(err)
	}
	if len(found) != 1 || found[0].Replayed || !strings.Contains(found[0].Unplayed, "big is 4, the model's is 5") {
		t.Fatalf("got %+v, want a trace that doesn't replay at big", found)
	}
}

// TestReplayCatchesBadInvariant: the search encodes DieHard's big != 4, then the invariant is changed to big != 3,
// so the model's last state breaks what it encoded but not the invariant; evaluating it there must say so.
func TestReplayCatchesBadInvariant(t *testing.T) {
	src, err := os.ReadFile("../../testdata/pogo/search/DieHard.p")
	if err != nil {
		t.Fatal(err)
	}
	prog, err := Parse(Source{Name: "DieHard.p", Text: string(src)})
	if err != nil {
		t.Fatal(err)
	}
	v := &verifier{prog: prog, s: newSorts(prog)}
	inv, jugs := prog.Proofs.InvByName["NotSolved_big_not_4"], prog.MachineByID["Jugs"]
	if inv == nil || jugs == nil {
		t.Fatal("no NotSolved_big_not_4 or Jugs")
	}
	kinds := []*MachineDecl{jugs}
	u := v.unroll(kinds, 7, []*Invariant{inv})
	inv.Body.(*QuantExpr).Body.(*BinaryExpr).Y.(*LitExpr).V = IntV(3)

	bin, _, err := smt.Find()
	if err != nil {
		t.Skip(err)
	}
	found, _, err := u.run(t.Context(), bin, u.v.prelude(kinds), 20*time.Second, "", false)
	if err != nil {
		t.Fatal(err)
	}
	if len(found) != 1 || !found[0].Replayed || found[0].Broken || !strings.Contains(found[0].Unbroken, "HOLDS in the last state") {
		t.Fatalf("got %+v, want a replayed trace whose invariant holds at its end", found)
	}
}

// TestReplayProofAssume: a handler assumes what only the verifier can evaluate (a quantifier over machines, a field
// read through a reference); the model's step met it, so the replay takes it as holding and runs on.
func TestReplayProofAssume(t *testing.T) {
	prog, err := Parse(Source{Name: "assume.p", Text: `
event e;
machine M {
    var x: int;
    start state A {
        entry { send this, e; }
        on e do { assume forall (m: M) :: m.x == 0; x = 1; }
    }
}
init-condition forall (m: M) :: m.x == 0;
Theorem T { invariant zero: forall (m: M) :: m.x == 0; }
Proof { prove T; }
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 2,
		Messages: 1, SearchTimeout: time.Minute})
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Counterexamples) == 0 {
		t.Fatalf("no counterexample: %+v", res.Search)
	}
	for _, c := range res.Counterexamples {
		if !c.Replayed {
			t.Errorf("%s (induction %q) not replayed: %s", c.What, c.Induction, c.Unplayed)
		}
	}
}
