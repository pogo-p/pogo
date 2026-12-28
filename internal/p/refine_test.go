package p

import (
	"slices"
	"testing"
)

// TestIntCands: the ints an init condition's guards bound its variable to, through ranges, equalities, || and pure
// bodies; none where a guard leaves it unbounded.
func TestIntCands(t *testing.T) {
	prog, err := Parse(Source{Name: "c.p", Text: `
pure proc(p: int): bool = 0 <= p && p <= 3;
pure edge(e: int): bool = e == 7 || e == -2;
machine M { var a: map[int, int]; var b: map[int, int]; start state S { } }
init-condition forall (m: M, i: int) :: (i in m.a) == proc(i) && (i in m.b) == edge(i) && (i > 1 && i < 3 ==> m.a[i] == 0);
init-condition forall (m: M, i: int) :: i >= 0 ==> !(i in m.b);
`})
	if err != nil {
		t.Fatal(err)
	}
	inits := prog.Proofs.Inits
	if got, want := intCands(inits[0], "i"), []int64{-2, 0, 1, 2, 3, 7}; !slices.Equal(got, want) {
		t.Errorf("intCands = %v, want %v", got, want)
	}
	if got := intCands(inits[1], "i"); len(got) != 0 {
		t.Errorf("unbounded: intCands = %v, want none", got)
	}
}
