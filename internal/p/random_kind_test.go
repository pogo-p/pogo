package p_test

import (
	"flag"
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

var (
	randomKinds     = flag.Int("random-kinds", 12, "programs TestRandomKinds makes that take a machine for one of another kind")
	randomKindsFrom = flag.Uint64("random-kinds-from", 1, "the seed of the first program tried")
)

const kindProgram = `event eK: K; event eN: N; event eAny: any; event eT: (a: K, b: any);
machine N { start state S { ignore eK, eN, eAny, eT; } }
machine K { start state S { ignore eK, eN, eAny, eT; } }
pure pureK(t: any): K = t as K;
pure pureN(n: N): N = n;
machine M {
  start state S {
    entry {
      var n: N; var k: K; var o: machine; var a: any; var t: (a: K, b: any); var u: (a: N, b: any); var k2: K; var n2: N;
      var ks: seq[K]; var ns: seq[N]; var sk: set[K]; var sn: set[N]; var mk: map[K, N]; var mn: map[N, K];
      var os: seq[machine]; var as1: seq[any]; var made: N; var c: bool;
      made = new N(); n = made; n2 = made; k = new K(); k2 = k; o = made; a = k; t = (a = k, b = n); u = (a = n, b = k);
      ks += (0, k); ns += (0, n); sk += (k); sn += (n); mk[k] = n; mn[n] = k; os += (0, k); as1 += (0, n);
      STEPS
      assert k != made, "claim"; assert k2 != made, "claim"; assert t.a != made, "claim"; assert !(made in sk), "claim";
      foreach (k in ks) { assert k != made, "claim"; }
    }
    ignore eK, eN, eAny, eT;
  }
  fun asK(x: K): K { return x; }
  fun anyK(x: any): K { return x as K; }
  fun wide(x: machine): machine { return x; }
}
Proof { prove default; }
test tc [main=M]: { M, N, K };
`

type kindGen struct{ picker }

// k, n and wide are expressions whose types are K, N and machine; what they hold may be of any kind.
func (g kindGen) k() string {
	return g.one("k", "k2", "t.a", "ks[0]", "choose(sk)", "asK("+g.one("k", "n", "t.a")+")", "anyK("+g.one("k", "o", "a", "t.a")+")", "pureK(k)",
		"pureK(o)", "o as K", "(o to K)", "keys(mk)[0]", "mn[n]", "(a as K)", "(as1[0] as K)", "(t.b as K)", "(os as seq[K])[0]")
}

func (g kindGen) n() string {
	return g.one("n", "n2", "made", "u.a", "ns[0]", "choose(sn)", "pureN(n)", "o as N", "mk[k]", "keys(mn)[0]", "(a as N)", "(u.b as N)")
}

func (g kindGen) step(depth int) string {
	either := func() string { // P takes one for the other
		if g.IntN(4) == 0 {
			return g.n()
		}
		return g.k()
	}
	switch g.IntN(16) {
	case 0, 1:
		return fmt.Sprintf("%s = %s;", g.one("k", "k2", "t.a", "ks[0]"), either())
	case 2:
		return fmt.Sprintf("%s = %s;", g.one("n", "n2", "u.a", "ns[0]"), g.n())
	case 3:
		return fmt.Sprintf("o = %s;", g.one(g.k(), g.n(), "wide(o)", "wide(k)"))
	case 4:
		return fmt.Sprintf("a = %s;", g.one(g.k(), g.n(), "o", "ks", "sk", "mk", "t"))
	case 5:
		return g.one("t = u;", "t = (a = k2, b = o);", "u = (a = n2, b = a);", "t.b = n;", "t.b = k;")
	case 6:
		return fmt.Sprintf("ks += (0, %s);", either())
	case 7:
		return fmt.Sprintf("sk += (%s);", either())
	case 8:
		return g.one("ks = ns;", "sk = sn;", "ks = os as seq[K];", "os = ks;", "mk[k2] = n2;", "mn[n2] = k2;", "as1 += (0, k);")
	case 9:
		return fmt.Sprintf("foreach (k in %s) { %s }", g.one("ks", "sk", "ns", "sn"), g.one("k2 = k;", "o = k;", ""))
	case 10:
		return "send this, " + g.one("eK, "+either(), "eN, "+g.n(), "eAny, o", "eT, t") + ";"
	case 11, 12:
		if depth > 0 {
			return fmt.Sprintf("if (%s) { %s } else { %s }", g.one("k == k2", "n == n2", "o == k", "n == k", "c", "made in sn"), g.step(depth-1), g.step(depth-1))
		}
		return "c = !c;"
	case 13:
		return g.one("k = new K();", "sk = default(set[K]); sk += (k);", "ks = default(seq[K]); ks += (0, k2);")
	default:
		return g.one("k = k2;", "o = k;", "k = o as K;", "c = true;")
	}
}

// TestRandomKinds: verify proves no program where P's checker finds another kind of machine in what is typed as a K, and still
// proves some of those where it finds none.
func TestRandomKinds(t *testing.T) {
	t.Parallel()
	failed, right, proved := 0, 0, 0
	for seed := *randomKindsFrom; failed < *randomKinds; seed++ {
		g := kindGen{picker{rand.New(rand.NewPCG(seed, 0))}} //nolint:gosec // reproducible
		var steps strings.Builder
		for range 1 + g.IntN(5) {
			steps.WriteString(g.step(1) + "\n      ")
		}
		src := strings.Replace(kindProgram, "STEPS", steps.String(), 1)
		prog, err := parse(t, src)
		if err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, src)
		}
		r := prog.Check(t.Context(), prog.Test("tc"), p.Options{Exhaustive: true, MaxSteps: 1000, Workers: 1})
		claimed := r.Bug != nil && strings.Contains(r.Bug.Msg, "claim")
		if r.Bug != nil && !claimed || r.Bug == nil && right >= *randomKinds { // fails before the claims, or enough that don't
			continue
		}
		o := p.VerifyOptions{Strategy: p.StrategyProof, Workers: 4, Timeout: 100 * time.Millisecond}
		if !claimed {
			o.Timeout = 2 * time.Second
		}
		res, err := prog.Verify(t.Context(), o)
		if err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, src)
		}
		switch {
		case !claimed:
			right++
			if res.OK() {
				proved++
			} else {
				t.Logf("seed %d: fails no claim, not proved: %v\n%s", seed, failures(res), steps.String())
			}
		case res.OK():
			t.Errorf("seed %d: proved, but %s\n%s", seed, r.Bug.Msg, steps.String())
			fallthrough
		default:
			failed++
		}
	}
	t.Logf("%d programs that fail, %d of %d others proved", failed, proved, right)
	if right > 0 && proved == 0 {
		t.Errorf("none of %d right programs proved", right)
	}
}
