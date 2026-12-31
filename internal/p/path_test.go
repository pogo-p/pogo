package p

import (
	"math/rand/v2"
	"testing"
)

// TestPathIndex: through a path's growing and shrinking, place finds the states on it, each at its first place, and no
// other, though most of the fingerprints want the same few slots.
func TestPathIndex(t *testing.T) {
	rng := rand.New(rand.NewPCG(1, 2)) //nolint:gosec // a test's paths
	d := &dfs{onPath: make(pathIndex, 4)}
	for range 300 {
		if rng.IntN(3) > 0 {
			for range rng.IntN(60) {
				fp := 1<<32*uint64(rng.IntN(200)) + uint64(rng.IntN(4)) //nolint:gosec // small
				e := d.place(fp)
				d.path = append(d.path, pathStep{fp: fp})
				e.add(fp, len(d.path))
			}
		} else {
			d.drop(rng.IntN(len(d.path) + 1))
		}
		first := map[uint64]int{}
		for i, s := range d.path {
			if first[s.fp] == 0 {
				first[s.fp] = i + 1
			}
		}
		for i := range uint64(200) {
			for low := range uint64(4) {
				if fp := i<<32 + low; d.place(fp).at != first[fp] {
					t.Fatalf("%d states: %x is at %d, not %d", len(d.path), fp, d.place(fp).at, first[fp])
				}
			}
		}
	}
}
