package p

import "testing"

// TestNodeList: a node keeps its number and choices, whether its chunk is a worker's own or shared by small ones.
func TestNodeList(t *testing.T) {
	var l nodeList
	total := 0
	for _, size := range []int{1, 3, 0, smallChunk + 1, 2, smallChunk - 2, 1, 2*smallChunk + 5, 7} {
		var nodes []node
		var picks []int32
		for i := range size {
			nodes = append(nodes, node{parent: int32(total + i), pick: int32(len(picks)), picks: int32(i % 3)}) //nolint:gosec // small
			for c := range i % 3 {
				picks = append(picks, int32(total+i+c))
			}
		}
		l.add(nodes, picks)
		total += size
	}
	if l.n != total {
		t.Fatalf("%d nodes, want %d", l.n, total)
	}
	for i := range total {
		n, picks := l.at(i)
		if int(n.parent) != i || len(picks) != int(n.picks) || len(picks) > 0 && int(picks[len(picks)-1]) != i+len(picks)-1 {
			t.Fatalf("node %d is %+v with choices %v", i, n, picks)
		}
	}
}
