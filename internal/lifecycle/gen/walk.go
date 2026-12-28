package gen

import (
	"iter"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// instrs are those of f.
func instrs(f *ssa.Function) iter.Seq[ssa.Instruction] {
	return func(yield func(ssa.Instruction) bool) {
		for _, b := range f.Blocks {
			for _, ins := range b.Instrs {
				if !yield(ins) {
					return
				}
			}
		}
	}
}

// callsIn are the calls, go and defer statements of f.
func callsIn(f *ssa.Function) iter.Seq[ssa.CallInstruction] {
	return func(yield func(ssa.CallInstruction) bool) {
		for ins := range instrs(f) {
			if i, ok := ins.(ssa.CallInstruction); ok && !yield(i) {
				return
			}
		}
	}
}

// union is xs and those of more that aren't in it yet.
func union[T comparable](xs []T, more ...T) []T {
	for _, x := range more {
		if !slices.Contains(xs, x) {
			xs = append(xs, x)
		}
	}
	return xs
}
