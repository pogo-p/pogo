// Package sort is the library's, as it sorts up to 12.
package sort

import (
	real "sort"

	"github.com/pogo-p/pogo/internal/lifecycle/gen/lib/core"
)

func Sort(x real.Interface) {
	n := x.Len()
	for i := 1; i < n; i++ {
		for j := i; j > 0 && x.Less(j, j-1); j-- {
			x.Swap(j, j-1)
		}
	}
}
func Stable(x real.Interface) { Sort(x) }

func IsSorted(x real.Interface) bool {
	return SliceIsSorted(make([]struct{}, x.Len()), x.Less)
}

type reverse struct{ real.Interface }

func (r reverse) Less(i, j int) bool          { return r.Interface.Less(j, i) }
func Reverse(x real.Interface) real.Interface { return &reverse{x} }

func Slice(x any, less func(i, j int) bool) {
	n := core.Len(x)
	if !core.Known(n) {
		for core.Maybe() {
			less(core.Some[int](), core.Some[int]())
		}
		core.Fill(x, true)
		return
	}
	for i := 1; i < n; i++ {
		for j := i; j > 0 && less(j, j-1); j-- {
			core.Swap(x, j, j-1)
		}
	}
}
func SliceStable(x any, less func(i, j int) bool) { Slice(x, less) }

func SliceIsSorted(x any, less func(i, j int) bool) bool {
	n := core.Len(x)
	for i := 1; i < n; i++ {
		if less(i, i-1) {
			return false
		}
	}
	return true
}

func Ints(x []int)         { Sort(IntSlice(x)) }
func Strings(x []string)   { Sort(StringSlice(x)) }
func Float64s(x []float64) { Sort(Float64Slice(x)) }

type IntSlice []int

func (x IntSlice) Len() int           { return len(x) }
func (x IntSlice) Less(i, j int) bool { return x[i] < x[j] }
func (x IntSlice) Swap(i, j int)      { x[i], x[j] = x[j], x[i] }
func (x IntSlice) Sort()              { Sort(x) }

type StringSlice []string

func (x StringSlice) Len() int           { return len(x) }
func (x StringSlice) Less(i, j int) bool { return x[i] < x[j] }
func (x StringSlice) Swap(i, j int)      { x[i], x[j] = x[j], x[i] }
func (x StringSlice) Sort()              { Sort(x) }

type Float64Slice []float64

func (x Float64Slice) Len() int           { return len(x) }
func (x Float64Slice) Less(i, j int) bool { return x[i] < x[j] }
func (x Float64Slice) Swap(i, j int)      { x[i], x[j] = x[j], x[i] }
func (x Float64Slice) Sort()              { Sort(x) }

func Search(n int, f func(int) bool) int {
	i, j := 0, n
	for i < j {
		if h := i + (j-i)/2; !f(h) {
			i = h + 1
		} else {
			j = h
		}
	}
	return i
}
func Find(n int, cmp func(int) int) (int, bool) {
	i := Search(n, func(i int) bool { return cmp(i) <= 0 })
	return i, i < n && cmp(i) == 0
}

func (x IntSlice) Search(v int) int         { return SearchInts(x, v) }
func (x StringSlice) Search(v string) int   { return SearchStrings(x, v) }
func (x Float64Slice) Search(v float64) int { return SearchFloat64s(x, v) }

func SearchInts(x []int, v int) int { return Search(len(x), func(i int) bool { return x[i] >= v }) }
func SearchStrings(x []string, v string) int {
	return Search(len(x), func(i int) bool { return x[i] >= v })
}
func SearchFloat64s(x []float64, v float64) int {
	return Search(len(x), func(i int) bool { return x[i] >= v })
}

func IntsAreSorted(x []int) bool         { return IsSorted(IntSlice(x)) }
func StringsAreSorted(x []string) bool   { return IsSorted(StringSlice(x)) }
func Float64sAreSorted(x []float64) bool { return IsSorted(Float64Slice(x)) }
