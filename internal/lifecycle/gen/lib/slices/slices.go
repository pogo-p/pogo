// Package slices is those of the library's functions that call others or change what they are given, short.
package slices

import (
	"cmp"
	"iter"

	"github.com/pogo-p/pogo/internal/lifecycle/gen/lib/core"
)

func All[S ~[]E, E any](s S) iter.Seq2[int, E] {
	return func(yield func(int, E) bool) {
		for i, v := range s {
			if !yield(i, v) {
				return
			}
		}
	}
}

func Backward[S ~[]E, E any](s S) iter.Seq2[int, E] {
	return func(yield func(int, E) bool) {
		for i := len(s) - 1; i >= 0; i-- {
			if !yield(i, s[i]) {
				return
			}
		}
	}
}

func Values[S ~[]E, E any](s S) iter.Seq[E] {
	return func(yield func(E) bool) {
		for _, v := range s {
			if !yield(v) {
				return
			}
		}
	}
}

func AppendSeq[S ~[]E, E any](s S, seq iter.Seq[E]) S {
	for v := range seq {
		s = append(s, v)
	}
	return s
}

func Collect[E any](seq iter.Seq[E]) []E { return AppendSeq([]E(nil), seq) }

func IndexFunc[S ~[]E, E any](s S, f func(E) bool) int {
	for i := range s {
		if f(s[i]) {
			return i
		}
	}
	return -1
}

func ContainsFunc[S ~[]E, E any](s S, f func(E) bool) bool { return IndexFunc(s, f) >= 0 }

// sort puts in order what swap changes, as the library does up to 12.
func sort(n int, less func(i, j int) bool, swap func(i, j int)) {
	for i := 1; i < n; i++ {
		for j := i; j > 0 && less(j, j-1); j-- {
			swap(j, j-1)
		}
	}
}

func Sort[S ~[]E, E cmp.Ordered](x S) {
	if !core.Known(len(x)) {
		core.Fill(x, true)
		return
	}
	sort(len(x), func(i, j int) bool { return x[i] < x[j] }, func(i, j int) { x[i], x[j] = x[j], x[i] })
}

func SortFunc[S ~[]E, E any](x S, f func(a, b E) int) {
	if !core.Known(len(x)) {
		for core.Maybe() {
			f(core.Some[E](), core.Some[E]())
		}
		core.Fill(x, true)
		return
	}
	sort(len(x), func(i, j int) bool { return f(x[i], x[j]) < 0 }, func(i, j int) { x[i], x[j] = x[j], x[i] })
}
func SortStableFunc[S ~[]E, E any](x S, f func(a, b E) int) { SortFunc(x, f) }

func Sorted[E cmp.Ordered](seq iter.Seq[E]) []E {
	s := Collect(seq)
	Sort(s)
	return s
}
func SortedFunc[E any](seq iter.Seq[E], f func(E, E) int) []E {
	s := Collect(seq)
	SortFunc(s, f)
	return s
}
func SortedStableFunc[E any](seq iter.Seq[E], f func(E, E) int) []E { return SortedFunc(seq, f) }

func Reverse[S ~[]E, E any](s S) {
	for i, j := 0, len(s)-1; i < j; i, j = i+1, j-1 {
		s[i], s[j] = s[j], s[i]
	}
}

func Index[S ~[]E, E comparable](s S, v E) int {
	for i := range s {
		if v == s[i] {
			return i
		}
	}
	return -1
}
func Contains[S ~[]E, E comparable](s S, v E) bool { return Index(s, v) >= 0 }

func Equal[S ~[]E, E comparable](a, b S) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}
func EqualFunc[S1 ~[]E1, S2 ~[]E2, E1, E2 any](a S1, b S2, eq func(E1, E2) bool) bool {
	if len(a) != len(b) {
		return false
	}
	for i, v := range a {
		if !eq(v, b[i]) {
			return false
		}
	}
	return true
}

func Clone[S ~[]E, E any](s S) S {
	if s == nil {
		return nil
	}
	return append(S{}, s...)
}
func Concat[S ~[]E, E any](ss ...S) S {
	var all S
	for _, s := range ss {
		all = append(all, s...)
	}
	return all
}
func Clip[S ~[]E, E any](s S) S        { return s[:len(s):len(s)] }
func Grow[S ~[]E, E any](s S, n int) S { return s }

func Insert[S ~[]E, E any](s S, i int, v ...E) S {
	_ = s[i:]
	return append(append(append(S{}, s[:i]...), v...), s[i:]...)
}
func Replace[S ~[]E, E any](s S, i, j int, v ...E) S {
	_ = s[i:j]
	return append(append(append(S{}, s[:i]...), v...), s[j:]...)
}
func Delete[S ~[]E, E any](s S, i, j int) S {
	_ = s[i:j]
	n := i + copy(s[i:], s[j:])
	clear(s[n:])
	return s[:n]
}
func DeleteFunc[S ~[]E, E any](s S, del func(E) bool) S {
	n := 0
	for _, v := range s {
		if !del(v) {
			s[n] = v
			n++
		}
	}
	clear(s[n:])
	return s[:n]
}
func Compact[S ~[]E, E comparable](s S) S {
	return CompactFunc(s, func(a, b E) bool { return a == b })
}
func CompactFunc[S ~[]E, E any](s S, eq func(E, E) bool) S {
	n := 0
	for i, v := range s {
		if i == 0 || !eq(s[n-1], v) {
			s[n] = v
			n++
		}
	}
	clear(s[n:])
	return s[:n]
}

func MaxFunc[S ~[]E, E any](x S, f func(a, b E) int) E {
	m := x[0]
	for _, v := range x[1:] {
		if f(v, m) > 0 {
			m = v
		}
	}
	return m
}
func MinFunc[S ~[]E, E any](x S, f func(a, b E) int) E {
	m := x[0]
	for _, v := range x[1:] {
		if f(v, m) < 0 {
			m = v
		}
	}
	return m
}
func Max[S ~[]E, E cmp.Ordered](x S) E {
	m := x[0]
	for _, v := range x[1:] {
		if v > m {
			m = v
		}
	}
	return m
}
func Min[S ~[]E, E cmp.Ordered](x S) E {
	m := x[0]
	for _, v := range x[1:] {
		if v < m {
			m = v
		}
	}
	return m
}

func BinarySearchFunc[S ~[]E, E, T any](x S, t T, f func(E, T) int) (int, bool) {
	for i, v := range x {
		if c := f(v, t); c >= 0 {
			return i, c == 0
		}
	}
	return len(x), false
}

func IsSortedFunc[S ~[]E, E any](x S, f func(a, b E) int) bool {
	for i := 1; i < len(x); i++ {
		if f(x[i], x[i-1]) < 0 {
			return false
		}
	}
	return true
}

func CompareFunc[S1 ~[]E1, S2 ~[]E2, E1, E2 any](a S1, b S2, f func(E1, E2) int) int {
	for i, v := range a {
		if i >= len(b) {
			return 1
		}
		if c := f(v, b[i]); c != 0 {
			return c
		}
	}
	if len(a) < len(b) {
		return -1
	}
	return 0
}
