package p

import (
	"slices"
	"strings"

	"github.com/pogo-p/pogo/internal/smt"
)

// What `before` says in a rule. A proof steps through whole handlers and takes the messages to a machine in any order. But what a machine
// took was sent before what it sends next, as was all that came before that, and P gives a machine the first message in its inbox that
// its state doesn't defer. So where rules use before, a step keeps what each machine knows was sent, and never takes a message while one
// sent before it waits to be taken. The machines of a proof are all there from the start: one learns what its maker knew at the new.

const (
	sortKnown = "(Array " + sortM + " " + sortLabels + ")"     // for each machine, the labels sent before all it sends from now on
	sortPast  = "(Array " + sortLabel + " " + sortLabels + ")" // for each label sent, those sent before it
)

// those is the set of labels a where in(a): of any, or in a search of those sent so far.
func (x *exec) those(pc term, hint string, in func(a term) term) term {
	if x.q.labels == nil {
		out, a := x.q.fresh(sortLabels, hint), boundVar("a")
		x.q.assume(implies(pc, forall(a, sortLabel, eq(sel(out, a), in(a)))))
		return out
	}
	out := noLabels
	for _, a := range append(x.q.labels[:len(x.q.labels):len(x.q.labels)], x.sends...) {
		out = store(out, a, in(a))
	}
	return x.q.define(sortLabels, hint, out)
}

// learns has st's machine know, once it took the event of label l, what was sent before that too.
func (x *exec) learns(st *sstate, l term) {
	if st.knows != nil {
		knew, past := st.knows, x.q.define(sortLabels, "past", sel(st.g.past, l))
		st.knows = x.those(st.pc, "knows", func(a term) term { return or(sel(knew, a), eq(a, l), sel(past, a)) })
	}
}

// posts notes that st's machine sent label l.
func (x *exec) posts(st *sstate, l term) {
	if st.knows != nil {
		st.g.past = x.q.define(sortPast, "past", store(st.g.past, l, st.knows))
		st.knows = x.q.define(sortLabels, "knows", store(st.knows, l, smtTrue))
	}
}

// onItsWay is that label l, which e gives, was sent and not received, and is no goto: to a rule those are before nothing, nor after.
func (x *exec) onItsWay(g *globals, e Expr, l term) term {
	if x.v.prog.tys[e].name != "" {
		return inFlight(g, l)
	}
	var some []term
	for _, ev := range x.v.s.events() {
		some = append(some, isEvent(l, ev))
	}
	return and(inFlight(g, l), or(some...))
}

// makes has machine r, which a new gave st's machine, know what its maker does.
func (x *exec) makes(st *sstate, r term) {
	if st.knows != nil {
		knew := x.q.define(sortLabels, "knew", sel(st.g.known, r))
		knows := x.those(st.pc, "made", func(a term) term { return or(sel(knew, a), sel(st.knows, a)) })
		st.g.known = x.q.define(sortKnown, "known", store(st.g.known, r, knows))
	}
}

// knownAt is what each machine knows, with what the running handler learned.
func (s *sstate) knownAt() term {
	if s.run == nil || s.knows == s.run.knew {
		return s.g.known
	}
	return store(s.g.known, s.run.this, s.knows)
}

// before is `a before y`.
func (x *exec) before(st *sstate, e *BeforeExpr) term {
	a, y := x.expr(st, e.X), x.expr(st, e.Y)
	if e.Event {
		return and(x.onItsWay(st.g, e.X, a), x.onItsWay(st.g, e.Y, y), sel(sel(st.g.past, y), a))
	}
	return and(x.onItsWay(st.g, e.X, a), sel(sel(st.knownAt(), y), a))
}

// forgets has head, which is st after code that sends or makes machines did so any number of times, keep what was sent before what.
func (x *exec) forgets(st, head *sstate) {
	if st.g.known == nil {
		return
	}
	a, b, r := boundVar("a"), boundVar("b"), boundVar("r")
	head.g.known, head.g.past = x.q.fresh(sortKnown, "known"), x.q.fresh(sortPast, "past")
	facts := []term{
		quant("forall", []term{r, a}, []string{sortM, sortLabel}, implies(sel(sel(st.g.known, r), a), sel(sel(head.g.known, r), a))),
		forall(b, sortLabel, implies(sel(st.g.sent, b), eq(sel(head.g.past, b), sel(st.g.past, b)))),
	}
	if st.knows != nil {
		head.knows = x.q.fresh(sortLabels, "knows")
		facts = append(facts, forall(a, sortLabel, implies(sel(st.knows, a), sel(head.knows, a))),
			quant("forall", []term{b, a}, []string{sortLabel, sortLabel},
				implies(and(sel(head.g.sent, b), not(sel(st.g.sent, b)), sel(st.knows, a)), sel(sel(head.g.past, b), a))))
	}
	x.q.assume(implies(head.pc, and(facts...)))
}

// orderly is of g's bookkeeping what before reads: what came before a message, or is known, was sent.
func orderly(g *globals) term {
	if g.known == nil {
		return smtTrue
	}
	a, b, r := boundVar("a"), boundVar("b"), boundVar("r")
	return and(
		quant("forall", []term{b, a}, []string{sortLabel, sortLabel}, implies(and(sel(g.sent, b), sel(sel(g.past, b), a)), sel(g.sent, a))),
		quant("forall", []term{r, a}, []string{sortM, sortLabel}, implies(sel(sel(g.known, r), a), sel(g.sent, a))))
}

// unordered assumes that in g nothing is known of what was sent before what.
func (v *verifier) unordered(q *query, g *globals) {
	if g.known == nil {
		return
	}
	if v.finite == 0 {
		a, b, r := boundVar("a"), boundVar("b"), boundVar("r")
		q.assume(quant("forall", []term{b, a}, []string{sortLabel, sortLabel}, not(sel(sel(g.past, b), a))))
		q.assume(quant("forall", []term{r, a}, []string{sortM, sortLabel}, not(sel(sel(g.known, r), a))))
		return
	}
	for _, r := range v.refs() {
		q.assume(eq(sel(g.known, r), noLabels))
	}
	for _, b := range q.labels {
		q.assume(eq(sel(g.past, b), noLabels))
	}
}

// someOrder assumes that what is known in g of which of q.labels, the only ones, was sent before which could be.
func (v *verifier) someOrder(q *query, g *globals) {
	if g.known == nil {
		return
	}
	some := func(may func(a term) term) term {
		out := noLabels
		for _, a := range q.labels {
			b := q.fresh("Bool", "before")
			q.assume(implies(b, may(a)))
			out = store(out, a, b)
		}
		return out
	}
	for _, b := range q.labels {
		q.assume(eq(sel(g.past, b), some(func(a term) term { return app("<", countOf(a), countOf(b)) })))
	}
	for _, r := range v.refs() {
		q.assume(eq(sel(g.known, r), some(func(term) term { return smtTrue })))
	}
}

// readOrder has rs, which is g in the solver's model, say which messages in flight were sent before which, and what each machine knows.
func (u *unrolling) readOrder(s *smt.Solver, g *globals, rs *rawState, machines int) error {
	ls := u.q.labels
	var terms []term
	for _, l := range ls {
		terms = append(terms, l, sel(g.past, l))
	}
	for n := range machines {
		terms = append(terms, sel(g.known, mref(n)))
	}
	vs, err := s.Values(texts(terms))
	if err != nil {
		return err
	}
	counts := func(v smt.Sexp) (out []int64) {
		for _, l := range set(v) {
			if l.IsList && len(l.List) == 4 {
				out = append(out, printer{}.count(l))
			}
		}
		return out
	}
	past := map[string][]int64{}
	for i := range ls {
		past[vs[2*i].String()] = counts(vs[2*i+1])
	}
	rs.before = make([][]int64, 0, len(rs.flying))
	for _, l := range rs.flying {
		rs.before = append(rs.before, past[l.String()])
	}
	for _, v := range vs[2*len(ls):] {
		rs.known = append(rs.known, counts(v))
	}
	return nil
}

// sentBefore is what message l of rs.flying was sent before, as its line says after it; "" for nothing known.
func (rs *rawState) sentBefore(p printer, l smt.Sexp) string {
	var later []string
	n := p.count(l)
	for i, before := range rs.before {
		if msg := p.message(rs.flying[i]); msg != "" && slices.Contains(before, n) {
			later = append(later, msg)
		}
	}
	for i, known := range rs.known {
		if slices.Contains(known, n) {
			later = append(later, p.print(smt.Sexp{Atom: mref(i).text}))
		}
	}
	if len(later) == 0 {
		return ""
	}
	return " (before " + strings.Join(later, ", ") + ")"
}

// leaves are the events that machine r passes over in its inbox for one behind them when h runs, each as a test of a label.
func (v *verifier) leaves(g *globals, h handler, r term) []func(w term) term {
	var out []func(w term) term
	for _, ev := range v.s.events() {
		switch t := h.s.on(ev); {
		case h.wait != nil && ev != haltEvent && !h.wait.always(ev): // halt stops a machine in a receive too
			other := not(h.wait.awaits(sel(g.fields[h.m][waitField], r), ev))
			out = append(out, func(w term) term { return and(isEvent(w, ev), other) })
		case h.wait == nil && t != nil && t.Kind == Defer:
			out = append(out, func(w term) term { return isEvent(w, ev) })
		}
	}
	return out
}

// firstTaken is that P may have machine r, in g, run h with label l: no message that it doesn't pass over was sent before l, or for the
// null event is known to be sent. Entering a state takes none.
func (v *verifier) firstTaken(q *query, g *globals, h handler, l, r term) term {
	if g.known == nil || h.wait == nil && h.ev == "" {
		return smtTrue
	}
	sent := sel(g.past, l)
	if h.ev == nullEvent {
		sent = sel(g.known, r)
	}
	later := func(w term) term {
		var left []term
		for _, test := range v.leaves(g, h, r) {
			left = append(left, test(w))
		}
		return implies(and(sel(sent, w), inFlight(g, w), eq(targetOf(w), r)), or(left...))
	}
	if q.labels == nil {
		w := boundVar("w")
		return forall(w, sortLabel, later(w))
	}
	var all []term
	for _, w := range q.labels {
		all = append(all, later(w))
	}
	return and(all...)
}
