package p

import (
	"cmp"
	"context"
	"fmt"
	"maps"
	"slices"
	"strings"
	"sync"
	"time"

	"golang.org/x/sync/errgroup"
)

// An unknown obligation far more often lacks a fact than solver time. A probe proves its step again with one
// candidate fact assumed (an init condition for the initial states, else an invariant) and names the ones that
// prove it, so a translator adds the fact instead of raising the timeout.

const (
	probeGroup  = "pogo_probe"    // the Lemma holding a probed invariant
	probeMax    = 6               // obligations probed per run; the rest are left unprobed
	probeLimit  = 5 * time.Second // per probe: a missing fact, once there, proves fast
	probeHints  = 2               // facts named per obligation
	probeSource = "pogo-probe.p"
)

// binder is the name a quantifier over machine kind m binds.
func binder(m *MachineDecl) string { return strings.ToLower(m.Name[:1]) }

// recv names m's fields in a fact: through the machine bound, or the spec's name.
func recv(m *MachineDecl) string {
	if m.Spec {
		return m.Name
	}
	return binder(m)
}

// forallM quantifies body over machines of kind m, then binds; a spec is one, so binds no machine.
func forallM(m *MachineDecl, body string, binds ...string) string {
	if !m.Spec {
		binds = append([]string{binder(m) + ": " + m.Name}, binds...)
	}
	return "forall (" + strings.Join(binds, ", ") + ") :: " + body
}

// nullFree says no machine of kind m holds null in its collection f of elements (or keys) elem.
func nullFree(m *MachineDecl, f string, elem *ty) string {
	return forallM(m, fmt.Sprintf("!(default(%s) in %s.%s)", elem, binder(m), f))
}

// candidates are the facts to probe step with, as P declarations: for the initial states, each machine field pinned to its default; for a
// step, each machine-typed field non-null and of its kind, null kept out of each collection of machines, and each
// state but the step's own left by its kind.
func (prog *Program) candidates(step string) []string {
	s := newSorts(prog)
	own, _, _ := strings.Cut(step, " ")
	var out []string
	add := func(fact string) {
		if step == initialStep {
			out = append(out, "init-condition "+fact+";")
		} else {
			out = append(out, "invariant "+fact+";")
		}
	}
	for _, m := range prog.Machines {
		if m.Spec {
			continue
		}
		all := func(body string, args ...any) string {
			return forallM(m, fmt.Sprintf(body, args...))
		}
		for _, vs := range m.Vars {
			t := s.ty(vs.Type)
			for _, f := range vs.Names {
				xf := binder(m) + "." + f
				if step == initialStep {
					add(all("%s == default(%s)", xf, t))
					continue
				}
				k := held(t)
				switch {
				case t.kind == kPerm:
					add(all("%s != default(%s)", xf, t))
					if prog.MachineByID[t.name] != nil {
						add(all("%s != default(%s) ==> %s is %s", xf, t, xf, t))
					}
				case k != nil && k.kind == kPerm:
					add(nullFree(m, f, k))
				}
			}
		}
		if step == initialStep {
			continue
		}
		for _, st := range m.States {
			if len(m.States) > 1 && own != m.Name+"."+st.Name {
				add(all("!(%s is %s)", binder(m), st.Name))
			}
		}
	}
	if step != initialStep {
		for _, f := range prog.onlyKeys(s) {
			add(f)
		}
	}
	return out
}

// onlyKeys says the set and map fields whose keys an invariant names by literal (`1 in m.f`) hold no others, one fact
// per machine and key type: naming keys present says nothing of others, and q == pc && d == c needs both maps'.
func (prog *Program) onlyKeys(s *sorts) []string {
	type group struct {
		m    *MachineDecl
		k    string
		fs   []string
		keys [][]string
	}
	var gs []*group
	for _, g := range slices.Sorted(maps.Keys(prog.Proofs.Groups)) {
		for _, inv := range prog.Proofs.Groups[g].Invs {
			inspect(inv.Body, func(e Expr) {
				b, ok := e.(*BinaryExpr)
				if !ok || b.Op != "in" {
					return
				}
				fe, ok := b.Y.(*FieldExpr)
				if !ok {
					return
				}
				m := cmp.Or(fe.Machine, fe.Spec)
				if m == nil || m.varDecl(fe.Name) == nil {
					return
				}
				var key string
				switch x := b.X.(type) {
				case *LitExpr:
					if n, ok := x.V.(IntV); ok {
						key = n.String()
					}
				case *IdentExpr:
					if prog.EnumElem[x.Name] != nil {
						key = x.Name
					}
				}
				kt := held(s.ty(m.varDecl(fe.Name).Type))
				if key == "" || kt == nil {
					return
				}
				i := slices.IndexFunc(gs, func(g *group) bool { return g.m == m && g.k == kt.String() })
				if i < 0 {
					i, gs = len(gs), append(gs, &group{m: m, k: kt.String()})
				}
				g := gs[i]
				j := slices.Index(g.fs, fe.Name)
				if j < 0 {
					j, g.fs, g.keys = len(g.fs), append(g.fs, fe.Name), append(g.keys, nil)
				}
				if !slices.Contains(g.keys[j], key) {
					g.keys[j] = append(g.keys[j], key)
				}
			})
		}
	}
	out := make([]string, len(gs))
	for i, g := range gs {
		parts := make([]string, len(g.fs))
		for j, f := range g.fs {
			parts[j] = "key in " + recv(g.m) + "." + f + " ==> key == " + strings.Join(g.keys[j], " || key == ")
		}
		body := parts[0]
		if len(parts) > 1 {
			body = "(" + strings.Join(parts, ") && (") + ")"
		}
		out[i] = forallM(g.m, body, "key: "+g.k)
	}
	return out
}

// probe sets the Hint of each unproved obligation without one, the first probeMax of them: the candidate facts that prove it, or
// that none of them does. Each candidate's program is parsed once and probed in each step it is a candidate for.
func (prog *Program) probe(ctx context.Context, bin string, o VerifyOptions, res *VerifyResult) error {
	type target struct {
		cmd, step string
		obs       []*Obligation
	}
	var targets []*target
	n := 0
	for ri := range res.Results {
		pr := &res.Results[ri]
		for oi := range pr.Obligations {
			ob := &pr.Obligations[oi]
			if (ob.Verdict != Unknown && ob.Verdict != Failed) || ob.Hint != "" || ob.broken || n == probeMax { // a hint known up front stays
				continue
			}
			n++
			i := slices.IndexFunc(targets, func(t *target) bool { return t.cmd == pr.Name && t.step == ob.Step })
			if i < 0 {
				i = len(targets)
				targets = append(targets, &target{cmd: pr.Name, step: ob.Step})
			}
			targets[i].obs = append(targets[i].obs, ob)
		}
	}
	po := o
	po.Workers, po.Timeout = 1, min(cmp.Or(o.Timeout, probeLimit), probeLimit)
	parsed := map[string]func() (*Program, error){}
	found := map[*Obligation][]string{}
	var mu sync.Mutex
	done := func(t *target) bool { // under mu
		return !slices.ContainsFunc(t.obs, func(ob *Obligation) bool { return len(found[ob]) < probeHints })
	}
	var g errgroup.Group
	g.SetLimit(max(1, o.Workers))
	for _, t := range targets {
		for _, c := range prog.candidates(t.step) {
			if parsed[c] == nil {
				parsed[c] = sync.OnceValues(func() (*Program, error) { return prog.with(c) })
			}
			with := parsed[c]
			g.Go(func() error {
				mu.Lock()
				enough := done(t)
				mu.Unlock()
				if enough {
					return nil
				}
				probed, err := with()
				if err != nil {
					return nil // not a fact this program can state
				}
				proved, err := probed.proveStep(ctx, bin, po, t.cmd, t.step, t.obs)
				if err != nil {
					return nil
				}
				mu.Lock()
				defer mu.Unlock()
				for i, ob := range t.obs {
					if proved[i] && len(found[ob]) < probeHints {
						found[ob] = append(found[ob], c)
					}
				}
				return nil
			})
		}
	}
	_ = g.Wait() // each probe's error only drops its fact
	if err := ctx.Err(); err != nil {
		return err
	}
	for _, t := range targets {
		for _, ob := range t.obs {
			fs := found[ob]
			if len(fs) == 0 {
				ob.Hint = "no probed fact proves it (a field non-null or of its kind, no null in a set, a state left, no keys but those named, an init condition pinning a field): a fact of another kind is missing, or the solver needs longer"
				continue
			}
			ob.Hint = "proved when assuming " + strings.Join(fs, " or ")
			if t.step == initialStep {
				ob.Hint += " add it if every run starts so"
			} else {
				ob.Hint += " add it (proved in turn), or an invariant implying it where this step runs"
			}
		}
	}
	return nil
}

// with is prog parsed again with candidate declaration c added; an invariant goes in Lemma probeGroup.
func (prog *Program) with(c string) (*Program, error) {
	if inv, ok := strings.CutPrefix(c, "invariant "); ok {
		c = "Lemma " + probeGroup + " { invariant fact: " + inv + " }"
	}
	return Parse(append(slices.Clone(prog.srcs), Source{Name: probeSource, Text: c})...)
}

// proveStep proves obs, obligations of step in command cmd, in prog (a probe's, the candidate among cmd's premises),
// and says which are proved; none when the command's consistency checks find the candidate contradicts its premises.
func (prog *Program) proveStep(ctx context.Context, bin string, o VerifyOptions, cmd, step string, obs []*Obligation) (proved []bool, err error) {
	defer catch(&err)
	cmds, err := prog.commands(nil)
	if err != nil {
		return nil, err
	}
	i := slices.IndexFunc(cmds, func(c vcmd) bool { return c.name == cmd })
	if i < 0 {
		return nil, fmt.Errorf("no command %s", cmd)
	}
	c := cmds[i]
	if g := prog.Proofs.Groups[probeGroup]; g != nil && !c.implied {
		c.premises = append(slices.Clone(c.premises), g.Invs...)
	}
	cmds = []vcmd{c}
	same := func(o *Obligation, ob obligation) bool { return o.What == ob.what && o.At == ob.at }
	want := func(ob obligation) bool {
		return ob.consistent || slices.ContainsFunc(obs, func(o *Obligation) bool { return same(o, ob) })
	}
	v := prog.newVerifier(o)
	jobs := v.jobs(c, func(s string) bool { return s == step || s == everyStep }) // every step: the consistency check
	pures, axioms := v.globalDefs()
	axioms = append(axioms, v.s.nullKind()...)
	decls := v.s.prelude(pures, nil, false)
	prelude := slices.Concat(decls, assertAll(axioms))
	weaker := func(q *query, hyps []term) []string { return indirect(decls, axioms, q, hyps) }
	if err := v.keepLoops(ctx, bin, prelude, cmds, jobs, o); err != nil { // with the fact assumed, loops may keep more
		return nil, err
	}
	for k := range jobs {
		jobs[k].q.obs = slices.DeleteFunc(jobs[k].q.obs, func(ob obligation) bool { return !want(ob) })
	}
	checks, refs := distinct(jobs, weaker, nil)
	verdicts, err := prove(ctx, bin, prelude, checks, 1, jobs, refs, o, newBoard(invariants(cmds, func(int) bool { return true }), checks))
	if err != nil {
		return nil, err
	}
	proved = make([]bool, len(obs))
	for ji, j := range jobs {
		for oi, ob := range j.q.obs {
			vd := verdicts[refs[ji][oi]]
			if ob.consistent && vd == Contradictory {
				return make([]bool, len(obs)), nil
			}
			if j.step != step {
				continue
			}
			for k, o := range obs {
				proved[k] = proved[k] || vd == Proved && same(o, ob)
			}
		}
	}
	return proved, nil
}
