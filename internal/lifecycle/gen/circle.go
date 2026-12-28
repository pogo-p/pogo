package gen

import (
	"context"
	"fmt"
	"slices"
	"strings"

	"golang.org/x/sync/errgroup"
)

// circle: each part took it that the goroutines left out end. That is so unless some of them wait for each other: so it
// looks for those that may never end when the others may not either, until all left are of that kind. One of them has to
// be in all parts then.
func (s *solver) circle(ctx context.Context) (again bool, err error) {
	parts := map[site][]*Part{} // those each is followed in, and may need another's end
	var all, hang []site
	var rely []*Part
	for _, t := range s.v.Parts {
		if t.unused {
			continue
		}
		if t.Kind != Proven && t.Kind != Limited {
			return false, nil
		}
		if t.relies {
			rely = append(rely, t)
		}
		all = union(all, t.Model.tells...)
		for _, o := range t.Model.tells {
			if !t.relies || o != t.only && (!t.Model.under[o] || slices.Contains(t.Model.near, o)) {
				continue
			}
			if parts[o] == nil {
				hang = append(hang, o)
			}
			parts[o] = append(parts[o], t)
		}
	}
	// what one does while it waits, others can tell only then
	g, in := errgroup.WithContext(ctx)
	g.SetLimit(s.l.Workers)
	for _, t := range rely {
		g.Go(func() error {
			o, err := s.hanging(in, t, -4, all, "Joins")
			if err != nil {
				return err
			}
			if why := broken(o.res); why != "" {
				t.Kind, t.Why = CantTell, why
				return nil
			}
			if o.res.Bug == nil {
				if !whole(o.res) {
					t.Kind = Tested
				}
				return nil
			}
			more, err := s.apart(o, o.res.Bug.Msg)
			s.mu.Lock()
			defer s.mu.Unlock()
			again = again || more
			return err
		})
	}
	if err := g.Wait(); again || err != nil || ctx.Err() != nil {
		return again, err
	}
	for changed := true; changed && len(hang) > 0; {
		stuck := map[site]bool{}
		g, in := errgroup.WithContext(ctx)
		g.SetLimit(s.l.Workers)
		for _, o := range hang {
			for _, t := range parts[o] {
				g.Go(func() error {
					b, err := s.hanging(in, t, slices.Index(t.Model.sites, o), hang, "Hangs")
					if err != nil {
						return err
					}
					r := b.res
					s.mu.Lock()
					defer s.mu.Unlock()
					stuck[o] = stuck[o] || r.Bug != nil || !whole(r) || t.Kind == Proven && len(limits(r)) > 0
					return nil
				})
			}
		}
		if err := g.Wait(); err != nil || ctx.Err() != nil {
			return false, err
		}
		n := len(hang)
		hang = slices.DeleteFunc(hang, func(o site) bool { return !stuck[o] })
		changed = len(hang) < n
	}
	if len(hang) == 0 {
		return false, nil
	}
	s.join(hang[0])
	return true, nil
}

// hanging checks t's part with the goroutines left out at the sites hang ending or not, see aim.
func (s *solver) hanging(ctx context.Context, t *Part, aim int, hang []site, test string) (*outcome, error) {
	var or strings.Builder
	for i, h := range t.Model.sites {
		if slices.Contains(hang, h) {
			fmt.Fprintf(&or, " || s == %d", i)
		}
	}
	text := strings.NewReplacer(
		"fun aim(): int { return -3; }", fmt.Sprintf("fun aim(): int { return %d; }", aim),
		"fun hangs(s: int): bool { return false; }", fmt.Sprintf("fun hangs(s: int): bool { return false%s; }", or.String()),
	).Replace(string(t.Model.P))
	prog, err := parse(text)
	if err != nil {
		return nil, err
	}
	r := s.check(ctx, prog, test, s.l.Workers, 0)
	asks := "tells others nothing"
	if aim >= 0 {
		asks = s.g.at(t.Model.sites[aim]) + " ends"
	}
	s.log("  %s: %s, though %d may not: %v, %d states", t.Name, asks, len(hang), r.Bug == nil && r.Complete, r.States)
	s.mu.Lock()
	defer s.mu.Unlock()
	s.v.States += r.States
	return &outcome{sites: s.joined[:t.joined], model: t.Model, res: r}, nil
}
