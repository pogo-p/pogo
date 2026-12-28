package gen

import (
	"bytes"
	"encoding/json"
	"maps"
	"slices"
	"strings"
)

// Which data a search brings back depends on the bug it comes to first, so two may end with other models of the same program.
// Each file says what its search ended with. The next one starts there, and ends there, if the models are still the same.

// searchMark, on a line of its own in a file's head, is followed by its search as JSON.
const searchMark = "//pogo:search"

// search is what one ended with; sites as named by key.
type search struct {
	Work   bool     `json:"workers,omitempty"`
	Of     string   `json:"of,omitempty"` // the part's site, none for main's
	Most   int      `json:"goroutines"`
	Joined []string `json:"joined,omitempty"`
	Kept   []string `json:"kept,omitempty"`
	file   []byte
}

// key names a site.
func (m *Model) key(s site) string {
	i := slices.Index(m.sites, s)
	return m.starts[i] + " " + m.begins[i]
}

// ended is how the search of t, a part of v's, ended.
func (v *Verdict) ended(t *Part) string {
	e := search{Work: v.work, Most: v.most, Kept: t.Kept}
	if t.only != (site{}) {
		e.Of = t.Model.key(t.only)
	}
	for _, o := range v.joined[:t.joined] {
		if i := slices.IndexFunc(v.Parts, func(t *Part) bool { return t.Model != nil && slices.Contains(t.Model.sites, o) }); i >= 0 {
			e.Joined = append(e.Joined, v.Parts[i].Model.key(o))
		}
	}
	var b bytes.Buffer
	enc := json.NewEncoder(&b)
	enc.SetEscapeHTML(false)
	if err := enc.Encode(e); err != nil {
		panic(err) // strings and numbers
	}
	return strings.TrimSpace(b.String())
}

// resume starts where the search that wrote the files ended.
func (s *solver) resume(files [][]byte) {
	was := map[string]search{}
	var all []string
	for _, f := range files {
		e := search{file: f}
		_, text, _ := strings.Cut(string(f), "\n"+searchMark+" ")
		text, _, _ = strings.Cut(text, "\n")
		if json.Unmarshal([]byte(text), &e) != nil || e.Most < 1 {
			return
		}
		if e.Work != s.g.g.work {
			continue
		}
		if _, twice := was[e.Of]; twice {
			return
		}
		was[e.Of], all = e, union(all, e.Kept...)
	}
	main, ok := was[""]
	if !ok || s.l.Goroutines > 0 && s.l.Goroutines != main.Most {
		return
	}
	for _, e := range was {
		if e.Most != main.Most || !slices.Equal(e.Joined, main.Joined) {
			return
		}
	}
	usual := s.g.most
	s.g.most = main.Most
	if !s.same(main.Joined, all, was) {
		s.g.most, s.joined, s.found = usual, nil, nil
		clear(s.parts)
		return
	}
	s.resumed = true
	s.l.Log("starts where the search that wrote the models ended")
}

// same: the program's models are those that was tells of, with the sites named names joined; all is the data in any.
func (s *solver) same(names, all []string, was map[string]search) bool {
	m := s.g.model(&site{}, nil, all)
	for { // some sites are only there once others are joined
		var next []site
		for _, k := range names {
			next = union(next, m.named(k)...)
		}
		if len(next) <= len(s.joined) {
			break
		}
		s.joined, m = next, s.g.model(&site{}, next, all)
	}
	for _, k := range slices.Sorted(maps.Keys(was)) { // main's part first
		only := []site{{}}
		if k != "" {
			only = m.named(k)
		}
		if len(only) != 1 {
			return false
		}
		t := s.part(only[0])
		t.Kept, t.joined = was[k].Kept, len(s.joined)
		t.first, t.made = s.model(t, s.joined, t.Kept), t.key(s.g.most)
		if !bytes.Contains(was[k].file, []byte("\n"+t.first.text())) {
			return false
		}
		if k != "" {
			s.found = append(s.found, only[0])
		}
	}
	return true
}

// named are the sites with that key.
func (m *Model) named(key string) (out []site) {
	for _, s := range m.sites {
		if m.key(s) == key {
			out = append(out, s)
		}
	}
	return out
}
