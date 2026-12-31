//go:build ignore

// Draws the README's pictures, each for a dark and a light page: go run docs/assets/render.go
package main

import (
	"embed"
	"encoding/base64"
	"fmt"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

type theme struct {
	name, bg, card, line, text, dim, mid, dot, brand, good, bad, track string
}

var themes = []theme{
	{"dark", "#0b0d12", "#12161f", "#252c3a", "#f1f5f9", "#93a1b5", "#56637a", "#2b3445", "#22c7df", "#34d399", "#f87171", "#1c2331"},
	{"light", "#f6f8fb", "#ffffff", "#d9e0ea", "#111827", "#5b6779", "#a3afc0", "#dbe2ec", "#0891b2", "#059669", "#dc2626", "#e8edf4"},
}

// ASCII subsets of Adwaita Sans and JetBrains Mono. A picture on a page can't load a font, so each has them inside.
//
//go:embed fonts/*.woff2
var fontFiles embed.FS

var fonts = face("sans", 400) + face("sans", 600) + face("mono", 400) + face("mono", 600) +
	`.s{font-family:sans,system-ui,sans-serif}.m{font-family:mono,ui-monospace,monospace}`

func face(family string, weight int) string {
	b, err := fontFiles.ReadFile(fmt.Sprintf("fonts/%s-%d.woff2", family, weight))
	if err != nil {
		panic(err)
	}
	return fmt.Sprintf(`@font-face{font-family:%s;font-weight:%d;src:url(data:font/woff2;base64,%s)}`,
		family, weight, base64.StdEncoding.EncodeToString(b))
}

func main() {
	for _, t := range themes {
		for name, svg := range map[string]string{"check-vs-verify": checkVerify(t), "bench": bench(t),
			"how-check": howCheck(t), "how-verify": howVerify(t),
			"how-p": howP(t), "how-search": howSearch(t), "how-proof": howProof(t), "workflow": howWorkflow(t)} {
			if err := os.WriteFile(filepath.Join("docs", "assets", name+"-"+t.name+".svg"), []byte(svg), 0o644); err != nil {
				fmt.Fprintln(os.Stderr, err)
				os.Exit(1)
			}
		}
	}
}

// The animation is one loop of `loop` seconds. check runs twice: 1,000 schedules miss the bug,
// more find it. Without animations (reduced motion) the plain attributes show: both have found the bug.
const (
	loop       = 13.0
	cols, rows = 20, 9
	step       = 17.5
	bugCol     = 14
	bugRow     = 5
	again      = 5.2 // check runs again, with more schedules
	hit        = 7.4 // and finds the bug
	fixed      = 7.4 // the program is fixed, and verify runs again
	end        = 12.5
)

func pct(s float64) string { return pctOf(s, loop) }

func pctOf(s, loop float64) string { return fmt.Sprintf("%.1f%%", 100*s/loop) }

// fade is the keyframes of what shows from `from` to `to` seconds of a loop.
func fade(loop, from, to float64) string {
	return fmt.Sprintf("0%%,%s{opacity:0}%s,%s{opacity:1}%s,100%%{opacity:0}",
		pctOf(from, loop), pctOf(from+.25, loop), pctOf(to, loop), pctOf(to+.25, loop))
}

const reducedMotion = "@media (prefers-reduced-motion:reduce){*{animation:none!important}}"

func checkVerify(t theme) string {
	var css, b strings.Builder
	anim := func(class, frames string) {
		fmt.Fprintf(&css, "@keyframes %s{%s}.%s{animation:%s %gs linear infinite}", class, frames, class, class, loop)
	}
	// show makes a class visible from `from` to `to` seconds
	show := func(class string, from, to float64) {
		anim(class, fade(loop, from, to))
	}
	const buckets = 16
	for i := range buckets {
		show(fmt.Sprintf("c%d", i), .6+float64(i)*.09, end)
		show(fmt.Sprintf("d%d", i), again+.2+float64(i)*.12, end)
	}
	for i := range cols {
		show(fmt.Sprintf("v%d", i), .8+float64(i)*.09, end)
	}
	show("first", .3, again-.3)
	show("ok", 2.3, again-.3)
	show("miss", 2.7, again-.3)
	show("more", again, end)
	show("hit", hit, end)
	show("found", 2.7, fixed-.3)
	show("proved", fixed+.6, end)
	anim("sweep", fmt.Sprintf("0%%,%s{opacity:0;transform:translateX(0)}%s{opacity:1}%s{opacity:1}%s,100%%{opacity:0;transform:translateX(%gpx)}",
		pct(.7), pct(.8), pct(2.5), pct(2.6), cols*step))
	css.WriteString(reducedMotion)

	canvas(&b, t, 392, "check vs verify", "pogo check tries some of a program's possible runs: 1,000 miss a rare bug, up to 10,000 find it. pogo verify covers every possible run and finds it, then proves the fixed program.", css.String())

	rng := rand.New(rand.NewPCG(7, 1)) //nolint:gosec // a picture
	panel := func(x float64, cmd, what string) {
		fmt.Fprintf(&b, `<rect x="%g" y="20" width="420" height="352" rx="12" fill="%s" stroke="%s"/>`, x, t.card, t.line)
		fmt.Fprintf(&b, `<text class="m" x="%g" y="55" font-size="19" font-weight="700" fill="%s">%s</text>`, x+24, t.brand, cmd)
		fmt.Fprintf(&b, `<text class="s" x="%g" y="55" font-size="14" fill="%s" text-anchor="end">%s</text>`, x+396, t.dim, what)
		fmt.Fprintf(&b, `<path d="M%g 276H%g" stroke="%s"/>`, x+24, x+396, t.line)
	}
	at := func(x float64, c, r int) (float64, float64) { return x + 43.75 + float64(c)*step, 92 + float64(r)*step }
	dot := func(x float64, c, r int, class, fill string) {
		cx, cy := at(x, c, r)
		if class != "" {
			class = ` class="` + class + `"`
		}
		fmt.Fprintf(&b, `<circle%s cx="%g" cy="%g" r="5" fill="%s"/>`, class, cx, cy, fill)
	}

	const left, right = 20.0, 460.0
	panel(left, "pogo check", "tries some of the possible runs")
	panel(right, "pogo verify", "covers every possible run")
	for r := range rows {
		for c := range cols {
			bug := c == bugCol && r == bugRow
			dot(left, c, r, "", t.dot)
			dot(right, c, r, "", t.dot)
			switch n := rng.IntN(100); {
			case bug:
				dot(left, c, r, "hit", t.bad)
			case n < 25:
				dot(left, c, r, fmt.Sprintf("c%d", rng.IntN(buckets)), t.good)
			case n < 85:
				dot(left, c, r, fmt.Sprintf("d%d", rng.IntN(buckets)), t.good)
			}
			dot(right, c, r, fmt.Sprintf("v%d", c), t.good)
			if bug {
				dot(right, c, r, "found", t.bad)
			}
		}
	}
	ring := func(x float64, class, extra string) {
		cx, cy := at(x, bugCol, bugRow)
		fmt.Fprintf(&b, `<circle class="%s"%s cx="%g" cy="%g" r="9.5" fill="none" stroke="%s" stroke-width="2.5"/>`, class, extra, cx, cy, t.bad)
	}
	const hidden = ` opacity="0"`
	ring(left, "miss", hidden)
	ring(left, "hit", "")
	ring(right, "found", "")
	fmt.Fprintf(&b, `<rect class="sweep" x="%g" y="82" width="3" height="160" rx="1.5" fill="%s" opacity="0"/>`, right+34, t.brand)

	text := func(x, y float64, class, font, fill, s, extra string) {
		fmt.Fprintf(&b, `<g class="%s"%s><text class="%s" x="%g" y="%g" font-size="14.5" fill="%s">%s</text></g>`, class, extra, font, x+24, y, fill, s)
	}
	text(left, 301, "first", "m", t.dim, "$ pogo check", hidden)
	text(left, 325, "ok", "m", t.good, "ok  1000 schedules, no bug", hidden)
	text(left, 349, "miss", "s", t.bad, "The rare bug is still there: it wasn't tried.", hidden)
	text(left, 301, "more", "m", t.dim, "$ pogo check, up to 10,000 schedules", "")
	text(left, 325, "hit", "m", t.bad, "BUG  customer charged twice", "")
	text(left, 349, "hit", "s", t.dim, "Found at seed 2942, with a trace of every step.", "")
	text(right, 301, "found", "m", t.dim, "$ pogo verify", "")
	text(right, 325, "found", "m", t.bad, "COUNTEREXAMPLE  chargedOnce breaks", "")
	text(right, 349, "found", "s", t.dim, "The customer is charged twice, and here is how.", "")
	text(right, 301, "proved", "m", t.dim, "$ pogo verify, after the fix", hidden)
	text(right, 325, "proved", "m", t.good, "verified: 21 obligations", hidden)
	text(right, 349, "proved", "s", t.dim, "No run can charge the customer twice.", hidden)
	fmt.Fprintf(&b, `<text class="s" x="%g" y="263" font-size="12.5" fill="%s">Each dot is one way the program can run.</text>`, left+24, t.dim)
	fmt.Fprintf(&b, `<text class="s" x="%g" y="263" font-size="12.5" fill="%s">The same program, the same runs.</text>`, right+24, t.dim)
	b.WriteString("</svg>\n")
	return b.String()
}

// against is a part of the benchmark picture: rows of bars, the other tools' first and pogo's last.
type against struct {
	cmd, what string
	tools     []string
	unit      string
	rows      []row
}

type row struct {
	name string
	n    []float64 // by tool
	says []string  // pogo's speed beside theirs; the first is large if it's alone
}

// The numbers are those of docs/benchmarks.md and docs/benchmarks-tla.md.
var (
	againstP = []against{
		{"pogo check", "20,000 schedules in seconds: shorter is better", []string{"P", "pogo"}, " s", []row{
			{"TwoPhaseCommit", []float64{47.4, .06}, []string{"790x"}}, {"Paxos", []float64{44.1, .06}, []string{"740x"}},
			{"ClientServer", []float64{115.4, .29}, []string{"400x"}}, {"Raft", []float64{60.9, 2.38}, []string{"26x"}},
			{"EspressoMachine", []float64{38.8, 3.16}, []string{"12x"}}, {"FailureDetector", []float64{56, 5.99}, []string{"9.4x"}},
		}},
		{"pogo verify", "seconds: shorter is better", []string{"P", "pogo"}, " s", []row{
			{"ShardedKV*", []float64{4.74, .16}, []string{"30x"}}, {"ChainReplication", []float64{6.28, .33}, []string{"19x"}},
			{"TwoPhaseCommit", []float64{22.4, 1.25}, []string{"18x"}}, {"DistributedLock*", []float64{3.26, 1.17}, []string{"2.8x"}},
		}},
	}
	againstTLA = []against{
		{"pogo check -x", "seconds: shorter is better", []string{"TLC", "tlx", "pogo"}, " s", []row{
			{"Two-phase commit", []float64{37.5, 13.7, .19}, []string{"200x TLC", "72x tlx"}},
			{"Lock", []float64{38.5, 18.2, 5.08}, []string{"7.6x TLC", "3.6x tlx"}},
			{"Leader election", []float64{61.8, 12.5, 4.86}, []string{"13x TLC", "2.6x tlx"}},
			{"Replicated register", []float64{60, 11.1, 3.74}, []string{"16x TLC", "3.0x tlx"}},
			{"Poll, the largest", []float64{704, 39.1, 85}, []string{"8.3x TLC", "0.46x tlx"}},
		}},
		{"pogo verify", "seconds: shorter is better", []string{"TLAPS", "pogo"}, " s", []row{
			{"All 37 proofs", []float64{1051, 176}, []string{"6.0x"}}, {"tcp", []float64{535.4, 70.2}, []string{"7.6x"}},
			{"Paxos (BPConProof)", []float64{150.6, 8.11}, []string{"19x"}}, {"EWD840", []float64{1.23, 7.56}, []string{"0.16x"}},
		}},
	}
)

func bench(t theme) string {
	var b strings.Builder
	const width, height, inner = 1200, 651.0, 522.0
	canvasWide(&b, t, width, height+40, "pogo beside P and TLA+", "Left, seconds taken by P and pogo on P's tutorials: pogo is 9.4 to 790 times faster at checking, and 2.8 to 30 times faster at proving. Right, TLA+: on five protocols, pogo searches 7.6 to 200 times faster than TLC; it is 2.6 to 72 times faster than tlx on four, and 2.2 times slower on the largest. pogo proves 37 examples in 176 seconds where TLAPS takes 1,051, but TLAPS is 6 times faster on EWD840.", "")
	fills := map[string]string{"P": t.dim, "TLAPS": t.dim, "TLC": t.dim, "tlx": t.mid, "pogo": t.brand}
	text := func(x, y, size float64, font, fill, extra, words string) {
		fmt.Fprintf(&b, `<text class="%s" x="%g" y="%g" font-size="%g" fill="%s"%s>%s</text>`, font, x, y, size, fill, extra, words)
	}
	side := func(x float64, title, what string, parts []against) {
		fmt.Fprintf(&b, `<rect x="%g" y="20" width="%g" height="%g" rx="12" fill="%s" stroke="%s"/>`, x, inner+48, height, t.card, t.line)
		text(x+24, 54, 20, "s", t.text, bold, title)
		text(x+24+inner, 54, 14.5, "s", t.dim, right, what)
		y := 70.0
		for _, p := range parts {
			fmt.Fprintf(&b, `<path d="M%g %gH%g" stroke="%s"/>`, x+24, y, x+24+inner, t.line)
			text(x+24, y+27, 16, "m", t.brand, bold, p.cmd)
			text(x+24+float64(len(p.cmd))*9.6+12, y+27, 13.5, "s", t.dim, "", p.what)
			kx := x + 24 + inner
			for i := len(p.tools) - 1; i >= 0; i-- {
				kx -= float64(len(p.tools[i])) * 8
				text(kx, y+27, 13.5, "s", t.text, "", p.tools[i])
				kx -= 14
				fmt.Fprintf(&b, `<rect x="%g" y="%g" width="10" height="10" rx="2" fill="%s"/>`, kx, y+17, fills[p.tools[i]])
				kx -= 9
			}
			y += 52
			for _, r := range p.rows {
				most := slices.Max(r.n) // a scale for each row, so a short one shows who is faster too
				text(x+24, y, 14.5, "s", t.text, ` font-weight="600"`, r.name)
				for j, n := range r.n {
					w, by := max(340*n/most, 2), y+6+float64(j)*12
					fmt.Fprintf(&b, `<rect x="%g" y="%g" width="%.1f" height="9" rx="2" fill="%s"/>`, x+24, by, w, fills[p.tools[j]])
					text(x+24+w+6, by+8.6, 11.5, "m", t.dim, "", number(n)+p.unit)
				}
				fill := func(s string) string { // dim where pogo is the slower one
					if strings.HasPrefix(s, "0") {
						return t.dim
					}
					return t.good
				}
				if len(r.says) == 1 {
					text(x+24+inner, y+17, 21, "m", fill(r.says[0]), bold+right, r.says[0])
				} else {
					for j, s := range r.says {
						text(x+24+inner, y+14+float64(j)*19, 15, "m", fill(s), bold+right, s)
					}
				}
				y += 25 + float64(len(r.n))*12
			}
			y -= 7
		}
	}
	side(20, "Against P", "P's tutorials, 8 workers", againstP)
	side(610, "Against TLA+", "the same protocols and sizes, 8 workers", againstTLA)
	b.WriteString("</svg>\n")
	return b.String()
}

// number is n in 3 digits, or whole with a comma in its thousands.
func number(n float64) string {
	if n >= 1000 {
		return fmt.Sprintf("%d,%03d", int(n)/1000, int(n)%1000)
	}
	return fmt.Sprintf("%.3g", n)
}

// ---- how check and verify work ----

const (
	cardW, cardGap = 195.0, 26.0
	margin         = 21.0
)

func colX(c int) float64 { return margin + float64(c)*(cardW+cardGap) }

// canvas starts a picture h high; css adds to the fonts.
func canvas(b *strings.Builder, t theme, h int, title, label, css string) {
	canvasWide(b, t, 900, h, title, label, css)
}

func canvasWide(b *strings.Builder, t theme, w, h int, title, label, css string) {
	fmt.Fprintf(b, `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d" role="img" aria-label="%s"><title>%s</title><style>%s</style><rect width="%d" height="%d" rx="16" fill="%s"/>`,
		w, h, w, h, label, title, fonts+css, w, h, t.bg)
}

// card is a box in column c with a title and lines of text.
func card(b *strings.Builder, t theme, c int, y, h float64, edge, title string, lines ...string) {
	x := colX(c)
	fmt.Fprintf(b, `<rect x="%g" y="%g" width="%g" height="%g" rx="10" fill="%s" stroke="%s"/>`, x, y, cardW, h, t.card, edge)
	fmt.Fprintf(b, `<text class="s" x="%g" y="%g" font-size="15" font-weight="700" fill="%s">%s</text>`, x+16, y+28, t.text, title)
	for i, l := range lines {
		fmt.Fprintf(b, `<text class="s" x="%g" y="%g" font-size="12" fill="%s">%s</text>`, x+16, y+50+float64(i)*18, t.dim, l)
	}
}

// next joins column c to c+1 at height y.
func next(b *strings.Builder, t theme, c int, y float64) {
	x := colX(c) + cardW
	fmt.Fprintf(b, `<path d="M%g %gH%g M%g %gl5 5l-5 5" fill="none" stroke="%s" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/>`,
		x+5, y, x+cardGap-6, x+cardGap-11, y-5, t.brand)
}

func heading(b *strings.Builder, t theme, y float64, s string) {
	fmt.Fprintf(b, `<text class="s" x="%g" y="%g" font-size="13" font-weight="700" fill="%s">%s</text>`, margin, y, t.brand, s)
}

func howCheck(t theme) string {
	var b strings.Builder
	canvas(&b, t, 268, "How pogo check works", "Your .p files are parsed and type checked into a program. Workers run it in pogo's interpreter, a schedule each, and pogo reports ok or a bug with its seed and trace.", "")
	const y, h = 24.0, 220.0
	card(&b, t, 0, y, h, t.line, "Your .p files", "machines, specs and tests")
	card(&b, t, 1, y, h, t.line, "Program", "parsed and type checked,", "kept in memory:", "no C#, nothing compiled")
	card(&b, t, 2, y, h, t.brand, "Workers", "each runs schedule after", "schedule in the interpreter")
	card(&b, t, 3, y, h, t.line, "Result", "the same seed gives the", "same schedule again")
	for c := range 3 {
		next(&b, t, c, y+h/2)
	}
	code := func(c int, y float64, fill string, lines ...string) {
		for i, l := range lines {
			fmt.Fprintf(&b, `<text class="m" x="%g" y="%g" font-size="12" fill="%s">%s</text>`, colX(c)+16, y+float64(i)*19, fill, l)
		}
	}
	code(0, 150, t.text, "machine Bank { … }", "machine Shop { … }", "test oneOrder …")
	code(1, 150, t.text, "Bank: 1 state", "Shop: 1 state", "oneOrder: Shop, Bank")
	// a lane per worker: each square is a step, its shade the machine that took it
	for w, steps := range []string{"abaabbab", "aabbabab", "abbabaax"} {
		ly := 124 + float64(w)*39
		fmt.Fprintf(&b, `<text class="s" x="%g" y="%g" font-size="11" fill="%s">schedule %d</text>`, colX(2)+16, ly, t.dim, w+1)
		for i, s := range steps {
			fill := map[rune]string{'a': t.brand, 'b': t.dim, 'x': t.bad}[s]
			fmt.Fprintf(&b, `<rect x="%g" y="%g" width="16" height="16" rx="4" fill="%s"/>`, colX(2)+16+float64(i)*20.5, ly+6, fill)
		}
	}
	code(3, 150, t.good, "ok", "no bug in 1,000")
	code(3, 202, t.bad, "BUG", "seed and trace file")
	b.WriteString("</svg>\n")
	return b.String()
}

func howVerify(t theme) string {
	var b strings.Builder
	canvas(&b, t, 424, "How pogo verify works", "When pogo is built, the cvc5 release is downloaded, checked, compressed and embedded in the binary. When you run pogo verify, your program becomes one question per step, cvc5 processes unpacked from the binary answer them, and pogo reports the verdict.", "")
	heading(&b, t, 32, "When pogo is built")
	const y1, h1 = 46.0, 108.0
	card(&b, t, 0, y1, h1, t.line, "cvc5 1.5.0 release", "one for each OS and CPU,", "from cvc5's GitHub page")
	card(&b, t, 1, y1, h1, t.line, "Checked", "its SHA-256 must be the one", "in pogo's source; then", "compressed: 22 MB to 9 MB")
	card(&b, t, 2, y1, h1, t.brand, "Inside the pogo binary", "embedded by the Go", "compiler, with its hash")
	next(&b, t, 0, y1+h1/2)
	next(&b, t, 1, y1+h1/2)

	const y2, h2 = 236.0, 164.0
	heading(&b, t, y2-14, "When you run pogo verify")
	x := colX(2) + cardW/2
	fmt.Fprintf(&b, `<path d="M%g %gV%g M%g %gl5 5l5 -5" fill="none" stroke="%s" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/>`, x, y1+h1+5, y2-7, x-5, y2-12, t.brand)
	fmt.Fprintf(&b, `<text class="s" x="%g" y="%g" font-size="12.5" fill="%s">unpacked once, checked every run:</text><text class="m" x="%g" y="%g" font-size="12" fill="%s">~/.cache/pogo/cvc5-…/pogo-cvc5</text>`,
		x+14, y1+h1+33, t.dim, x+14, y1+h1+51, t.text)
	card(&b, t, 0, y2, h2, t.line, "Your .p files", "machines and invariants,", "read by the same parser as", "pogo check")
	card(&b, t, 1, y2, h2, t.line, "Questions", "one set per step:", "“the rules hold before it.", "Can one break after it?”", "", "written in SMT-LIB, the", "language solvers read")
	card(&b, t, 2, y2, h2, t.brand, "cvc5 processes", "a new one per question,", "several at once")
	card(&b, t, 3, y2, h2, t.line, "Verdict")
	for c := range 3 {
		next(&b, t, c, y2+h2/2)
	}
	for i := range 3 {
		px := colX(2) + 16 + float64(i)*56
		fmt.Fprintf(&b, `<rect x="%g" y="%g" width="50" height="30" rx="6" fill="%s"/><text class="m" x="%g" y="%g" font-size="12" fill="%s" text-anchor="middle">cvc5</text>`, px, y2+88, t.track, px+25, y2+107, t.text)
	}
	fmt.Fprintf(&b, `<text class="s" x="%g" y="%g" font-size="12" fill="%s">over stdin and stdout</text>`, colX(2)+16, y2+142, t.dim)
	for i, v := range []struct{ says, means, fill string }{{"unsat", "no: it's proved", t.good}, {"sat", "yes: not proved", t.bad}, {"unknown", "cvc5 gave up", t.dim}} {
		vy := y2 + 54 + float64(i)*38
		fmt.Fprintf(&b, `<text class="m" x="%g" y="%g" font-size="12.5" font-weight="700" fill="%s">%s</text><text class="s" x="%g" y="%g" font-size="12.5" fill="%s">%s</text>`,
			colX(3)+16, vy, v.fill, v.says, colX(3)+16, vy+16, t.dim, v.means)
	}
	b.WriteString("</svg>\n")
	return b.String()
}

// ---- the README's animated explainers ----

// A scene is an animation that loops. Without animations its plain attributes show, so what isn't
// part of the last frame gets opacity 0 there.
type scene struct {
	b, css    strings.Builder
	t         theme
	loop, end float64           // seconds; end is when the last frame fades
	classes   map[string]string // by keyframes
}

func newScene(t theme, loop float64) *scene {
	return &scene{t: t, loop: loop, end: loop - .7, classes: map[string]string{}}
}

func (s *scene) pct(at float64) string { return pctOf(at, s.loop) }

func (s *scene) class(frames string) string {
	name, ok := s.classes[frames]
	if !ok {
		name = fmt.Sprintf("a%d", len(s.classes)+1)
		s.classes[frames] = name
		fmt.Fprintf(&s.css, "@keyframes %s{%s}.%s{animation:%s %gs linear infinite}", name, frames, name, name, s.loop)
	}
	return name
}

// group shows what draw writes from `from` to `to` seconds.
func (s *scene) group(from, to float64, draw func()) {
	c := s.class(fade(s.loop, from, to))
	hidden := ` opacity="0"`
	if to == s.end {
		hidden = ""
	}
	fmt.Fprintf(&s.b, `<g class="%s"%s>`, c, hidden)
	draw()
	s.b.WriteString("</g>")
}

func (s *scene) box(x, y, w, h, r float64, fill, edge string) {
	fmt.Fprintf(&s.b, `<rect x="%g" y="%g" width="%g" height="%g" rx="%g" fill="%s" stroke="%s"/>`, x, y, w, h, r, fill, edge)
}

func (s *scene) text(x, y, size float64, font, fill, extra, words string) {
	fmt.Fprintf(&s.b, `<text class="%s" x="%g" y="%g" font-size="%g" fill="%s"%s>%s</text>`, font, x, y, size, fill, extra, words)
}

func (s *scene) path(d, stroke string, width float64, extra string) {
	fmt.Fprintf(&s.b, `<path d="%s" fill="none" stroke="%s" stroke-width="%g" stroke-linecap="round" stroke-linejoin="round"%s/>`, d, stroke, width, extra)
}

func (s *scene) circle(x, y, r float64, fill string) {
	fmt.Fprintf(&s.b, `<circle cx="%g" cy="%g" r="%g" fill="%s"/>`, x, y, r, fill)
}

func (s *scene) tick(x, y float64) {
	s.circle(x, y, 11, s.t.good)
	s.path(fmt.Sprintf("M%g %gl4 4l7 -8", x-5.5, y+.5), s.t.card, 2.5, "")
}

func (s *scene) cross(x, y float64) {
	s.circle(x, y, 11, s.t.bad)
	s.path(fmt.Sprintf("M%g %gl8 8m0 -8l-8 8", x-4, y-4), s.t.card, 2.5, "")
}

func (s *scene) svg(h int, title, label string) string {
	s.css.WriteString(reducedMotion)
	var out strings.Builder
	canvas(&out, s.t, h, title, label, s.css.String())
	return out.String() + s.b.String() + "</svg>\n"
}

const (
	bold  = ` font-weight="700"`
	right = ` text-anchor="end"`
	mid   = ` text-anchor="middle"`
)

// howP plays the README's shop: two machines, an inbox, and the event that arrives twice.
func howP(t theme) string {
	s := newScene(t, 19)
	const (
		shopX, inX, bankX  = 20.0, 335.0, 590.0
		shopW, inW, bankW  = 290.0, 230.0, 290.0
		top, h             = 20.0, 216.0
		line1, lineH, slot = 116.0, 25.0, 124.0
	)
	at := []float64{.3, 3.7, 7.1, 10.5, 14.1} // when each step of the story starts
	until := func(i int) float64 {
		if i+1 == len(at) {
			return s.end
		}
		return at[i+1] - .4
	}
	mark := func(from, to, x, w float64, line, lines int, fill string) {
		s.group(from, to, func() {
			fmt.Fprintf(&s.b, `<rect x="%g" y="%g" width="%g" height="%g" rx="5" fill="%s" opacity=".22"/>`, x+12, line1+float64(line)*lineH-17, w-24, float64(lines)*lineH, fill)
		})
	}
	code := func(x float64, lines ...string) {
		for i, l := range lines {
			indent := float64(len(l)-len(strings.TrimLeft(l, " "))) * 8
			s.text(x+20+indent, line1+float64(i)*lineH, 13.5, "m", t.text, "", strings.TrimLeft(l, " "))
		}
	}
	machine := func(x, w float64, name, state string) {
		s.box(x, top, w, h, 12, t.card, t.line)
		s.text(x+20, top+33, 18, "m", t.brand, bold, name)
		s.text(x+20, top+54, 12.5, "s", t.dim, "", "a machine, in state "+state)
	}

	machine(shopX, shopW, "Shop", "Paying")
	mark(at[0]+.2, until(0), shopX, shopW, 0, 1, t.brand)
	mark(at[1], until(1), shopX, shopW, 1, 1, t.brand)
	mark(at[3], until(3), shopX, shopW, 2, 2, t.brand)
	code(shopX, "bank = new Bank();", "send bank, eCharge;", "if (/* receipt lost */)", "  send bank, eCharge;")

	// an eCharge: out of the shop, into the inbox, on to the bank; returns when it gets there
	event := func(send, take float64) float64 {
		const w = 96.0
		x := inX + (inW-w)/2
		there := take + .9
		c := s.class(fmt.Sprintf("0%%,%s{opacity:0;transform:translateX(-190px)}%s{opacity:1;transform:translateX(-170px)}%s,%s{opacity:1;transform:translateX(0)}%s{opacity:1;transform:translateX(170px)}%s,100%%{opacity:0;transform:translateX(190px)}",
			s.pct(send), s.pct(send+.2), s.pct(send+1.1), s.pct(take), s.pct(there), s.pct(there+.2)))
		fmt.Fprintf(&s.b, `<g class="%s" opacity="0">`, c)
		s.box(x, slot-16, w, 32, 16, t.brand, t.brand)
		s.text(x+w/2, slot+5, 14, "m", t.card, bold+mid, "eCharge")
		s.b.WriteString("</g>")
		return there
	}
	made := at[0] + 1
	s.group(made, s.end, func() {
		s.box(inX, top+60, inW, 96, 12, t.track, t.line)
		s.text(inX+inW/2, top+48, 13.5, "s", t.dim, mid, "the bank's inbox")
		machine(bankX, bankW, "Bank", "Open")
	})
	first, second := event(at[1]+.6, at[2]-.1), event(at[3]+1.1, at[4]-.3)
	mark(first+.1, until(2), bankX, bankW, 1, 1, t.brand)
	mark(second+.1, s.end, bankX, bankW, 2, 1, t.bad)
	s.group(made, s.end, func() {
		code(bankX, "on eCharge do {", "  charges = charges + 1;", "  assert charges &lt;= 1;", "}")
		s.text(bankX+bankW-20, top+33, 13, "m", t.dim, right+` dx="-16"`, "charges =")
	})
	count := func(from, to float64, n, fill string) {
		s.group(from, to, func() { s.text(bankX+bankW-20, top+33, 16, "m", fill, bold+right, n) })
	}
	count(made, first, "0", t.text)
	count(first+.3, second-.3, "1", t.text)
	count(second, s.end, "2", t.bad)

	for i, say := range []struct{ what, more, fill string }{
		{"The shop starts, and makes a bank.", "A P program is a set of machines. Each has its own variables and its own inbox.", t.brand},
		{"The shop sends the bank an event.", "It waits in the bank's inbox, and the shop goes on without waiting for an answer.", t.brand},
		{"The bank takes the event and runs its handler.", "The customer is charged once, as it should be.", t.brand},
		{"The receipt gets lost, so the shop sends the event again.", "Losing it is one of the choices pogo makes: it's rare, but it can happen.", t.brand},
		{"The bank charges the customer again. The assert is false: a bug.", "pogo stops here, and lists the steps that led to it.", t.bad},
	} {
		s.group(at[i], until(i), func() {
			s.circle(38, 270, 14, say.fill)
			s.text(38, 275, 14, "s", t.card, bold+mid, fmt.Sprint(i+1))
			s.text(64, 268, 15.5, "s", t.text, bold, say.what)
			s.text(64, 290, 14, "s", t.dim, "", say.more)
		})
	}
	return s.svg(312, "How a P program runs", "A shop makes a bank and sends it an event, which waits in the bank's inbox. The bank takes it and charges the customer once. The receipt gets lost, the shop sends the event again, and the bank charges twice: a bug.")
}

// howSearch walks one tree of choices twice: at random, and every branch in turn.
func howSearch(t theme) string {
	s := newScene(t, 14)
	const (
		depth  = 3
		leaves = 1 << depth
		bug    = 5 // the leaf with the bug
		y0, dy = 92.0, 46.0
	)
	node := func(x float64, level, i int) (float64, float64) {
		under := leaves >> level // the leaves below one node
		return x + 18 + 48*float64(under)*(float64(i)+.5), y0 + float64(level)*dy
	}
	route := func(x float64, leaf int) string {
		d, cmd := "", "M"
		for level := range depth + 1 {
			nx, ny := node(x, level, leaf>>(depth-level))
			d += fmt.Sprintf("%s%g %g", cmd, nx, ny)
			cmd = "L"
		}
		return d
	}
	panel := func(x float64, cmd, what string) {
		s.box(x, 20, 420, 352, 12, t.card, t.line)
		s.text(x+24, 55, 19, "m", t.brand, bold, cmd)
		s.text(x+396, 55, 14, "s", t.dim, right, what)
		tree := ""
		for leaf := range leaves {
			tree += route(x, leaf)
		}
		s.path(tree, t.dot, 2, "")
		for level := range depth + 1 {
			for i := range 1 << level {
				nx, ny := node(x, level, i)
				s.circle(nx, ny, 5.5, t.dot)
			}
		}
		s.path(fmt.Sprintf("M%g 290H%g", x+24, x+396), t.line, 1, "")
		s.text(x+24, 313, 14.5, "m", t.dim, "", "$ "+cmd)
	}
	// walk draws one run from the start to its leaf, which then keeps its colour; returns when it gets there
	walk := func(x float64, leaf int, at, took float64, fill string) float64 {
		there := at + took*.6
		c := s.class(fmt.Sprintf("0%%,%s{stroke-dashoffset:1;opacity:0}%s{stroke-dashoffset:1;opacity:1}%s{stroke-dashoffset:0;opacity:1}%s,100%%{stroke-dashoffset:0;opacity:0}",
			s.pct(at), s.pct(at+.02), s.pct(at+took*.7), s.pct(at+took)))
		s.path(route(x, leaf), t.brand, 3.5, fmt.Sprintf(` class="%s" pathLength="1" stroke-dasharray="1" opacity="0"`, c))
		s.group(there, s.end, func() {
			nx, ny := node(x, depth, leaf)
			s.circle(nx, ny, 8, fill)
		})
		return there
	}
	const l, r = 20.0, 460.0
	panel(l, "pogo check", "picks at random")
	panel(r, "pogo check -x", "takes every branch")
	for i, leaf := range []int{1, 6, 3, 0} {
		walk(l, leaf, 1+float64(i)*1.5, 1.4, t.good)
	}
	for leaf := range bug {
		walk(r, leaf, 1+float64(leaf)*1.1, 1, t.good)
	}
	found := walk(r, bug, 1+bug*1.1, 1, t.bad)
	s.group(found+.5, s.end, func() {
		nx, ny := node(l, depth, bug)
		fmt.Fprintf(&s.b, `<circle cx="%g" cy="%g" r="10" fill="none" stroke="%s" stroke-width="2.5"/>`, nx, ny, t.bad)
	})
	s.text(l+24, 264, 12.5, "s", t.dim, "", "At each fork pogo decides what happens next:")
	s.text(l+24, 280, 12.5, "s", t.dim, "", "which machine moves, or what choose() gives.")
	s.text(r+24, 264, 12.5, "s", t.dim, "", "Each way down is one schedule: a run from start to end.")

	// what's under the command: first how it goes, then what it says
	lines := func(x float64, how, says, fill, means string) {
		s.group(.4, found, func() { s.text(x+24, 357, 14, "s", t.dim, "", how) })
		s.group(found+.4, s.end, func() {
			s.text(x+24, 335, 14.5, "m", fill, "", says)
			s.text(x+24, 357, 14, "s", t.dim, "", means)
		})
	}
	lines(l, "Quick, and works for programs of any size.", "ok  no bug", t.good, "The bug is in a schedule it didn't try.")
	lines(r, "One branch after the other, until none is left.", "BUG  customer charged twice", t.bad, "It can't miss one, if the program is small enough.")
	return s.svg(392, "How pogo check searches", "A program's runs form a tree of choices. pogo check follows random branches, and can miss the one with the bug. pogo check -x follows every branch in turn, and finds it.")
}

// howProof shows the two questions of a proof by induction, and why they cover every run.
func howProof(t theme) string {
	s := newScene(t, 18)
	const (
		fixed  = 8.0
		chain  = 11.2
		states = 13
	)
	s.box(20, 20, 270, 196, 12, t.card, t.line)
	s.text(40, 50, 16, "s", t.text, bold, "1. Does it start out true?")
	s.text(40, 72, 13.5, "s", t.dim, "", "The rule: charges &lt;= 1")
	s.box(40, 100, 130, 44, 8, t.track, t.line)
	s.text(105, 127, 14, "m", t.text, mid, "charges = 0")
	s.group(1.6, s.end, func() {
		s.tick(196, 122)
		s.text(40, 184, 14, "s", t.good, "", "Yes, every bank starts at 0.")
	})

	s.box(310, 20, 570, 196, 12, t.card, t.line)
	s.text(330, 50, 16, "s", t.text, bold, "2. Can any step make it false?")
	s.group(.3, fixed-.4, func() { s.text(860, 50, 13.5, "s", t.dim, right, "before the fix") })
	s.group(fixed, s.end, func() { s.text(860, 50, 13.5, "s", t.brand, right, "after the fix") })
	s.text(330, 72, 13.5, "s", t.dim, "", "Take a state where the rule holds, and do one step.")
	s.group(3, s.end, func() {
		s.box(330, 100, 130, 44, 8, t.track, t.line)
		s.text(395, 127, 14, "m", t.text, mid, "charges = 1")
	})
	arrow := func() {
		s.path("M474 122H664M658 116l6 6l-6 6", t.brand, 2, "")
		s.text(568, 112, 13, "m", t.brand, mid, "Bank takes eCharge")
	}
	after := func(from, to float64, n string, sign func(x, y float64), fill, says string) {
		s.group(from, to, arrow)
		s.group(from+.6, to, func() {
			s.box(678, 100, 130, 44, 8, t.track, fill)
			s.text(743, 127, 14, "m", t.text, mid, "charges = "+n)
			sign(836, 122)
			s.text(330, 184, 14, "s", fill, "", says)
		})
	}
	after(3.8, fixed-.4, "2", s.cross, t.bad, "Yes, this one can: the customer is charged twice.")
	after(fixed+.4, s.end, "1", s.tick, t.good, "No, and pogo asks this for every step, from every such state.")

	s.box(20, 236, 860, 116, 12, t.card, t.line)
	x := func(i int) float64 { return 48 + float64(i)*62 }
	s.path(fmt.Sprintf("M%g 272H%g", x(0), x(states-1)), t.dot, 2, "")
	s.path(fmt.Sprintf("M%g 272H%g", x(states-1)+14, x(states-1)+44), t.dot, 2.5, ` stroke-dasharray="0.1 9"`)
	for i := range states {
		s.circle(x(i), 272, 9, t.dot)
	}
	for i := range states {
		from := chain + float64(i)*.28
		if i == 0 {
			from = 1.8
		}
		s.group(from, s.end, func() { s.circle(x(i), 272, 9, t.good) })
	}
	s.group(.3, chain-.4, func() {
		s.text(40, 312, 14.5, "s", t.text, bold, "A run goes from state to state, and can go on for ever.")
		s.text(40, 334, 14, "s", t.dim, "", "No tool can try them all, so pogo asks two questions instead.")
	})
	s.group(chain, s.end, func() {
		s.text(40, 312, 14.5, "s", t.text, bold, "True at the start, and no step makes it false: so it's always true.")
		s.text(40, 334, 14, "s", t.dim, "", "However long the run is, and however many shops and banks there are.")
	})
	return s.svg(372, "How pogo verify proves a rule", "pogo verify asks two questions: is the rule true at the start, and can any step make it false? If it starts true and no step breaks it, it is true in every state of every run.")
}

// howWorkflow books the seat of docs/workflow.md: the assistant models the code, pogo finds the bug, and once the
// code is fixed the model follows and is checked again.
func howWorkflow(t theme) string {
	s := newScene(t, 23)
	const (
		y, h   = 24.0, 212.0
		panelY = y + h + 22
		rowH   = 36.0
	)
	// when each card has its turn; until the next one starts
	const (
		code1, model1, check1, fix1 = .4, 2.8, 6, 10
		code2, model2, check2       = 13, 15, 17
		bug, proven                 = check1 + 2.6, check2 + 2.6
	)
	card(&s.b, t, 0, y, h, t.line, "1. Your code", "in any language")
	card(&s.b, t, 1, y, h, t.line, "2. Model", "your AI assistant writes it")
	card(&s.b, t, 2, y, h, t.line, "3. Check", "pogo tries every order")
	card(&s.b, t, 3, y, h, t.line, "4. Fix", "your assistant explains it")
	for c := range 3 {
		next(&s.b, t, c, y+h/2)
	}
	turn := func(c int, from, to float64) {
		s.group(from, min(to-.25, s.end), func() {
			fmt.Fprintf(&s.b, `<rect x="%g" y="%g" width="%g" height="%g" rx="10" fill="none" stroke="%s" stroke-width="3"/>`, colX(c), y, cardW, h, t.brand)
		})
	}
	turn(0, code1, model1)
	turn(1, model1, check1)
	turn(2, check1, fix1)
	turn(3, fix1, code2)
	turn(0, code2, model2)
	turn(1, model2, check2)
	turn(2, check2, s.loop)

	// 1: read the seat, then save it; the fix is in the last line
	x := colX(0) + 16
	for i, l := range []string{"owner := get(seat)", `if owner != "" {`, "  return taken", "}"} {
		words := strings.TrimLeft(l, " ")
		s.text(x+float64(len(l)-len(words))*7.2, 108+float64(i)*22, 12, "m", t.text, "", words)
	}
	s.group(code1, code2, func() { s.text(x, 196, 12, "m", t.text, "", "set(seat, user)") })
	s.group(code2+.5, s.end, func() { s.text(x, 196, 12, "m", t.good, bold, "setIfFree(seat, user)") })

	// 2: what you ask for, and what comes back: two requests, a database and the rule
	x = colX(1) + 16
	s.group(model1+.3, s.end, func() {
		s.box(colX(1)+12, 86, cardW-24, 46, 8, t.track, t.brand)
		s.text(x+6, 105, 12, "s", t.text, "", "Model this in P, and")
		s.text(x+6, 122, 12, "s", t.text, "", "check it with pogo.")
	})
	s.group(model1+1.4, s.end, func() {
		for i, name := range []string{"A", "DB", "B"} {
			cx := x + 18 + float64(i)*63
			fmt.Fprintf(&s.b, `<circle cx="%g" cy="162" r="17" fill="%s" stroke="%s" stroke-width="1.5"/>`, cx, t.track, t.dim)
			s.text(cx, 166.5, 12, "m", t.text, mid, name)
		}
		s.path(fmt.Sprintf("M%g 162h20m-6 -5l6 5l-6 5", x+40), t.dim, 1.6, "")
		s.path(fmt.Sprintf("M%g 162h-20m6 -5l-6 5l6 5", x+122), t.dim, 1.6, "")
		s.text(x, 203, 12, "s", t.text, bold, "Rule: one owner per seat")
	})
	s.group(model1+1.4, model2, func() { s.text(x, 221, 12, "s", t.dim, "", "DB saves what it's sent") })
	s.group(model2+.5, s.end, func() { s.text(x, 221, 12, "s", t.good, bold, "DB saves if still free") })

	// 3: the order that breaks the rule, and the same one after the fix
	x = colX(2) + 16
	order := func(from, to float64, last, says, fill string, sign func(x, y float64)) {
		for i, l := range []string{"A reads: free", "B reads: free", "A saves", last} {
			s.group(from+.5+float64(i)*.5, to, func() { s.text(x, 108+float64(i)*22, 13, "m", t.text, "", l) })
		}
		s.group(from+2.6, to, func() {
			sign(x+11, 205)
			s.text(x+30, 210, 13.5, "s", fill, bold, says)
		})
	}
	order(check1, check2-.3, "B saves", "two owners", t.bad, s.cross)
	order(check2, s.end, "B is told: taken", "every order is fine", t.good, s.tick)

	// 4: the bug, in words about the code
	s.group(fix1+.4, s.end, func() {
		for i, l := range []string{"Both requests see a", "free seat, so both", "save it.", "", "Save it only if it's", "still free."} {
			s.text(colX(3)+16, 108+float64(i)*19, 13, "s", t.text, "", l)
		}
	})

	// what pogo says, why, and what to do
	s.box(margin, panelY, 900-2*margin, 196, 10, t.card, t.line)
	s.text(margin+16, panelY+28, 15, "s", t.text, bold, "What pogo says decides what comes next")
	for i, r := range []struct {
		says, why, then, fill string
		from, to              float64
	}{
		{"BUG", "your code can do that", "fix the code, then the model", t.bad, bug, model2},
		{"BUG", "your code can't do that", "correct the model", t.dim, 0, 0},
		{"stopped before the end", "too many orders to try them all", "make the model smaller", t.dim, 0, 0},
		{"proven", "no order breaks the rule", "done, until the code changes", t.good, proven, s.loop},
	} {
		ry := panelY + 42 + float64(i)*rowH
		if r.to > 0 {
			s.group(r.from, min(r.to-.1, s.end), func() {
				fmt.Fprintf(&s.b, `<rect x="%g" y="%g" width="%g" height="%g" rx="7" fill="%s" opacity=".18"/>`, margin+8, ry, 900-2*margin-16, rowH-3, r.fill)
			})
		}
		s.text(margin+20, ry+22, 13.5, "m", r.fill, bold, r.says)
		s.text(margin+270, ry+22, 14, "s", t.dim, "", r.why)
		s.text(margin+540, ry+22, 14, "s", t.text, bold, r.then)
	}
	return s.svg(478, "Working with pogo", "You write code that books a seat. Your AI assistant models it in P. pogo finds an order of events in which two users get the same seat. Your assistant explains it, you fix the code, the model follows, and pogo finds no order that breaks the rule.")
}
