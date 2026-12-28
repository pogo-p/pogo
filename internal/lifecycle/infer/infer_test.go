package infer

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/go/ssa"
)

// TestRelay infers relay's effects from its code: the commit's guard from its dedupe insert, the shared POST
// helper reached twice with the ack's detached ctx, and the ack's //pogo:guard override on that path only.
func TestRelay(t *testing.T) {
	if testing.Short() {
		t.Skip("builds the example's dependencies")
	}
	comps, err := Load("../../../examples/relay", Auto, ".")
	if err != nil {
		t.Fatal(err)
	}
	sites := map[string]Site{}
	for _, c := range comps {
		for _, s := range c.Sites {
			sites[s.Call] = s
		}
	}
	commit := sites["(*sql.Tx).Commit"]
	if commit.Guard.Kind != "external" || !strings.Contains(commit.Guard.Why, "on conflict (id) do nothing") {
		t.Errorf("commit guard: %s: %s", commit.Guard.Kind, commit.Guard.Why)
	}
	post := sites["(*http.Client).Do POST"]
	if len(post.Reaches) != 2 || post.Guard.Kind != "none" {
		t.Fatalf("post: %+v", post)
	}
	lease, ack := post.Reaches[0], post.Reaches[1]
	if strings.Contains(strings.Join(lease.Ctx, " "), "WithoutCancel") || lease.Guard.Kind != "" {
		t.Errorf("lease reach: %+v", lease)
	}
	if !strings.Contains(strings.Join(ack.Ctx, " "), "WithoutCancel") || ack.Guard.Kind != "external" {
		t.Errorf("ack reach: %+v", ack)
	}
	if len(comps) != 1 || comps[0].Name != "main" {
		t.Errorf("want main as the one root, got %d: %v", len(comps), comps)
	}
	if !strings.Contains(strings.Join(commit.Reaches[0].Ctx, " "), "signal.NotifyContext: cancelled on SIGINT, SIGTERM") {
		t.Errorf("commit ctx: %v", commit.Reaches[0].Ctx)
	}
	if _, ok := sites["(*sql.DB).ExecContext"]; !ok {
		t.Errorf("store's schema exec not found: %v", sites)
	}
}

// TestWalk: both paths into post are found, the goroutine's ctx is traced through its closure, and the mutex shows
// as held on the path that posts under it only.
func TestWalk(t *testing.T) {
	comps, err := Load("testdata/walk", Auto, ".")
	if err != nil {
		t.Fatal(err)
	}
	if len(comps) != 1 || len(comps[0].Sites) != 1 {
		t.Fatalf("want one site: %+v", comps)
	}
	rs := comps[0].Sites[0].Reaches
	if len(rs) != 2 {
		t.Fatalf("want 2 paths, got %d: %+v", len(rs), rs)
	}
	for _, r := range rs {
		path, ctx, holds := strings.Join(r.Path, " → "), strings.Join(r.Ctx, " "), strings.Join(r.Holds, "; ")
		if !strings.Contains(ctx, "signal.NotifyContext: cancelled on SIGINT") {
			t.Errorf("%s: ctx %q", path, ctx)
		}
		switch path {
		case "main → main closure (go) → (*app).left → (*app).post":
			if !strings.HasPrefix(holds, "mutex mu locked at main.go:36 in (*app).left") {
				t.Errorf("left holds %q", holds)
			}
		case "main → (*app).right → (*app).post":
			if holds != "" {
				t.Errorf("right holds %q, want nothing", holds)
			}
		default:
			t.Errorf("unexpected path %s", path)
		}
	}
}

// TestLive: the walk enters only functions that lead to an outside call.
func TestLive(t *testing.T) {
	a, spkgs, err := load("testdata/walk", ".")
	if err != nil {
		t.Fatal(err)
	}
	live, seen := a.live(spkgs[0].Func("main"))
	names := func(m map[*ssa.Function]bool) []string {
		var out []string
		for fn := range m {
			out = append(out, name(fn))
		}
		slices.Sort(out)
		return out
	}
	if got, want := names(live), []string{"(*app).left", "(*app).post", "(*app).right", "main", "main closure"}; !slices.Equal(got, want) {
		t.Errorf("live %v, want %v", got, want)
	}
	if got := names(seen); !slices.Contains(got, "(*app).tidy") || !slices.Contains(got, "(*app).count") {
		t.Errorf("seen %v: want the dead ends reached but not live", got)
	}
}

// TestShop: the charge runs inside pay's transaction, which holds the database's only connection that the webhook
// handler needs.
func TestShop(t *testing.T) {
	if testing.Short() {
		t.Skip("builds the example's dependencies")
	}
	comps, err := Load("../../../examples/shop", Auto, ".")
	if err != nil {
		t.Fatal(err)
	}
	if len(comps) != 1 || len(comps[0].Resources) != 2 ||
		!strings.Contains(comps[0].Resources[0], "at most 1 open connection (SetMaxOpenConns at store.go:25)") {
		t.Fatalf("resources: %+v", comps)
	}
	for _, s := range comps[0].Sites {
		if s.Call != "(*http.Client).Do POST" {
			continue
		}
		if len(s.Reaches) != 2 {
			t.Fatalf("charge: want 2 paths (order, reconciler), got %d", len(s.Reaches))
		}
		for _, r := range s.Reaches {
			h := strings.Join(r.Holds, "; ")
			if !strings.Contains(h, "tx from orders.go:97 in (*shop).pay: the database's only connection and SQLite's write lock") ||
				!strings.Contains(h, "(*shop).paymentWebhook") {
				t.Errorf("%v holds %q", r.Path, h)
			}
		}
		return
	}
	t.Fatal("charge not found")
}

// TestGuardWithoutKind: a //pogo:guard that names no guard is an error at its line, not a crash.
func TestGuardWithoutKind(t *testing.T) {
	dir := t.TempDir()
	for name, text := range map[string]string{
		"go.mod":  "module bare\n\ngo 1.21\n",
		"main.go": "package main\n\nimport \"net/http\"\n\nfunc main() {\n\t//pogo:guard \n\t_, _ = http.DefaultClient.Do(nil)\n}\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	_, err := Load(dir, Auto, ".")
	if want := "main.go:6: //pogo:guard names no guard: write //pogo:guard external <why>"; err == nil || err.Error() != want {
		t.Errorf("got %v, want %s", err, want)
	}
}
