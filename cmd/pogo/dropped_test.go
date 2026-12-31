package main

import "testing"

// TestVerifyDroppedMessages: a message that a state ignores, or that halts the machine, is taken though no code runs.
func TestVerifyDroppedMessages(t *testing.T) {
	const handles = "defer eX;"
	proof, search := vset("strategy=proof", "timeout=2s"), vset("strategy=search", "machines=1")
	holds := func(name, old, with string) variant { return variant{name, old, with, proof, 0, "\nverified: "} }
	breaks := func(name, old, with string) variant {
		return variant{name, old, with, proof, 1, "M taking a message without a handler: invariant kept"}
	}
	runVariants(t, `
event eX; event eGo;
pure flying(e: event): bool = inflight e;
machine M {
  start state S { entry { send this, eX; } defer eX; }
}
invariant kept: forall (e: eX) :: sent e ==> inflight e;
invariant noGo: forall (e: eGo) :: !(sent e);
Proof { prove kept; prove noGo; prove default using noGo; }
`, []variant{
		holds("deferred", handles, handles),
		breaks("ignored", handles, "ignore eX;"),
		{"ignored, run", handles, "ignore eX;", search, 1, "COUNTEREXAMPLE"},
		breaks("ignored in another state", handles, "defer eX; on eGo goto T; } state T { ignore eX, eGo;"),
		breaks("ignored, in a pure function", "defer eX; }\n}\ninvariant kept: forall (e: eX) :: sent e ==> inflight e;",
			"ignore eX; }\n}\ninvariant kept: forall (e: eX) :: sent e ==> flying(e);"),
		holds("ignored, another rule", "defer eX; }\n}\ninvariant kept: forall (e: eX) :: sent e ==> inflight e;",
			"ignore eX; }\n}\ninvariant kept: forall (e: eX) :: inflight e ==> sent e;"),
		holds("another ignored", handles, "defer eX; ignore eGo;"),
	})
	const defers = "defer eGo;"
	const halts, receives = "send this, halt; } defer eGo;", "send this, halt; receive { case eGo: { } } } defer eGo, halt;"
	runVariants(t, `
event eGo;
machine M { start state S { entry { send this, halt; } defer eGo; } }
invariant kept: forall (e: event) :: sent e && e is halt ==> inflight e;
invariant noGo: forall (e: eGo) :: sent e ==> false;
Proof { prove kept; prove noGo; prove default using noGo; }
`, []variant{
		breaks("halt", defers, defers),
		holds("halt deferred", defers, "defer eGo, halt;"),
		breaks("halt in a receive", halts, receives),
		{"halt, run", defers, defers, search, 1, "M(1) in S takes halt"},
		{"halt deferred, run", defers, "defer eGo, halt;", search, 1, "model-checked: what wasn't proved holds in all "},
		{"halt in a receive, run", halts, receives, search, 1, "M(1) in S receives halt"},
	})
}
