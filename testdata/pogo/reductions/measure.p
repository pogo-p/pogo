// A measure proves that a spec cools. Its numbers, compared from the first on and never below 0, can't go down for ever, so a run that never
// cools has a last step that changes one. After that a hot state has a message that fits, and by the rule it stays one and isn't taken. Here
// is why that can't be: each step of its machine brings it nearer, and no step of another puts it back. The scheduler lets the machine go on
// again and again, as it always can, and no handler of it runs for ever.
type tMsg;
type tState;
pure takes(s: tState, g: tMsg): bool; // in s the machine doesn't defer g, or its receive waits for it

// The place of the first message that the machine takes in s, if there is one
pure first(s: tState, q: seq[tMsg]): int;
axiom forall (s: tState, q: seq[tMsg], i: int) :: 0 <= i && i < sizeof(q) && takes(s, q[i]) ==>
  0 <= first(s, q) && first(s, q) <= i && takes(s, q[first(s, q)]);

// The entry of s may go to t. After the last change none goes to a state that entries alone lead back from, so they have an end
pure leads(s: tState, t: tState): bool;
pure left(s: tState): int; // the most entries in a row from s
axiom forall (s: tState) :: left(s) >= 1;
axiom forall (s: tState, t: tState) :: leads(s, t) ==> left(t) < left(s);

// The machine in any state, its entry yet to run or not, with the message that fits at any place, and what a step makes of it
pure inbox(): seq[tMsg];
pure fits(): tMsg;
pure place(): int;
pure before(): tState;
pure entering(): bool;
pure after(): tState;
pure more(): tMsg;
axiom 0 <= place() && place() < sizeof(inbox()) && inbox()[place()] == fits() && takes(before(), fits());
axiom takes(after(), fits()); // a message that fits can still be taken

machine Step {
  start state S {
    entry {
      var s: tState;
      var box: seq[tMsg];
      var at: int;
      var rows: int; // entries that may still run before it takes a message
      var own: bool;
      var i: int;
      s = before();
      box = inbox();
      at = place();
      rows = 0;
      if (entering()) { rows = left(s); }
      own = $;
      if (own && entering()) {
        rows = 0;
        if ($) { // a goto
          assume leads(s, after());
          s = after();
          rows = left(s);
        }
      } else if (own) {
        i = first(s, box);
        assert 0 <= i && i <= at; // it has one to take, if need be this one
        assume i != at;           // taking a message that fits lowers a number
        box -= (i);
        at = at - 1;
        s = after();
        if ($) { rows = left(s); }
      }
      if ($) { box += (sizeof(box), more()); } // by it or another
      assert 0 <= at && at < sizeof(box) && box[at] == fits() && takes(s, box[at]) && rows >= 0;
      if (own) {
        assert at < place() || at == place() && entering() && rows < left(before());
      } else {
        assert at == place() && (entering() ==> rows == left(before()));
      }
    }
  }
}

Proof {
  prove default;
}
