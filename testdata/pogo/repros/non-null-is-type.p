event eGo;
event eStep;
machine Car { start state S { ignore eGo; } }
machine Hall {
    var cars: set[Car];
    var pos: map[Car, int];
    start state S {
        on eStep do {
            var c: Car;
            var best: Car;
            var found: bool;
            foreach (c in cars)
                invariant found ==> best in cars && best != default(Car);
            {
                if (!found || pos[c] < pos[best]) {
                    best = c;
                    found = true;
                }
            }
            if (found) {
                send best, eGo;
            }
        }
    }
}
init-condition forall (h: Hall) :: h.cars == default(set[Car]);
Lemma l {
    invariant go_to: forall (e: eGo, m: machine) :: sent e && e targets m ==> m is Car;
    invariant known: forall (h: Hall, c: Car) :: c in h.cars ==> c in h.pos;
    invariant real: forall (h: Hall) :: !(default(Car) in h.cars);
}
Proof P { prove l; }
