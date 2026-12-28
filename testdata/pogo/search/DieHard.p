// DieHard.tla: a 3 and a 5 gallon jug, filled, emptied and poured into each other one step at a time.

event eStep;

machine Jugs {
    var small: int;
    var big: int;

    start state Pour {
        entry { send this, eStep; }
        on eStep do {
            if ($) {
                small = 3;                      // FillSmallJug
            } else if ($) {
                big = 5;                        // FillBigJug
            } else if ($) {
                small = 0;                      // EmptySmallJug
            } else if ($) {
                big = 0;                        // EmptyBigJug
            } else if ($) {                     // SmallToBig
                if (small + big <= 5) {
                    big = small + big;
                    small = 0;
                } else {
                    small = small - (5 - big);
                    big = 5;
                }
            } else {                            // BigToSmall
                if (small + big <= 3) {
                    small = small + big;
                    big = 0;
                } else {
                    big = big - (3 - small);
                    small = 3;
                }
            }
            send this, eStep;
        }
    }
}

init-condition forall (j: Jugs) :: j.small == 0 && j.big == 0;

// DieHard.cfg: INVARIANTS TypeOK NotSolved. TLC reports NotSolved violated: its error trace solves the puzzle.
Theorem TypeOK {
    invariant jugs: forall (j: Jugs) :: 0 <= j.small && j.small <= 3 && 0 <= j.big && j.big <= 5;
}
Theorem NotSolved {
    invariant big_not_4: forall (j: Jugs) :: j.big != 4;
}
Proof DieHard_cfg {
    prove TypeOK;
    prove NotSolved;
}

// DieHard_proof.tla: THEOREM TypeCorrect == Spec => []TypeOK
Proof DieHard_proof {
    prove TypeOK;
}
