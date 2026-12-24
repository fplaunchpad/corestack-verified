# Notes

`WellDepth.lean` holds the specification, proofs and text reader; `WellDepthMain.lean` the program.
`Envspec/` is unchanged; `lakefile.toml` has one more library, `WellDepth`.

## Decisions

* **Ground with no known yield** (unmapped, "-", blank, "Not Explored") is left out of the sum and of the area divided by. This assumes it is like the rest of the watershed (`meanYield_fill`). Dividing by the watershed's area would treat it as rock that holds no water and exaggerate the change (`yield_over_larger_area_le`).
* **Little coverage** still gives an answer. The description gives no minimum, and the output has no place for a warning, so a user should check coverage separately.
* **Piece with a missing area** is left out too, even if its yield is known, because it has no weight.
* **Watershed area** does not enter the result, since `DeltaG` is already a depth. It may be missing. Pieces that add up to more than it are accepted: map edges rarely match exactly, and the average is still defined. Overlapping pieces are therefore not detected.
* **No answer (`-`)** when `DeltaG` is missing, no ground has a known area and yield, or the average yield is zero. This holds for `DeltaG = 0` as well.
* **A known yield of zero** counts as a yield, and lowers the average.
* **Impossible data** gives `-` for the whole watershed: a negative piece area, a yield outside 0 to 1 (such as 3 for 3%), or a watershed area that is zero or negative. Leaving out only the bad piece would hide the error.
* **"Upto 3%"** is taken as 3%. As that is an upper limit on the yield, the true change may be larger than the answer.
* **Text**: a line that cannot be read, including a number without `/`, gives `-`, a message on standard error and exit code 1 at the end. Blank lines are skipped. Whole numbers print as `n/1`.

## Proved

* `change_eq_some`: the answer in terms of equations without division. `change_isSome`: exactly when there is one.
* `change_balance`: moving the wells by the answer accounts for exactly `DeltaG` over the known ground.
* `change_sign`, `change_at_least`: wells fall for a loss and rise for a gain, by at least the depth of the water itself.
* `change_add`, `change_mono`: years add up; a larger `DeltaG` never gives a lower change.
* `wellChange_loss`, `wellChange_gain`: a lower yield gives a larger change.
* `meanYield_bounds`, `meanYield_uniform`: the average lies between the lowest and highest yield, and equals a yield shared by all.
* `meanYield_perm`, `meanYield_split`, `meanYield_unknown`, `change_area`: order, splitting a piece, pieces with nothing known and the watershed's area have no effect.
* `meanYield_fill`, `yield_over_larger_area_le`: see the first decision.

The reader and printer are tested, not proved: hand-made lines, and 3000 random watersheds that agree with a Python version written from the same decisions.

## In the way

Little. The library has a sum of areas but no weighted sum or average, so that part is new. `Rat` in core has few lemmas about products and inequalities; `grind` closes the goals once given the right product.
