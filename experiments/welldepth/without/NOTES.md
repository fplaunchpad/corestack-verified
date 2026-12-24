# Notes

`WellDepth/Spec.lean` is the specification. It is executable, over exact rationals, and the program runs it directly. `WellDepth/Properties.lean` has the proofs; `WellDepth/Text.lean` reads and prints.

## Decisions

| Question | Choice | Why |
|---|---|---|
| Piece with unknown yield | Left out of both sums of the average | Counting it as zero yield would exaggerate the change in wells |
| Ground outside every piece | Left out too: divide by the area of the known pieces, not of the watershed | Same reason. This assumes that such ground has the average yield of the rest |
| Little of the watershed is known | Still an answer, whatever the known share | The task gives no threshold; a user may want one |
| Piece with unknown area | Left out, even if its yield is known | It has no weight |
| No known piece, or only pieces of zero area | `-` | There is no average |
| Known yield of 0 | Averaged in; `-` if the average is 0 | It is a known value, but the formula cannot divide by 0 |
| `DeltaG` missing | `-` | Missing is not zero |
| `DeltaG` is 0 and no yield is known | `-` | One rule for all values of `DeltaG` |
| Negative area, yield outside 0 to 1, watershed area not positive | `-` for the watershed, with a warning | A yield of 3 is probably an unconverted 3%, so the rest is doubtful |
| Watershed area missing | Still an answer | The formula does not use it |
| Pieces add up to more than the watershed | Answer, with a warning | Map edges rarely match exactly, but a large excess means overlapping pieces |
| Line that cannot be read, including `n/0` | `-`, with a warning | Later lines stay aligned |
| Blank line | Skipped | It is not a watershed |
| Printed form | Lowest terms, always with a denominator (`0/1`, `-2/1`) | One format |

Warnings go to standard error with the line number. Whole numbers such as `100` are also accepted.

## Properties proved

* Exactly when there is an answer, and that it satisfies the water balance over the known pieces (`wellDepth_eq_some_iff`); the answer is `DeltaG / (average yield * 1000)` (`wellDepth_formula`).
* No answer without `DeltaG` or without a known piece.
* The change has the sign of `DeltaG`, and is at least `DeltaG / 1000` in size.
* The average yield lies between the lowest and highest known yields, and the change lies between those that these two yields give alone.
* The change is proportional to `DeltaG`, and changes of successive years add up.
* One aquifer gives the plain formula, whatever part of the watershed it covers.
* The order of pieces, cutting a piece in two, adding a piece of unknown area or yield, and the watershed's area (if positive or missing) have no effect.
* Giving unmapped ground the average yield has no effect, which states the assumption in the second row of the table.

Reading and printing are tested, not proved.

## What got in the way

Little. `Init` has no `≤` versions of the division lemmas for `Rat` and no lemma that a sum of rationals is unchanged by reordering, so these are proved here. `grind` handled most of the rational arithmetic.
