# General blocks for environmental calculations

Eight verified blocks in Vox that are not tied to one pipeline. The [survey](../../experiments/reuse/survey.md) found that few blocks of the first pipeline fit other calculations unchanged. These take their limits, tables, ties, roundings and missing values as arguments. [Twelve calculations](#twelve-calculations) from the catalogue are written with them.

| Block | Gives | Proved, besides that the code meets the definition | Lines: definition / law / code | Entries of the survey with this need |
|---|---|---|---|---|
| [`levels.ml`](levels.ml) | level of a value between any number of ordered cuts, equality above or below for each cut | a larger value never has a lower level; the value lies above exactly the cuts before its level; `make` returns the scale it is given, and nothing only when the scale is not good | 32 / 59 / 44 | 59 |
| [`codes.ml`](codes.ml) | code to code by a table, one stated answer for all other codes | every line of the table is the answer to its code; every answer is within the bounds of the table and the stated one | 10 / 21 / 12 | 54 |
| [`pairs.ml`](pairs.ml) | pair of codes to one code by a table with lines and columns, stated answer when either is unknown | every place of the table is the answer to its pair; a pair with an unknown code never gets the answer of another pair | 11 / 14 / 8 | not counted |
| [`means.ml`](means.ml) | count, sum and rounded mean of the values present, with a least count; the sum that is missing when a value is | nothing overflows; the mean is one number and within the range of the values; the parts of a period add up; the total shows every gap, when `missing` is a number that the values cannot add up to | 18 / 76 / 36 | 41 means, 27 sums |
| [`ratios.ml`](ratios.ml) | quotient of two sums, rounded once, as a mean or a share: also the weighted mean | nothing overflows; the mean is one number, and lies between two whole numbers when the quotient of each place does | 15 / 51 / 40 | 34 weighted means |
| [`best.ml`](best.ml) | place with the largest or smallest score, ties to the first or to the smallest key | no place with a score is better, with what that means for each rule; equal scores give equal results | 19 / 48 / 39 | 23 |
| [`mode.ml`](mode.ml) | most frequent code, ties by a list of codes or by a key for each place; votes for one code | no listed code is more frequent; there is no winner only when no listed code occurs; more than half wins in every order; exchanging two places changes nothing | 29 / 117 / 81 | 23 |
| [`shares.ml`](shares.ml) | part of a whole in percent, tenths or hundredths of a percent, or millionths, rounded | from 0 to the full share for a part within the whole; the whole has the full share; one number; grows with the part | 12 / 24 / 21 | 64 |

[`values.ml`](values.ml) (10 / 9 / 9) says which numbers are missing, and [`rounding.ml`](rounding.ml) (18 / 20 / 12) has the quotients. Lines are counted by [count.py](../../experiments/reuse/count.py), types with the definitions. The last column is a judgement of one model over 351 entries, and many of these need other blocks too.

[`examples.ml`](examples.ml) (4 / 159 / 12) proves small examples of every block in numbers: halves, ties, gaps, two cuts at one bound. A definition can agree with its code and all general laws and still mean something else, such as rounding halves down. The examples rule out the other meanings that we tried.

```
library/build.sh               # needs the Vox compiler in .tools/vox and z3
python3 library/test.py        # 45,000 random cases against plain Python
python3 library/uses/compare.py    # 60,000 cases for the twelve calculations
python3 library/breaks.py      # 78 deliberate mistakes, each has to be rejected
build/library/speed
```

## A small calculation

[`tree_share.ml`](tree_share.ml): the share of the pixels with trees, class 6.

```ocaml
let[@def] is_tree_share (map : int iarray) (q : int) =
  Shares.is_share Rounding.Down Shares.Per_ten_thousand (Mode.votes map 6 (Iarray.length map)) (Iarray.length map) (-1) q

let (tree_share @ total) (map : {m : int iarray | Iarray.length m <= 1_000_000}) : {q : int | is_tree_share map q} =
  ghost_ (Mode.votes_range map 6 (Iarray.length map));
  let q = Shares.share_of Rounding.Down Shares.Per_ten_thousand (Mode.votes_of map 6) (Iarray.length map) (-1) in
  ghost_ (is_tree_share_def map q);
  q
```

The definition says what the figure is, with the definitions of the blocks (`Mode.votes`, `Shares.is_share`). The code calls the code of the blocks (`Mode.votes_of`, `Shares.share_of`). Each definition `f` comes with a law `f_def` that opens it, and laws go into `ghost_`, which leaves no code. Here `votes_range` shows that the part is small enough for `share_of`.

## Choices that the caller makes

- **Missing values.** For levels, means, quotients, best and `mode_place` the caller gives a range. A number outside it, or a place outside the array, is missing. So -1, 255 and -1,000,000 all work.
- **Missing codes.** `codes`, `pairs` and `mode` have no range. In a table a missing value gets the same answer as any unknown code, unless it has a line of its own. In `mode` only the codes in the list count: list the code for missing data and it counts like any other, leave it out and it is skipped. `skipped_of` tells how many places the list leaves out.
- **The number for "no answer".** Choose one that cannot be a real answer. For a mean that is a number outside the range, for a total a number that the values cannot add up to, and for `mode` a code that is not in the list. `mean_in_range`, `total_known` and `missing_shows` prove that it can then be told apart. With values from -5 to 5, a total of -1 can be a sum or a gap.
- **Nothing to add.** The total over no places is 0, not missing. The mean over no places is missing.
- **Rounding.** `Down` or `Nearest`, where a half goes up, also for negative numbers: -3.5 gives -3.
- **Negative parts.** In `shares` a negative part always stands for a missing one. For a quotient that can be negative, use `Rounding.divide` or `Ratios.mean_of`.
- **Ties.** For codes, a list in order of preference. When the year decides and not the code, `mode_place` takes a key for each place, such as 0 for the middle year.
- **One code only.** `Mode.votes` is the number of places with a code, and `Mode.votes_of` computes it.

## Sizes

| | Limits |
|---|---|
| Values in `means` and `ratios` | up to 10^12 on either side of 0, in 1,000,000 places |
| Part of a share, `Shares.most` | 4 × 10^16 for a percent, 4 × 10^15 for a tenth, 4 × 10^14 for a hundredth of a percent, 4 × 10^12 for a millionth |
| Whole of a share, divisor | 2 × 10^18 |
| Range and places of `Ratios.share_of` | largest first value × number of places at most `Shares.most` |

The code and the laws ask for these limits in the types of their arguments. The definitions `is_share`, `total` and `sum` add and multiply with OCaml's `int`, so outside the limits they do not mean what they say.

A sum of 1,000 values of at most 10,000 is at most 10^7, but the limits above only give 10^15, too much for a share in hundredths of a percent. `Means.sum_at_most` gives the bound from the caller's own range and count, as [`dry_spell_figures.ml`](uses/dry_spell_figures.ml) shows.

`codes`, `pairs`, `levels`, `best` and `mode_of` have no limit of size. `mode_of` with 100 million places works. `mode_place_of` counts the votes again for every place with a value: 10,000 places take 0.09 s and 50,000 take 2.2 s. It is meant for years or months, not for pixels.

Keys: `best_in_of` and `mode_place_of` ask for as many keys as values. With the tie `First` the keys are not read, and the values can be given again.

## Definitions of the project as instances

[`instances.ml`](instances.ml) (14 / 25 / 114) proves each equal to the existing definition, which `build.sh` copies unchanged.

| Existing definition | Block |
|---|---|
| `Drought_spec.vci_level`, `mai_level` | levels, counted from the top |
| `Drought_spec.four`, for weeks up to 10^9 on either side of 0 | total |
| `Join_spec.cover`, seasons 0 to 2 | three code tables |
| `Change_spec.group`, all themes | five code tables |
| `Change_spec.usual`, groups 0 to 8 | most frequent code, listed 1 to 8, without 0 |
| `Crops_spec.is_share`, parts up to 3 × 10^14 and wholes up to 10^14 | share in hundredths of a percent, down |

## Twelve calculations

Entries of the [catalogue](../../reference/catalogue/README.md), drawn at random with the seed 20261227 and written in [`uses/`](uses). Ten are from the 134 that the survey says need only blocks that we have in some form. One needs the best and one the most frequent of several, and nothing else that is missing. A draw had to come from at least eight areas and use limits, tables, shares and sums or means, and the first one did. The twelve are not a fair sample of all entries: those with satellite images, polygons or joins were left out.

**5 of the 12 need no rule of their own. All 12 can be written with a small one.** A rule of its own is any condition or arithmetic in the definition that is not a block.

| Entry | Calculation | Area | Blocks | Own rule | Lines |
|---|---|---|---|---|---|
| 53 | [rain against past years](uses/rain_deviation.ml) | drought | means, shares | less 100 percent | 20 |
| 94 | [land cover from several maps](uses/merged_land_cover.ml) | land cover | best, codes | cropland and shrub, masked pixels | 19 |
| 111 | [what was where forest is](uses/forest_gain.ml) | change | codes, mode, pairs | none | 6 |
| 112 | [change of crops a year](uses/crop_intensity_change.ml) | change | codes, mode, pairs | none | 6 |
| 185 | [forest lost and gained](uses/forest_loss_and_gain.ml) | forest additionality | pairs | none | 3 |
| 195 | [forest lost a year](uses/yearly_forest_loss.ml) | forest additionality | mode (votes), shares | size of a pixel, years between | 11 |
| 205 | [fires in a watershed](uses/fire_figures.ml) | forest fire | ratios, best, means, shares | 0 below one day | 27 |
| 206 | [trees in most of three years](uses/tree_mask.ml) | forest fringe | codes, mode | none | 13 |
| 221 | [suitability for planting](uses/suitability_class.ml) | plantation | levels | which land and which scale | 32 |
| 251 | [year of a crop](uses/prediction_year.ml) | farm boundaries | best | 1 July, overlap | 19 |
| 270 | [dry spells of several years](uses/dry_spell_figures.ml) | reports | means, best, shares | at least two weeks | 26 |
| 291 | [weeks of each drought class](uses/drought_weeks.ml) | reports | mode (votes) | none | 2 |

Entries 111 and 112 share [`usual_group.ml`](uses/usual_group.ml), 11 lines more.

`compare.py` states each rule again in exact arithmetic, from the words of the catalogue entry, and all 60,000 cases agree. That compares two readings of the entries by models. It does not run CoRE Stack, whose results can differ where it uses floating point, treats a missing value in another way or, for steps in Earth Engine, does not say how a tie ends. In entry 53 the mean of the past years is rounded to a millionth of a millimetre before the division. In entry 206 we assume that a tie between trees and no trees is no trees.

## Speed

Seconds for 10 million calls on an Apple M4 Pro, the best of five runs, with the loop:

| | By hand | Block |
|---|---|---|
| level with two cuts | 0.017 | 0.036 |
| most frequent of three codes, eight listed | 0.016 | 0.248 |

The second block makes an array for each call and counts the votes for one listed code after the other. For a map with many pixels, write a special case and prove it equal to the block, as `usual_of` in [`change_kernel.ml`](../change/change_kernel.ml) is proved equal to `usual`.

A definition can be run as code, and `Best.best_of` runs the score that it is given. A recursive one is slow and can run out of stack. `Best.best_by` takes faster code for the score and a proof that it is the same.

## What Vox takes and what it does not

What works: functions as arguments of definitions, laws and code (`score` in `best.ml`), laws as arguments (`same` in `mode.ml`), and exact products of two variables in `Bigint`. In small trials, so did functors and lists of any type. We use plain arrays of `int`, and a function only for the score.

What does not, with the smallest example that we ran:

- **No "for all" in a contract.** `{n : int | forall i. i < n}` is an unknown name. A law takes a function that proves the fact for each `i`, or uses a recursive check.
- **Two functions are not equal because they agree.** `{u : unit | g === h}` is refused for functions. So `same_best` needs an induction.
- **A lambda is not looked into inside a definition.** `f (fun i -> a + i) n = f (fun i -> i + a) n` is not proved. We give the function a name with `[@def]`.
- **A score with fixed arguments needs its type written out.** `best (item a)` fails in another file with "This value is partial", unless the type of `item` says `int iarray @ immutable total -> (int -> int) @ total`. With two fixed arguments the type has one more arrow, and the score is written `((overlap s) e)`, as in [`prediction_year.ml`](uses/prediction_year.ml).
- **`x = y` for values of any type is not total.** The equality has to be an argument, and the type needs the kind `immutable_data`.
- **`F (struct ... end)`** is refused when contracts name the argument. It needs a module with a name.
- **`x * y` for two `int` variables** is an unknown number: with both from 0 to 10, `x * y <= 100` is not proved. So the unit of a share is one of four constants, a table of pairs has lines and not one long array, and `ratios` takes the products of values and weights from the caller.
- **An array written out in a definition,** such as `[: :]`, is not understood. In code it is, with its length and contents.
- **`Iarray.init`** has a proved length but no proved contents.

## What is not proved

- That the definitions are the right ones for a calculation.
- That any order of the values gives the same most frequent code. Exchanging two places is proved, and every order comes from such exchanges, but that last step is not in Vox. `same_votes` covers it for a caller who shows that the votes are equal.
- That the first series of a weighted mean holds the products of values and weights.
- `run.ml`, `run_uses.ml`, `speed.ml` and the Python files.
- The Vox compiler and Z3 are trusted.

This compiler checks the limits at every call, also in plain OCaml without the flags for refinements: a share with too large a part does not compile. For numbers that are known only at run time, `assume_` makes the check then, as `run.ml` does. Callers in another language, and code with `Obj.magic` or the option `-smt-assume-verified`, have to check by themselves.
