# Expected loss of forest against the loss that was seen

The rule in words, for revision `d5cdc25d` of CoRE Stack. Draft of 28 December 2026. **CHOICE**, *code*, *method* and the arguments in `code letters` are as in [rule_1.md](rule_1.md). What is covered is in [boundary.md](boundary.md), what looks wrong in [faults.md](faults.md).

[Pipeline D](../../pipelines/D/rule.md) gives each pixel a density: the area of forest that it is expected to lose. Here it is set against the loss that was seen, in large square cells and for the whole district. There is also one map that shows both periods.

| Section | Entries of the catalogue |
|---|---|
| 3 | 196 thiessen-evaluation-cells |
| 4 | 197 cell-deforestation-residual |
| 5 | 199 deforestation-review-code |
| 6 | 200 predicted-versus-observed-loss-area |

It is one program. No number is random: the points are on a regular grid. No regression is made. The plot and its statistics (entry 198) are left out.

## 1. Numbers

- All inputs and results are whole numbers. **Areas and densities are in mm²**, as in pipeline D. 1 ha is 10,000,000,000.
- A pixel is 25 m by 25 m, `P` = 625,000,000 mm².
- Shares and the relative error are in millionths.
- `R(a, b)`, for b > 0, is a / b rounded to the nearest whole number, a half up: `floor((2a + b) / (2b))`. R(1, 2) = 1, R(-1, 2) = 0, R(-3, 2) = -1.
- **`M` = -1,000,000,000,000,000,000 means that a figure does not exist.** No figure can be equal to it.

## 2. Inputs

A grid of `H` rows and `W` columns, each at least 1, together at most 16,777,216 pixels. Row 0 is the northern one, column 0 the western one. It is the new grid of [rule_1.md](rule_1.md), section 3. For each pixel:

| Input | Values | Where it comes from |
|---|---|---|
| `inside` | 1 in the district, 0 outside | rule 1, section 3 |
| `first` | state at the start of the first period: 1 forest, 0 none, -1 not known | rule 1, section 4, step 1, year `T1` |
| `start` | state at the start of the period that is judged | the same, `T1` or `T2` |
| `early`, `late` | loss in the first and in the second period: 1, 0, -1 not known | rule 1, section 4, step 2, from the states of step 1 |
| `density` | 0 to `P`; -1 outside or not known; -2 no rate | below |

**Arguments.**

| | Range | What it changes | The code |
|---|---|---|---|
| `period` | 1, 2 | whether `early` or `late` is the loss that is judged, called `loss` below | 2; 1 for the fit |
| `hectares` | 1 to 1,000,000 | the size of a cell, section 3 | 10,000 |
| `whole` | 0, 1 | which cells are kept, section 3 | 0 |

`first`, `early` and `late` together are only used in section 5, `start` only in section 6, and `hectares` and `whole` only in sections 3 and 4.

**Which maps belong together.** The program cannot see this, so whoever calls it has to get it right:

| | `period` | `start` | `density` |
|---|---|---|---|
| fit | 1 | `T1` | the *fitted* map of the test, entry 193 (`native/completions`) |
| prediction | 2 | `T2` | the density of the *test* of pipeline D, for each pixel |

The densities of the *application* belong to neither. They are for the years after `T3`, and for one year.

> **CHOICE, the map of section 6.** *Code*: the map of the application, against the loss from `T2` to `T3` (known, [#202](https://github.com/fplaunchpad/core-stack-backend/issues/202)). The *method* asks for the prediction row of this table (section 5.5.2).
>
> **What the comparison of the whole district says.** Pipeline D spreads just the loss that was seen from `T2` to `T3`. So with the prediction row and no pixel "not known", the difference of section 6 is minus the `rest` of pipeline D, which is almost 0. It is a check of the sums and not of the model. The cells of section 4 test the model.

## 3. The cells (entry 196)

**The side of a cell** in pixels is `g = floor( floor(√(10,000 × hectares)) / 25 )`. For 10,000 ha it is 400, which is 10 km. For 100,000 ha it is 1,264, which is 31.6 km and 99,856 ha. It is at least 4.

**The points.** A point stands on each corner of pixels that is `a g` pixels south and `b g` pixels east of the north-west corner of the grid, for whole `a ≥ 0` and `b ≥ 0`. The cell `(a, b)` belongs to this point, and a pixel belongs to the point that is nearest to its centre. As the points are on a square grid, the cells are squares with the point in the middle:

    a = floor( (2 row + 1 + g) / (2 g) )        b = floor( (2 column + 1 + g) / (2 g) )

If `g` is odd, some centres are equally near to two or four points. The formula takes the one to the south and to the east. If `g` is even there are no ties. The first cells, `a` = 0 or `b` = 0, have at most half of their area on the grid.

**The size** of a cell is its number of pixels with `inside` = 1. A cell *is found* if this is at least 1. Let `top` be the largest size.

**Kept** are the cells

- with `whole` = 0: with `1000 × size > 999 × top`. Exactly 99.9% is not enough.
- with `whole` = 1: with `size = g²`.

The kept cells get the numbers 1, 2, 3, ... in the order of `a`, then `b`. Each pixel with `inside` = 1 in a kept cell has the number of this cell, every other pixel 0.

**Results:** `g`, the number of cells found, the list of kept cells with number, `a`, `b` and size, and the map of numbers. No cell found, or none kept, is an answer: an empty list.

> **CHOICE, `whole`.** We propose 1. The *method* keeps the cells that are within the district (section 5.5). *Code*: 0, against the largest cell and not against a full one. In a district without a full cell it keeps the largest piece as if it were one (fault 4).
>
> **CHOICE, `hectares`.** The *method* takes the median size of REDD projects in the area, or 100,000 ha when that is not known. *Code*: 10,000 ha. In Chik Ballapur 23 cells of 10,000 ha are whole, and none of 100,000 ha.
>
> **CHOICE, where the points stand.** At the corner of the map, so a map with more margin has other cells. As in the code.
>
> **CHOICE, areas by pixels.** *Code*: areas of polygons, which are the same if `g` is even. If `g` is odd the sides of a cell go through the middle of pixels.
>
> **CHOICE, a cell in several parts.** *Code*: where the district inside a cell falls apart, into parts that share no side of a pixel, each part is measured alone. Here they count together.
>
> **CHOICE, the order.** *Code*: the order in which a library finds the polygons.

## 4. The residual of a cell (entry 197)

A pixel of a kept cell *counts* if its `loss` is 0 or 1 and its `density` is 0 or more. For each kept cell, in the order of the numbers:

- `counted`: how many pixels count,
- `actual` = `P` × the number of counted pixels with `loss` = 1,
- `predicted` = the sum of `density` over the counted pixels,
- `residual` = `predicted - actual`. It is above 0 where more was expected than seen.

Nothing is rounded here. A cell without a counted pixel has 0 for all four. `counted` below the size of the cell says that something is missing. Only the pixels with `inside` = 1 are looked at.

> **CHOICE, both or none.** A pixel that lacks one of the two is left out of both sums. Otherwise a gap in the later map would look like a loss that was expected and did not come. *Code*: has no such state.
>
> **CHOICE, a table and no map of residuals.** The map of numbers and the table give it. *Code*: a map in ha with -1 for "no cell", which is also a residual of -1 ha.

## 5. The map of both periods (entry 199)

For each pixel, the first line that holds:

| | Code |
|---|---|
| `late` = 1 | 3, lost in the second period |
| `late` = -1 | -1, not known |
| `early` = 1 | 2, lost in the first period only |
| `early` = -1 | -1, not known |
| otherwise | `first`: 1 forest that stayed, 0 no forest, -1 not known |

`inside` is not used. If the losses are made from the same states as `first`, code 1 is forest in all three years. With `regrown` = 1 in rule 1, a pixel that was no forest in `T1`, became forest, and was lost by `T3` has 3. With `regrown` = 0 it has 0.

> **CHOICE, the later loss wins.** Lost, grown again and lost again is 3. As in the code.

## 6. The whole district (entry 200)

A pixel is *able* if `inside` = 1 and `start` = 1. It is *eligible* if it is able, its `loss` is 0 or 1, and its `density` is 0 or more. The figures:

| Figure | |
|---|---|
| `unjudged` | number of pixels that are able and not eligible |
| `eligible` | `P` × the number of eligible pixels |
| `observed` | `P` × the number of eligible pixels with `loss` = 1 |
| `predicted` | the sum of `density` over the eligible pixels |
| `difference` | `predicted - observed` |
| `error` | R(1,000,000 × `difference`, `observed`), or `M` if `observed` is 0 |
| `observed_share` | R(1,000,000 × `observed`, `eligible`), or `M` if `eligible` is 0 |
| `predicted_share` | R(1,000,000 × `predicted`, `eligible`), or `M` if `eligible` is 0 |

`error` is -1,000,000 when nothing was predicted and something was lost. It has no upper limit but that of the inputs. A loss or a density on a pixel that is not able changes nothing, and is not refused.

> **CHOICE, no loss was seen.** *Code*: an error of 0, which reads as a perfect fit (known, [#907](https://github.com/fplaunchpad/core-stack-backend/issues/907)).
>
> **CHOICE, nothing eligible.** *Code*: not a number.
>
> **CHOICE, a density that is missing** takes the pixel out of the area as well, as in the code. The number `unjudged` is new.

## 7. What is refused

One reason and no other result, the first that applies:

1. `H` or `W` below 1, or too many pixels.
2. An argument out of range, in the order `period`, `hectares`, `whole`.
3. A map with another number of rows or columns, in the order `inside`, `first`, `start`, `early`, `late`, `density`.
4. A value that is not in the table of section 2, in the same order of the maps. The values outside the district are read too.

The results come in the order of the sections 3 to 6.

## 8. Examples

All are checked by [runs/examples.py](runs/examples.py). A cell of 1 ha has the side 4. `inside` is 1 unless said.

1. *Side.* 1 ha: 4. 10,000 ha: 400. 100,000 ha: 1,264.
2. *Which cell.* With `g` = 4 the rows 0 to 7 have `a` = 0 0 1 1 1 1 2 2. With `g` = 3, which no size of a cell gives, the rows 0 to 5 would have 0 1 1 1 2 2: row 1 is between two points and goes to the south.

| | Grid, cells of 1 ha | `whole` 0 | `whole` 1 |
|---|---|---|---|
| 3 | 8 by 8 | 9 found, kept (1, 1) with 16 | the same |
| 4 | the same, pixel (3, 3) outside | 9 found, kept (1, 1) with 15, the largest | none kept |
| 5 | 8 by 12, pixel (3, 3) outside | 12 found, kept (1, 2) with 16. (1, 1) has 15 of 16 | the same |
| 6 | 6 by 4 | 4 found, kept (1, 0) and (1, 1) with 8 each | none kept |
| | one pixel, outside | none found | none found |

7. *Residual.* Grid of example 3. `loss` is 1 at (0, 0), (2, 2), (2, 3) and (4, 4), -1 at (4, 5), else 0. `density` is `P` at (2, 2), 100 at (3, 3), -2 at (4, 4), 7 at (4, 5), else 0. Cell 1 has 14 counted pixels, `actual` 1,250,000,000, `predicted` 625,000,100, `residual` -624,999,900. Row 2 of the map of numbers is 0 0 1 1 1 1 0 0.
8. *Both periods.* `first`, `early`, `late`: 1 0 0 is 1. 0 0 0 is 0. 1 1 0 is 2. 1 0 1, 1 1 1 and 0 0 1 are 3. 1 1 -1 is -1. 1 -1 0 is -1. 1 -1 1 is 3.
9. *District.* Seven pixels:

| Pixel | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| `inside` | 1 | 1 | 1 | 1 | 1 | 1 | 0 |
| `start` | 1 | 1 | 1 | 1 | 1 | 0 | 1 |
| `loss` | 1 | 0 | 0 | 0 | -1 | 0 | 1 |
| `density` | 312,500,000 | 156,250,000 | 0 | -2 | 5 | 0 | `P` |

   Pixels 1 to 3 are eligible, `unjudged` is 2. `eligible` 1,875,000,000, `observed` 625,000,000, `predicted` 468,750,000, `difference` -156,250,000, `error` -250,000, `observed_share` 333,333, `predicted_share` 250,000.

10. *No loss.* One eligible pixel with `loss` 0 and `density` 100: `difference` 100, `error` `M`, both shares 0.
11. *Nothing eligible.* One pixel with `start` 0: the areas are 0, `error` and both shares `M`.
12. *Refused.* `hectares` 0. A `density` of `P` + 1, also outside the district.

## 9. Points made explicit

The second program found these places open. They are decided as it read them.

1. *`start` in section 4* is not looked at. A density on a pixel that was no forest is in the sum of its cell and not in that of the district. So the sums of the cells need not fit those of section 6.
2. *`error`* is -1,000,000 also when very little was predicted, by its rounding: up to 312 mm² for one lost pixel. With 313 it is -999,999.
3. *Maps that do not fit each other*, such as `loss` 1 with `start` 0, are accepted.
4. *Refusals.* `H`, `W` and "too many pixels" are three reasons in this order.

The examples of section 8 do not see these mistakes, so a program needs its own examples for them: a cell of exactly 99.9% of the largest that is kept; cells numbered by `b` and then `a`; a map of the wrong size that also has a wrong value.

## 10. What a reader of the figures has to look at

These are no refusals and no part of the figures. They came up in a review.

1. *Few known pixels.* A cell with one known pixel of 160,000 has a residual like any other, and can look like a good fit. `counted` and the size of the cell stand in the answer, so a reader can set a limit for their share. The rule sets none, as the *method* names none that we found. How a cell with few known pixels should count is a question for the team.
2. *Expected loss without forest.* As `start` is not looked at in the cells, a cell that had no forest can have an expected loss, and then a residual above 0. The figures of the district leave such pixels out. A density above 0 on a pixel without forest is a fault of the map of densities.
3. *The place of the grid.* The cells begin at the north-west corner of the maps. Another corner gives other cells and other residuals. With few whole cells the figures should be shown for several corners.
