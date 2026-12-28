# From forest maps to distances, changes, classes and slopes

The rule in words, for revision `d5cdc25d` of CoRE Stack. Draft of 28 December 2026. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible, it is an argument, with a name in `code letters`. *Code* says what CoRE Stack does, and *method* what [VT0007 of Verra, version 1.0](https://verra.org/wp-content/uploads/2024/02/VT0007-Unplanned-Deforestation-Allocation-v1.0.pdf) says. What is covered is in [boundary.md](boundary.md), what looks wrong in [faults.md](faults.md).

There are three programs. The first is the largest, and it makes what [pipeline D](../../pipelines/D/rule.md) takes as given.

| Program | Sections | Entries of the catalogue |
|---|---|---|
| **A, maps** | 2 to 6 | 183 equal-area-25m-resample, 184 forest-edge-distance, 185 deforestation-and-change-maps, 187 median-risk-threshold |
| **B, classes of a given risk** | 7 | 189 rescaled-geometric-classes |
| **C, slope** | 8 | 202 dem-slope-degrees |

The comparison with what was seen later is in [rule_2.md](rule_2.md).

## 1. Numbers

All inputs and results are whole numbers, and `true` or `false`. Fractions and real numbers inside are exact. `floor(v)` is the largest whole number that is at most v, `ceil(v)` the smallest that is at least v.

| Quantity | Unit |
|---|---|
| Position in degrees | 10⁻¹⁵ of a degree, called a *unit* below. A number from a file is rounded to the nearest unit by whoever reads the file |
| Width of a pixel | mm |
| Distance to the edge of the forest | whole metres, as in pipeline D |
| Height | cm, as in `native/landforms`. -1,000,000 for missing |
| Slope | thousandths of a degree. -1,000,000 for missing |

A pixel of the new grid is 25,000 mm by 25,000 mm. Its area is 625,000,000 mm², the `P` of pipeline D. This is fixed.

States are those of pipeline D: 1 forest, 0 no forest, -1 not known. `T1 < T2 < T3` are the three years. The years themselves are not an input here.

Maps are lists of rows. Row 0 is the northern one, column 0 the western one. Results come out in the order of the rows, and in a row by column.

## 2. Program A: inputs

**The source grid.** All maps share one grid.

| Input | Range | What it changes |
|---|---|---|
| `kind` | `degrees` or `metres` | which formula moves the maps, section 3 |
| `H`, `W` | 1 to 1,000,000 each | rows and columns |
| `x0`, `y0` | `x0` ≥ -180°, `y0` ≤ 60° | north-west corner of the map in units. With `metres` they are not read and change nothing |
| `dx`, `dy` | at least 1. With `metres` at most 1,000,000 | width and height of a pixel, in units or in mm |

With `degrees` the east side `x0 + W dx` is at most 180°, and the south side `y0 - H dy` at least -60°.

**The maps**, each with `H` rows of `W` values: `inside` (1 in the district, 0 outside), `division` (0 to 999), and the states `s1`, `s2`, `s3`.

**Arguments.**

| | Range | What it changes | The code |
|---|---|---|---|
| `regrown` | 0, 1 | whether forest that was no forest in an earlier year counts as forest, section 4 | 1 |
| `border` | 0, 1 | whether land outside the district is an edge of the forest, section 5 | 1 |
| `blank` | 0, 1 | whether a pixel that is not known is an edge, section 5 | 1 |
| `share` | 1 to 1,000 | the share of the losses below the threshold, in thousandths, section 6 | 500 for this entry |

> **CHOICE, one grid for all maps.** The code moves each map by its own grid, and then compares only the number of rows and columns and the width of a pixel, not the place (`FinalClass.py:279-292`).

## 3. Moving the maps to 25 m (entry 183)

**Places on the source.** Let `w` be the width of a source pixel on the new map, and `down(r)` the distance on the new map from the north side of the source to the north side of row `r`, for `r` = 0 to `H`. `down(H)` is the south side.

*With `metres`:* `w = dx` and `down(r) = r × dy`. Everything is exact in whole numbers.

*With `degrees`:* the new map is EPSG:6933, a cylinder of equal area for WGS 84 that is true to scale at 30°. In mm:

    a = 6,378,137,000    f = 1 / 298.257223563    e² = f (2 - f)
    k = cos 30° / √(1 - e² sin² 30°)
    w = a k (π / 180) dx / 10¹⁵
    north(φ) = a (1 - e²) / (2k) × ( sin φ / (1 - e² sin² φ) + artanh(e sin φ) / e )
    down(r) = north(y0) - north(y0 - r dy)

For checks, in mm: a degree of longitude is 96,486,280.25 wide. `north` is 0 at 0°, 1,017,361,343.85 at 8°, 1,706,763,259.51 at 13.5°, 3,658,789,324.85 at 30° and 6,351,419,997.33 at 60°. South of the equator it is negative.

**The new grid** starts at the north-west corner of the source. It has `ceil(down(H) / 25,000)` rows and `ceil(W w / 25,000)` columns.

**Which source pixel.** A new pixel takes the values of the source pixel that holds its centre.

- Row `i` has its centre `p = 25,000 i + 12,500` below the north side. It takes the source row `r` with `down(r) ≤ p < down(r + 1)`. If `p ≥ down(H)` it has none.
- Column `j` has its centre `q = 25,000 j + 12,500` east of the west side. It takes the source column `floor(q / w)`. If this is `W` or more it has none.

So a centre on a line between two source pixels belongs to the southern or the eastern one. Only the last row and the last column can have no source. A new pixel without a source row or column has `inside` 0, `division` 0 and all states -1.

**What is exact, and what needs bounds.** With `metres` all is exact. With `degrees`, `w` and `down` contain π, roots, a sine and a logarithm. A program finds bounds for each length that it compares, at most 10⁻⁶ mm apart. The answer is decided when both bounds give the same. `sure` is `true` when all are decided. If one is not, `sure` is `false`, and the smaller of the possible numbers is given for it. Two programs have to agree wherever both say `sure`. There is no other error: the choice of the pixel is not rounded.

**Results:** the source row of each new row and the source column of each new column, -1 for none; `sure`; and the five maps on the new grid.

> **CHOICE, no source.** *Code*: 0, which is "no forest" (`GEE_Manager.py:626`). As `inside` is 0 there too, it changes a figure only through the edge of the forest.
>
> **CHOICE, the size.** *Code*: the number of rows and columns comes from a size that GDAL suggests for pixels of another width, rounded and scaled. It is one more or one less than here for some maps. The corner and the pixels are the same (boundary.md).
>
> **CHOICE, the map keeps areas and not lengths.** Known, [#985](https://github.com/fplaunchpad/core-stack-backend/issues/985). An open question to the team. The *method* names no projection. The [README of UDef-ARP](https://github.com/ClarkCGA/UDef-ARP) asks for one of equal area.
>
> **CHOICE, moving at all.** From 30 m to 25 m some source pixels are copied twice or four times. A forest edge can move by half a pixel.

## 4. States and changes (entry 185)

**Step 1. The states that count.** On the new grid, for every pixel, also outside:

- `regrown` = 1: `s1`, `s2`, `s3` as given.
- `regrown` = 0: `s1` as given, `s2` replaced by `s1 and s2`, `s3` replaced by `s1 and s2 and s3`. Here *and* gives 0 if any of its values is 0; otherwise -1 if any is -1; otherwise 1.

These states are used in sections 5 and 6, and they are what pipeline D gets.

> **CHOICE, `regrown`.** We propose 0. The *method* counts forest as forest only if it was forest in all earlier years: a pixel with forest in `T1`, none in `T2` and forest in `T3` is lost in the first period and stays "no forest" (Table 1, and section 5.2, steps 5 to 9). *Code*: 1. In Chik Ballapur this changes the loss from 2005 to 2015 from 8,875 ha to 10,356 ha (fault 1).

**Step 2. The change of a pixel** from an earlier year with state `a` to a later one with state `b`:

| `a` | `b` | change |
|---|---|---|
| 1 | 0 | 1, loss |
| 0 | 1 | -1, gain |
| 1 or 0 | the same | 0 |
| -1 in one or both | | 2, not known |

It is given for the three periods `T1` to `T2`, `T2` to `T3` and `T1` to `T3`, in this order, **for the states as given** and, separately, for those of step 1. For each period there are two more maps. *Loss* is 1 where the change is 1, -1 where it is 2, else 0. *Gain* is 1 where the change is -1, -1 where it is 2, else 0.

With `regrown` = 0 the states of step 1 have no gain. So a gain of forest, as entry 201 needs it, is read from the states as given. The changes do not look at `inside`. Pipeline D counts only pixels inside.

> **CHOICE, one sign.** `GEE_Manager.py:838` has 1 for loss, `FC_Change.py:51` has -1. The second is only used inside its function, and the mask that it writes is the *gain* here.
>
> **CHOICE, not known.** *Code*: no change, as any value but 0 and 1.
>
> **CHOICE, `a` = 0 and `b` = -1** is 2, although it can be no loss. Pipeline D does not count it either way.

## 5. Distance to the edge of the forest (entry 184)

For each of the three years, with the states of step 1. A pixel is an **edge pixel** if

- `border` = 1 and it is outside the district, whatever its state; or
- its state is 0; or
- `blank` = 1 and its state is -1.

The distance of a pixel:

1. An edge pixel has 0.
2. Another pixel with state -1 has -1.
3. Otherwise it is forest. Let `m` be the smallest of `(difference of the rows)² + (difference of the columns)²` over all edge pixels of the whole new grid. The distance is `floor(25 √m)`, which is the largest whole `d` with `d² ≤ 625 m`. No root is needed.
4. If there is no edge pixel, every forest pixel has -1.

Which of several nearest edge pixels it is does not matter. A forest pixel with an edge has at least 25. All pixels of the grid get a distance, also outside. The smallest ones are 25, 35, 50, 55, 70, 75, 79.

> **CHOICE, whole metres, cut off.** As in the code. `25 √2` = 35.36 is 35. Pipeline D takes these numbers.
>
> **CHOICE, `border`.** Known, [#236](https://github.com/fplaunchpad/core-stack-backend/issues/236). *Code*: 1. The *method* does not speak of it. With 0 the states outside have to be real ones, from a map that is not cut at the district. If the map is cut and has 0 outside, 0 and 1 give the same inside the district.
>
> **CHOICE, `blank`.** We propose 0. *Code*: 1, as a gap in the land cover is "no forest" there. With 0 a distance next to a gap can be too large.
>
> **CHOICE, no edge.** *Code*: distances to a place that does not exist (D, fault 7). Here -1, and pipeline D refuses such a map.
>
> **CHOICE, the whole grid.** *Code*: blocks of 1,024 pixels with 100 more on each side. Distances up to 2,500 m are the same, larger ones can be too large.

## 6. The distance below which a share of the losses lies (entry 187)

Take the distances in `T1` of all pixels that are inside, have state 1 in `T1` and state 0 in `T3`, by step 1. Let there be `n` of them.

1. `least` is the smallest of these distances.
2. Bin `k` = 0, 1, 2, ... holds the distances from `least + 25 k` up to, but not including, `least + 25 (k + 1)`.
3. `k` is the first bin with `1000 × (losses in the bins 0 to k) ≥ share × n`.
4. The threshold is `least + 25 k + 12`, the middle of the bin, rounded down.

This is section 4 of pipeline D with `share` in place of its 995. With `share` = 995 the two are the same. With 500 it is the bin that holds the median. With an even number of losses, exactly half is enough: the lower of the two middle ones decides, and no mean is taken. Losses at the same distance are always in one bin.

If `n` = 0 there is no threshold: *no loss*. If the lost pixels have the distance -1, there is none either: *no edge*.

> **CHOICE, half.** Neither the *method* nor the [present UDef-ARP](https://github.com/ClarkCGA/UDef-ARP/blob/main/vulnerability_map.py) has a threshold at half of the losses. The code calls it "Maximum Risk Threshold" and nothing uses it. What it is for is a question to the team.
>
> **CHOICE, where the bins start.** At the smallest distance, as in the code and in D. The *method* starts at the width of a pixel, 25 m. It is the same as soon as one lost pixel lies at the edge.
>
> **CHOICE, the end of a bin.** Known, [#984](https://github.com/fplaunchpad/core-stack-backend/issues/984). As in D, each bin leaves out its upper end.

## 7. Program B: classes of a given risk (entry 189)

A model other than the distance gives a risk for each pixel. It is put into `n` classes, narrow where the risk is high.

| Input | Range | What it changes |
|---|---|---|
| `risk` for each pixel | 0 to 1,000,000,000, -1 for not known | any unit. Only its ratio to the top counts |
| `use` for each pixel | 0, 1 | 0: the pixel gets 0. In the code it is forest **and** in the district |
| `n` | 1 to 60 | number of classes. The *method* has 30 |
| `top` | 0 to 1,000,000,000 | the risk that stands for the upper end. 0: the largest `risk` that is known and has `use` = 1 |

Between 1 and 1,000,000,000 pixels, in a list. Let `V` be `top`, or the largest risk if `top` is 0. A pixel with risk `v` has `x = 1 + v / V`, from 1 to 2. Class `c` holds the values from `3 - 2^((n + 1 - c) / n)` up to, but not including, `3 - 2^((n - c) / n)`. The first limit is 1 and the last is 2. **`x` = 2 is in class `n`.**

In whole numbers: if `v = V` the class is `n`. Otherwise let `j` be the smallest number from 1 to `n` with

    2^j × V^n ≥ (2V - v)^n

The class is `n + 1 - j`. There is always one, as `j = n` holds. Class 1 is the widest and has the lowest risk, class `n` the narrowest and highest. This is the same direction as in pipeline D.

**Result**, for each pixel in the order of the input: 0 if `use` is 0; otherwise -1 if the risk is -1; otherwise its class. Also `V`, or 0 if no pixel with `use` has a known risk. Then no class is needed.

> **CHOICE, the highest risk is in class `n`.** *Code*: it keeps the value 2, which reads as class 2 (fault 2). The *method* asks for 30 at the high end.
>
> **CHOICE, `top`.** *Code*: the largest number of the whole raster, also outside the district, or the one that is stored in the file. The *method* takes a risk from 0 to 1 and does not say that it is divided by its largest value. With a fixed `top`, such as 1,000,000 for a probability in millionths, two years can be compared. We propose this. With 0 the classes of the other pixels change when one pixel does.
>
> **CHOICE, no risk at all.** If the largest risk is 0, `v / V` has no value. It is refused. *Code*: not a number.
>
> **CHOICE, a risk above `top`** is refused and not put into class `n`.

## 8. Program C: slope (entry 202)

| Input | Range | What it changes |
|---|---|---|
| `H`, `W` | 1 to 40,000 each | rows and columns |
| height of each pixel | -100,000 to 1,000,000 cm, or -1,000,000 for missing | |
| `east(r)` for each row | 1,000 to 1,000,000 mm | the distance on the ground between two neighbours in the row |
| `south(r)` for each row | 1,000 to 1,000,000 mm | the distance on the ground between a pixel and the one above or below it |

For a pixel in row `r`:

1. If its own height is missing, the slope is missing.
2. East to west: if both neighbours in the row are there, `gx = 10 (right - left) / (2 east(r))`. If only the right one is there, `gx = 10 (right - own) / east(r)`. If only the left one, `gx = 10 (own - left) / east(r)`. If none, the slope is missing.
3. North to south in the same way with the pixels above and below, and `south(r)`: `gy`.
4. The slope is the angle whose tangent is `√(gx² + gy²)`, to the nearest thousandth of a degree.

A neighbour beyond the map is not there, and one with a missing height is not there either. The 10 turns cm into mm. The slope is from 0 to below 90,000.

**Rounding.** The angle is `s` when `tan(s - 1/2) ≤ √(gx² + gy²) < tan(s + 1/2)`, both in thousandths of a degree. For `s` = 0 the first half falls away. The squares of these can be compared. The two sides are never equal: the square of a tangent of a rational angle is a fraction only at 0°, 30°, 45° and 60°, and none of them is half a step. So there is always one right number. A program compares with bounds that are at most 10⁻⁹ of a degree apart in the angle, and says in `sure`, for each pixel, whether they decide. If not, it gives the smaller one.

**What is new.** `native/landforms` has the square of the tangent for a pixel with all four neighbours, compared with three angles. There a pixel at the edge, or beside a gap, has no slope. Where all four neighbours are there, `gx² + gy²` is the same number.

> **CHOICE, the edge.** One neighbour is enough at the edge of the map, as in the code (`numpy.gradient`). It is used at a gap too. *Code*: a gap has its fill value as a height. Alternative: no slope at the edge, as in `native/landforms`.
>
> **CHOICE, one row or one column** has no slope anywhere. *Code*: an error.
>
> **CHOICE, sizes on the ground.** *Code*: the width of a pixel from the file, in its own unit, and with east and south exchanged (fault 3).
>
> **CHOICE, the row's own `south`** is used for both neighbours, as in `native/landforms`.

## 9. What is refused

A refusal gives one reason and no other result. The reasons are looked at in this order, and the first that applies is given. In a list or map the first pixel in the order of the rows counts, but only the reason is given and not the place.

**Program A**

1. `H` or `W` out of range.
2. `dx` or `dy` out of range.
3. With `degrees`, a side out of range.
4. An argument out of range, in the order `regrown`, `border`, `blank`, `share`.
5. A map with another number of rows or columns, in the order `inside`, `division`, `s1`, `s2`, `s3`.
6. A value out of range, in the same order of the maps. The values outside the district are read too.
7. More than 16,777,216 pixels on the new grid, the limit of pipeline D.

*No loss* and *no edge* of section 6 are answers and no refusals. All other results are given with them. A district without a pixel inside, or without forest, is not refused.

**Program B:** no pixel or too many; `risk` and `use` of different length; `n` out of range; `top` out of range; a `risk` out of range; a `use` that is not 0 or 1; a known risk above a `top` that is not 0, with `use` = 1; the largest risk is 0 with `top` = 0, when there is a known one with `use` = 1.

**Program C:** `H` or `W` out of range; a list of sizes with another length than `H`, `east` first; a size out of range, `east` first; a map with another number of rows or columns; a height that is neither in its range nor missing.

## 10. Examples

All are checked by [runs/examples.py](runs/examples.py).

**Moving.** The lists are the source rows and the source columns.

| | Source | Rows | Columns |
|---|---|---|---|
| 1 | `metres`, 2 by 6 pixels of 30 m | 0 1 -1 | 0 1 2 2 3 4 5 -1 |
| 2 | `metres`, 1 by 2 pixels of 37.5 m. The second centre is on the line | 0 -1 | 0 1 1 |
| 3 | `metres`, 5 by 5 pixels of 10 m | 1 3 | 1 3 |
| 4 | `degrees`, 4 by 4 pixels of 0.0003° from 78° E, 13.5° N | 0 1 1 2 3 3 | 0 1 2 3 3 |
| 5 | the same from 34° N | 0 1 1 2 3 -1 | 0 1 2 3 3 |
| 6 | `dx` = 0, or `y0` one unit above 60° | refused | |

**Distances**, all inside unless said, `border` 1 and `blank` 0.

| | States | Distances |
|---|---|---|
| 7 | 1 1 1 0 | 75 50 25 0 |
| 8 | 0 1 1 / 1 1 1 / 1 1 1 | 0 25 50 / 25 35 55 / 50 55 70 |
| 9 | 1 1 1 0, the first is outside | 0 25 25 0. With `border` 0: 75 50 25 0 |
| 10 | 1 -1 1 1 0 | 100 -1 50 25 0. With `blank` 1: 25 0 25 25 0 |
| 11 | 1 1 | -1 -1 |

**States and changes.**

12. With `regrown` 0: 1, 0, 1 becomes 1, 0, 0. 0, 1, 1 becomes 0, 0, 0. 1, -1, 1 becomes 1, -1, -1. 1, -1, 0 stays 1, -1, 0. With `regrown` 1: 1, 0, 1 stays.
13. Changes: 1 to 0 is 1, 0 to 1 is -1, 1 to 1 and 0 to 0 are 0, 1 to -1 and -1 to 0 are 2.

**Threshold**, `share` 500.

| | Distances of the losses | Threshold |
|---|---|---|
| 14 | 25 25 50 50: half is enough | 37 |
| | 25 25 50 50 50 | 62 |
| 15 | 40 40 40 | 52 |
| | 25 50 50. The code gives 37 | 62 |
| | 25 100 100, with two empty bins | 112 |
| | 25 25 50 50 with `share` 1,000 | 62 |
| | none | no loss |

**Classes.**

16. `n` 30, `top` 1,000, risks 0, 500, 900, 999, 1,000, -1, and 7 with `use` 0: classes 1, 13, 26, 30, 30, -1, 0.
17. `n` 2, `top` 1,000: the limit is at 585.8. Risks 0, 585, 586, 1,000: 1, 1, 2, 2. With `n` 1 all are 1.
18. `n` 2, `top` 0, risks 0, 500, 1,000, the last with `use` 0: `V` is 500, classes 1, 2, 0.
19. Risks 0, 0 with `top` 0: refused. Risk 11 with `top` 10: refused. Risks -1, and 5 with `use` 0, with `top` 0: -1, 0, and `V` is 0.

**Slope**, in pixels of 30 m by 30 m unless said, heights in cm.

| | Heights | Slopes |
|---|---|---|
| 20 | three rows of 0 300 600 | 5,711 everywhere, also at the edge |
| 21 | two rows of 0 3,000 | 45,000 |
| 22 | two rows of 0 100 600 | 1,909 5,711 9,462 in both |
| 23 | 0 300 missing 900 / 0 300 600 900 | first row 5,711, 5,711, missing, missing. The last pixel has no neighbour in its row |
| 24 | one row of 0 300 | missing |
| 25 | 0 300 / 200 500, pixels 30 m wide and 20 m high | 8,049 |
| 26 | two rows of 0 1,000,000, pixels of 1 m | 89,994 |

## 11. Points made explicit

The second program found these places open. They are decided as it read them.

1. *Edges and the end of the grid* (section 5). Beyond the grid there is no edge. A last row or column without a source is on the grid, has `inside` 0, and with `border` = 1 is an edge. So a district that fills its map can have an edge in the south and the east, and none in the north and the west. A map with a margin outside the district does not have this. 2 by 2 pixels, all forest and inside: with pixels of 30 m the distances are 50 25 0, 25 25 0 and 0 0 0; with 25 m all are -1.
2. *`V`* (section 7) is 0 when no pixel with `use` = 1 has a known risk, also when `top` is given.
3. *`sure`* (sections 3 and 8). Narrower bounds than asked for are allowed, so one program can be sure where another is not. If it is not decided whether a centre lies beyond the last source row or column, the smaller number is -1. If the number of rows or columns is not decided, the smaller one is taken. All other results are still given and follow from the numbers that were taken. A pixel with a missing slope is sure.
4. *Refusals* (section 9). Each input that is named is a reason of its own, in the order of the line: `H` before `W`, `dx` before `dy`, `s1` before `s2`. The four sides are one reason. Program B looks at all risks before any `use`, and program C at the lengths of both lists before the sizes in either. The number of pixels of program B is the length of `risk`.
5. A `kind` that is neither word is refused before everything else. `x0` changes no result with `degrees` and is only checked. With `metres`, `x0` and `y0` are not checked.
6. The size of the source has no limit in the rule. A program that holds the maps may set one, and has to say it.
7. `north` at 30° is 3,658,789,324.855, which is .86 to the nearest hundredth and not .85 as section 3 has it.

The examples of section 10 do not see these mistakes, so a program needs its own examples for them: a centre on a line between two source rows; state 0 and not -1 for a new pixel without a source; a change from 0 to -1; losses outside the district in section 6; a risk above `top` where `use` is 0; a map of the wrong size that also has a wrong value.
