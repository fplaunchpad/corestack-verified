# From pixels to watersheds, and from weeks to causes of a drought: the rule in words

For the drought layers of CoRE Stack at revision `d5cdc25d`. Draft of 28 December 2026. **CHOICE**, `code letters` and *Code* as in [rule_1.md](rule_1.md). [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong.

| Section | Question | Entry |
|---|---|---|
| 2 | which pixels belong to a watershed, and its area | 72 |
| 3 | mean, ratio and median over the pixels of a watershed | 73 |
| 4 | what is stored of a number in 16 bits | 77 |
| 5 | the mask of India with a margin | 75 |
| 6 | a map put together from tiles | 76 |
| 7 | weeks of each class, how often and how strong | 68 |
| 8 | the most frequent class of an index over a season | 70 |
| 9 | what explains the drought windows of a season | 71 |

Sections 2 to 6 are about maps, 7 to 9 about the weeks of one watershed. The two halves share nothing but section 1. Each section is a question of its own.

**What is new.** [native/source/season](../../../native/source/season/cells_spec.ml) proves which pixels have their centre in a watershed. New are the pixels of a watershed without a centre, overlapping watersheds, and the area. [native/indices](../../../native/indices/rule.md) and [native/onset](../../../native/onset/rule.md) prove a mean, a ratio and half a median inside the figures that use them. Section 3 has them for any values. The labels, levels and classes of sections 7 and 9 are those of [native/drought](../../../native/drought/drought_spec.ml), with the same units. New is all that is made of them.

## 1. Numbers

- Every input is a whole number, or an exact fraction where that is said. Sums, products and quotients are exact. Rounding happens once, when a result is given out.
- **Nearest** is the largest whole number that is at most v + 1/2, so a half goes up and -2.5 gives -2. **Down** is the largest whole number that is at most v, **up** the smallest that is at least v.
- **Positions** are on the plane of the MODIS images, in units of 10^-15 m, x to the east and y to the north. The corners of an outline are given on this plane. How they come from degrees is `flat` in [cells_spec.ml](../../../native/source/season/cells_spec.ml), and not part of this rule. Edges are straight on the plane.
- **A grid** has its north-west corner (`x0`, `y0`), the side `s` of its square pixels, an even number above 0, and its rows and columns, `down` and `across`. Row 0 is in the north, column 0 in the west. Pixel (r, c) is the square from x0 + c s to x0 + (c + 1) s, and from y0 - (r + 1) s to y0 - r s. Its *place* is r · `across` + c. For MODIS `s` = 463,312,716,527,777,750, and the corner of the whole grid is at x = -20,015,109.354 m and y = 10,007,554.677 m.
- **In an outline**: as in section 2 of [rule_1.md](rule_1.md). A centre on a west or south side is in, one on an east or north side is out.
- **Refusals**: the reasons of a section are looked at in the order of its list, and the first that holds is the answer. There are no figures then.
- In every list of positions, a corner not from -10^23 to 10^23 is refused as *Corner*, which comes right after *Grid*. A ring with fewer than 3 corners is not refused.

## 2. The pixels of a watershed

**Input.** A grid, and a list of `W` outlines, the watersheds.

**Rule.**

1. A pixel is *inside* a watershed when its centre is in the outline.
2. With `claim` = `last` a pixel that is inside several watersheds is kept only for the last of them in the list. With `claim` = `each` it is kept for all.
3. A watershed with at least one pixel after step 2 has these pixels.
4. Any other watershed has the pixels that it *touches*: those that are inside it by step 1, and those with an edge of the outline that has a point strictly within the square, not only on its sides. An edge joins each corner of a ring to the next, and the last to the first. `claim` plays no part here. So a touched pixel can belong to several watersheds.

With `claim` = `each` no pixel is inside by step 1 here. With `last` there can be some, all taken by later watersheds. A square that no edge enters and whose centre is not inside shares no area with the watershed. The reverse does not hold: an outline without area can touch a pixel.

**Answer.** For each watershed, in the order of the list, the places of its pixels in growing order, and 1 if they are only touched, else 0. A watershed outside the grid has no pixels, and 0. Only pixels of the grid are given.

**The area** of a watershed on the plane: for each part the area of the points that are in an odd number of its rings, and for the parts the area of the points that are in at least one. It is given as the nearest whole number of hundredths of a square metre. It does not depend on the grid. The plane keeps areas, so it is the area on the sphere of MODIS, but for edges, which are straight on the plane.

**Refused:** 1. *Grid*: `s` not even or not from 2 to 10^20, `down` or `across` not from 1 to 100,000, `x0` or `y0` not from -10^23 to 10^23. 2. *Corner*. 3. *List*: `W` not from 1 to 1,000,000.

> **CHOICE, a small watershed takes all pixels that it touches**, each as a whole. *Code*: the same. It could also take the pixel under its centre, or weigh the pixels by the shared area.
>
> **CHOICE, `claim`.** *Code*: `last`. Watersheds should not overlap, and then the two are the same. If two lie on each other, `last` leaves the first without pixels by their centre, so it takes the touched ones, also those that the other has. We recommend `each`.
>
> **CHOICE, the area is on the sphere.** *Code*: the same. It is not the area on the ellipsoid of [native/ground](../../../native/ground/README.md) ([#155](https://github.com/fplaunchpad/core-stack-backend/issues/155)).

**Examples.** `x0` = 0, `y0` = 4 s, 4 rows and 5 columns. Lengths are in pixels, from the south-west corner of the grid.

1. A square from (0, 0) to (2, 2): places 10, 11, 15, 16, inside.
2. From (0.5, 0.5) to (2.5, 2.5), with its sides through centres: 10, 11, 15, 16.
3. From (0.6, 0.6) to (1.4, 1.4), no centre inside: 10, 11, 15, 16, touched.
4. From (1, 0.1) to (1.4, 0.4), with its west side on the side of two pixels: 16, touched.
5. A line from (0.1, 0.1) to (0.9, 0.1), a ring of two corners: 15, touched. An outline without a corner, or one to the west of the grid: no pixels, 0.
6. Two watersheds from (0, 0) to (2, 1) and from (1, 0) to (3, 1): `each` gives 15, 16 and 16, 17. `last` gives 15 and 16, 17.
   Two from (0, 0) to (2, 1), alike: `last` gives 15, 16 touched and 15, 16 inside. One from (0, 0) to (3, 3) and after it the whole grid: 5, 6, 7, 10, 11, 12, 15, 16, 17, touched.
7. A square from (0, 0) to (3, 3) with a hole from (1, 1) to (2, 2): 5, 6, 7, 10, 12, 15, 16, 17. Its area is 8 s², on MODIS 171,726,939 hundredths of a square metre.

## 3. Figures of a group

**Input.** `n` members and `G` groups. For each member its group from 1 to `G`, a value that can be missing, for the ratio a second value that can be missing, and a weight. A value is a whole number in any one unit. For pixels of 500 m the weight is 1. For rain cells it is the number of pixels of the watershed in the cell.

**Rule**, for each group on its own. The order of the members has no effect.

- **Mean.** Over the members with a value: the sum of weight times value, over the sum of the weights. Missing when no member has a value.
- **Ratio.** Over the members with both values: the sum of the first over the sum of the second. The weights are not used. Missing when no member has both, or when the sum of the second is 0 or below.
- **Median.** Over the members with a value: let H be the sum of their weights. The lowest of these values v for which the weights of the members with a value of at most v are at least H / 2. If exactly half is reached at v, it is v, and not a mean with the next. Missing when no member has a value.

**Answer.** For each group from 1 to `G` the figure. Mean and ratio are given as `times` · v, rounded by `turn`: `nearest`, `down` or `up`. The median is given as it is. "Missing" is a mark of its own and not a number.

**Refused:** 1. *Size*: `n` not from 0 to 10,000,000, or `G` not from 1 to 1,000,000. 2. *Group*: a group not from 1 to `G`. 3. *Weight*: not from 1 to 1,000,000. 4. *Value*: not from -10^12 to 10^12. 5. *Times*: not from 1 to 1,000,000.

> **CHOICE, `turn`.** *Code*: nothing is rounded here. When the figure is compared with a limit, the exact fraction has to be used, or the rounding that keeps the side of the limit: VCI down and MAI up, as in [native/indices](../../../native/indices/rule.md).
>
> **CHOICE, a member without a value is left out**, and the answer does not say how many were. *Code*: the same. For a week of rain the proved rule makes the whole week missing: that is `strict` in section 4 of [rule_1.md](rule_1.md).

**Which figure uses what.** VCI: the mean over the cropland pixels. MAI: 100 times the ratio of ET and PET over the cropland pixels. Rain, normal and SPI: the mean over the rain cells. Onset: the median of the days of the rain cells.

**Examples.** Groups 1 1 1 2 2 3, values 10, missing, 15, 7, 8, missing, second values 20, 5, 0, missing, 0, 4, weights 1, 9, 3, 2, 2, 5, and `G` = 4.

1. *Mean*: 55/4, 15/2, missing, missing. With `times` 1 and `nearest`: 14 and 8, with `down` 13 and 7.
2. *Ratio*: 25/20 = 5/4 for group 1. Group 2 has one member with both values, 8 and 0, and is missing. Groups 3 and 4 are missing.
3. *Median*: 15, 7, missing, missing. In group 1 the 10 has weight 1 of 4. In group 2 the 7 has 2 of 4, which is half.
4. Values 1, 2, 3 with weights 1, 1, 2: median 2.

## 4. What is stored in 16 bits

**Input.** A value v, an exact fraction or missing. `scale`, a whole number from 1 to 1,000,000. `kind`, with its lowest and highest number and the code for missing:

| `kind` | Lowest | Highest | Missing |
|---|---|---|---|
| `int16` | -32,767 | 32,767 | -32,768 |
| `uint16` | 0 | 65,534 | 65,535 |

**Rule.** If v is missing, the code for missing is stored. Otherwise k is v · `scale`, rounded to the nearest whole number. A half goes to the even one of the two with `half` = `even`, and up with `half` = `up`. Then: below the lowest, the lowest is stored; above the highest, the highest; else k. Rounding comes first, and the limits after it.

**Answer.** The stored number and a word: `missing`, `low`, `high` or `kept`. *Reading back*: the code for missing is missing, any other number is k / `scale`. When it was `kept`, this is at most 1/(2 · `scale`) from v.

**A limit.** With a limit L, an exact fraction, and `side`, the answer also says whether storing moves the value to the other side. For `side` = `below` that is when exactly one of v < L and k / `scale` < L holds, for `upto` with ≤. k is the stored number. A missing value never moves.

**Refused:** 1. *Scale*.

> **CHOICE, `half`.** *Code*: `even`. It matters only for exact halves.
>
> **CHOICE, too large or too small.** *Code*: the limit is stored and nothing says so. Here the word does.
>
> **CHOICE, what may be compared with a limit.** A stored number should not be, unless its `scale` makes that safe. The code does it for VCI, MAI (fault 1), the area sown ([#991](https://github.com/fplaunchpad/core-stack-backend/issues/991)) and SPI ([#210](https://github.com/fplaunchpad/core-stack-backend/issues/210)).

| Stored in the code | `scale` | `kind` |
|---|---|---|
| VCI, MAI, deviation of the rain, onset day | 1 | `int16` |
| ET and PET of a window, mm | 10 | `int16` |
| SPI | 100 | `int16` |
| NDVI, NDWI | 10,000 | `int16` |
| area sown, percent | 1 | `uint16` |
| share of land with a kharif crop | 10,000 | `uint16` |

**Examples.**

1. `scale` 1, `int16`: 39.6 gives 40. 2.5 gives 2 with `even`, 3 with `up`. -2.5 gives -2 with both. -3.5 gives -4 with `even`, -3 with `up`.
2. 32,767.4 gives 32,767, `kept`. 32,767.5 gives 32,767, `high`. -40,000 gives -32,767, `low`. Missing gives -32,768.
3. `uint16`: -0.5 gives 0, `kept`. -1 gives 0, `low`. 65,535 gives 65,534, `high`. Missing gives 65,535.
4. *Limits.* 39.6 with L = 40, `below`: moved. 50.4 with L = 50, `upto`: moved. -1.5024 at `scale` 100 with L = -1.5, `below`: moved. 39.4 with L = 40: not.

## 5. The mask of India

**Input.** The outline of India as one outline, all parts together. `reach`, a whole number of 10^-15 m. The corner (`x0`, `y0`) and the side `s` of the grid of the whole world, whose rows and columns have no limit here.

**The part of the grid.** Let the corners reach from x = a to b and from y = c to d. The first column is down((a - `reach` - x0) / s), and the first after the last is up((b + `reach` - x0) / s). The first row is down((y0 - d - `reach`) / s), and the first after the last is up((y0 - c + `reach`) / s). These can be below 0.

**Rule.** A pixel of this part is in the mask when some point of its square, sides included, is at most `reach` away from some point of the outline. The points of the outline are those in it by section 1 and those on its edges. The distance is the straight one on the plane, and exactly `reach` is near enough. No root is needed: squares can be compared.

**Answer.** The first row and column, the rows and columns of the part, and 1 or 0 for each of its pixels, row by row.

**Refused:** 1. *Grid*: `s`, `x0` and `y0` as in section 2. 2. *Corner*. 3. *Reach*: not from 0 to 10^20. 4. *No outline*: no corner. 5. *Size*: the part has more than 100,000 rows or columns.

> **CHOICE, a round margin.** *Code*: 10 km, with arcs drawn as straight pieces, up to 340 m short in our runs. Its mask is a part of this one. The pixels that differ are at the edge of the margin.
>
> **CHOICE, 10 km on the plane.** *Code*: the same. On the ground that is between 6.8 and 14.7 km in the northeast, depending on the direction. As a margin around India it does no harm.
>
> **CHOICE, which outline.** *Code*: the mainland. The watersheds of the Andaman and Nicobar Islands have no figures. The guide of the code says so.

**Examples.** The grid begins at x0 = 0 and y0 = 10 s. Lengths are in pixels.

1. A square from (3.2, 3.2) to (3.4, 3.4), `reach` 0.5: first row 6, first column 2, 2 rows and 2 columns, all 1.
2. A square from (3, 3) to (4, 4), `reach` 0: first row 6, first column 3, one pixel, 1. Its neighbours touch the outline too, but are not in the part.
3. Three corners at (3.5, 3.5), `reach` 0.6: from row 5 and column 2, 3 by 3 pixels, 0 1 0 / 1 1 1 / 0 1 0. The squares at the corners are 0.71 away.

## 6. A map from tiles

**Input.** `size`, the rows and columns of a tile. A list of tiles, each with its numbers `h`, from the west, and `v`, from the north, a number `made` that says when it was made, and its `size` by `size` values. A part of the grid: `row0`, `col0`, `down`, `across`. The mask, 1 or 0 for each of its pixels. `gap`, the value for no data.

**Rule.**

1. Of several tiles with the same h and v the one with the largest `made` counts, and among equals the first in the list.
2. Pixel (r, c) of the part lies in row R = `row0` + r and column C = `col0` + c of the whole grid. It is in the tile with v = down(R / `size`) and h = down(C / `size`), at row R - v · `size` and column C - h · `size` of the tile.
3. Its value is the one of the tile there, as it is, when its mask is 1 and the tile is in the list. Otherwise it is `gap`. A value of the tile can be `gap` itself.

**Answer.** The values row by row, and the tiles that are *missing*: those with at least one pixel of mask 1 that are not in the list, each once, by h and then by v.

**Refused:** 1. *Size*: `size` not from 1 to 10,000, `down` or `across` not from 1 to 100,000, `row0` or `col0` not from -10^9 to 10^9. 2. *Mask*: not one value 0 or 1 for each pixel. 3. *Tile*: any tile in the list without `size` rows of `size` values, also one that is not used. Values and `gap` can be any whole numbers from -2^31 to 2^31 - 1, and `h`, `v` and `made` any from -10^18 to 10^18. Others are refused as *Tile* too.

> **CHOICE, missing tiles are named by the mask.** *Code*: a tile counts as missing only if the same year has it on another date. So a tile that is not there for the whole year is not noticed (fault 2).

**Examples.** `size` 2. The four values of tile k are 10k + 1, 10k + 2 / 10k + 3, 10k + 4.

1. Tiles, as (h, v, made): k = 1 is (0, 0, 5), k = 2 is (1, 0, 5), k = 3 is (1, 0, 7), k = 4 is (0, 1, 5). `row0` 1, `col0` 1, 2 rows, 3 columns, mask 1 1 1 / 1 1 0, `gap` -9. Values 14 33 34 / 42 -9 -9. Missing: (1, 1).
2. *Below 0.* Tile k = 1 is (-1, 0, 1). `row0` 0, `col0` -1, 1 row, 2 columns, mask 1 1: 12 -9. Missing: (0, 0).
3. A tile with one value and `size` 2: refused, *Tile*.

## 7. Weeks of each class

**Input.** The 25 labels of a watershed for the weeks 19 to 43, each 0 none, 1 mild, 2 moderate or 3 severe, as [native/drought](../../../native/drought/README.md) gives them. The standard week of the onset, 19 to 43, or -1 when it is not known. `crop`, 1 if the watershed has cropland, else 0.

**Rule.** Only the weeks from that of the onset to week 43 count. There are 44 - onset of them.

- *Weeks in the season*: 44 - onset.
- *Weeks in class* k, for k from 0 to 3: how many of them have the label k.
- *How often* at k: how many have a label of at least k.
- *How strong* at k: the mean label of these weeks, as the nearest whole number of thousandths. If there are none, it is missing with `empty` = `missing`, and 0 with `empty` = `zero`.

Without an onset nothing is given. With `crop` 0 only the weeks in the season are given.

A label before the onset has no effect, whatever it is. The four classes add up to the weeks in the season, and *how often* at 0 is that number too. *How strong* at 3 is 3,000 when there is a severe week.

**Refused:** 1. *Labels*: not 25 numbers from 0 to 3. 2. *Onset*: not -1 and not from 19 to 43. 3. *Crop*: not 0 or 1.

> **CHOICE, `empty`.** *Code*, local: `zero`. A mean over no week is no mean, so we recommend `missing`.
>
> **CHOICE, a half goes up.** *Code*: a half goes to the even number. The two differ only in a season of 16 weeks, or for 16 weeks of at least class k: a sum of 1 gives 63 here and 62 in the code.
>
> **CHOICE, the season ends with week 43**, 28 October. *Code*, Earth Engine: weeks start until 31 October, and look into November ([#176](https://github.com/fplaunchpad/core-stack-backend/issues/176)).

**Examples.**

1. Onset 39, labels 0, 1, 2, 3, 3 from there on: 5 weeks. In class 1, 1, 1, 2. How often 5, 4, 3, 2. How strong 1,800, 2,250, 2,667, 3,000.
2. Onset 43, label 0: how strong 0, missing, missing, missing. With `zero` 0 for all.
3. Onset 28, one label 1 and 15 labels 0: how strong at 0 is 62.5 thousandths, given as 63.
4. Onset 30 and `crop` 0: 14 weeks and nothing else. Onset -1: nothing.

## 8. The most frequent class of an index

**Input.** One index of one watershed over a season: 1 to 60 values, one for each window, in the units of [native/drought](../../../native/drought/README.md). VCI is in hundredths of a percent, a value when from 0 to 10,000. MAI is in hundredths of a percent, a value when from 0 to 10,000 with `limits` = `script`, and to 100,000 with `limits` = `manual`. SPI is in thousandths, a value when from -100,000 to 100,000. Any other number is missing.

**Classes.** They are numbered from 1, the wettest or greenest, to the driest.

| Index | `limits` | 1 | 2 | 3 |
|---|---|---|---|---|
| VCI | `script` | above 6,000 | above 4,000 to 6,000 | 4,000 and below |
| VCI | `manual` | 6,000 and above | 4,000 to below 6,000 | below 4,000 |
| MAI | `script` | above 5,000 | above 2,500 to 5,000 | 2,500 and below |
| MAI | `manual` | above 7,500 | above 5,000 to 7,500 | 5,000 and below |

SPI has eight classes, the same for both: 1 above 2,000; 2 above 1,500 to 2,000; 3 above 1,000 to 1,500; 4 above 0 to 1,000; 5 above -1,000 to 0; 6 above -1,500 to -1,000; 7 above -2,000 to -1,500; 8 at -2,000 and below. A value at a limit is in the drier class, but for VCI with `manual`.

**Rule.** Count the values in each class. The answer is the class with the most, and the number of its values. Among equals it is the drier one, with the larger number. If no value is there, the class is 0 with `empty` = `missing`, and the driest one with `empty` = `worst`. The number is 0 in both.

The rule decides on the whole numbers that it is given. Whoever rounds them has to do it so that no limit is crossed.

**Refused:** 1. *Windows*: not from 1 to 60 values.

**Beside it** the code has two sums over the windows of a season. *Trigger windows*: how many windows have a trigger of section 9. *Dry windows*: how many have a dry spell. The rule for both is the count of the windows with a 1. *Code*: the second also adds the length of the longest dry spell (fault 4). And it has the class of the area sown, in percent of the usual area: 3 at 33.3 and below, 2 above 33.3 to 50, 1 above 50 or missing.

> **CHOICE, `limits`.** *Code*: `script`. `manual` has the limits of the drought classes. We recommend `manual`, so that the class of an index is the same everywhere.
>
> **CHOICE, `empty`.** *Code*: `worst`. A watershed without any value is then "poor" and "extremely dry". We recommend `missing`.
>
> **CHOICE, all windows count**, also those before the onset if they are given. *Code*: the Earth Engine layer has only windows from the onset on.
>
> **CHOICE, among equals the drier.** *Code*: the same.

**Examples.**

1. VCI 3,999, 4,000, 4,001, 6,000, 6,001: classes 3, 3, 2, 2, 1 with `script`, and 3, 2, 2, 1, 1 with `manual`.
2. SPI -2,000, -1,999, -1,500, -1,000, 0, 1, 1,000, 1,500, 2,000, 2,001: 8, 7, 7, 6, 5, 4, 4, 3, 2, 1.
3. VCI 1,000, 7,000, missing, 7,000, 1,000: class 3 with 2 values. Only missing values: 0 and 0, with `worst` 3 and 0.

## 9. What explains the drought windows

**Input**, for one watershed and season:

- the standard week of the onset, 19 to 43, or -1; `crop`, 1 or 0;
- for each of the 22 windows that start in weeks 19 to 40: `dry` and `scanty`, each 1 or 0; SPI, VCI and MAI in the units of section 8, -1 for a missing VCI or MAI and -1,000,000 for a missing SPI;
- the area sown and the usual area, in one unit, -1 when missing;
- `least`, the drought weeks that make a drought year; `top`, how many causes are listed.

`dry` says that each of the four weeks has less than half its normal rain. `scanty` is class 2 of section 5 in [rule_1.md](rule_1.md), with `manual`. Missing rain gives 0 for both.

**Rule.**

1. *Triggers* of a window: `dry`; `scanty`; and `spi`, when the SPI is there and below -1,500. A window *counts* when it starts in the week of the onset or later and has at least one trigger.
2. *Levels*, 0 normal, 1 moderate, 2 severe, as in [native/drought](../../../native/drought/drought_spec.ml). VCI: 2 below 4,000, 1 below 6,000, else 0. MAI: 2 at 5,000 and below, 1 above that to 7,500, else 0. Area sown: 2 when 4 · sown ≤ 3 · usual, else 1 when 20 · sown < 17 · usual, else 0. A missing value has level 0, and so has the area sown when the usual area is 0 or missing.
3. *Class* of a window that counts: 3 severe, when at least two levels are 2 and none is 0. Else 2 moderate, when at least two levels are not 0. Else 1 mild.
4. *Label* of a week from 19 to 43: the largest class of the windows that count and start in this week or in one of the three weeks before it, 0 when there is none.
5. *Drought weeks*: how many weeks from the onset to week 43 have a label of 2 or 3. The season is a *drought year* when they are at least `least`.
6. In a drought year, a *cause* is the class of a window with its three triggers and its three levels. Count for each cause the windows that have it. Do so once for the windows of class 2 and 3 together, and once for those of class 1.
7. Each list is put in order: first the cause with more windows. Among equals the higher class. Then by triggers, in this order: `spi`; `dry` and `spi`; all three; `dry` and `scanty`; `dry`; `scanty` and `spi`; `scanty`. Then by the level of VCI, then of MAI, then of the area sown, each in the order moderate, normal, severe. The first `top` are given.

This is the order of the letters in the texts of the code. No two causes are equal in all of these, so the order is always settled.

**Answer.** Without an onset or with `crop` 0: *not known*. Else the drought weeks, and whether it is a drought year. In a drought year also, for each of the two lists: the first `top` causes with their windows, the number of all windows in the list, and the number of different causes. A list can be empty.

**As text**, if it is wanted: the class, a colon, the triggers in the order dry spell, scanty rain, SPI with " + " between them, and the levels, as in `severe: dry spell + SPI; VCI severe, MAI moderate, area sown severe`.

**Refused:** 1. *Windows*: not 22. 2. *Onset*: not -1 and not from 19 to 43. 3. *Flag*: `crop`, `dry` or `scanty` not 0 or 1. 4. *Value*: SPI not from -100,000 to 100,000 and not -1,000,000; VCI not from -1 to 10,000; MAI not from -1 to 100,000; an area not from -1 to 10^17. 5. *Least*: not from 0 to 25. 6. *Top*: not from 1 to 22.

With `least` 0 every season that is known is a drought year, also one without a drought.

> **CHOICE, `least`.** *Code*: 6, more than five weeks. The report and the filters take 5 ([#218](https://github.com/fplaunchpad/core-stack-backend/issues/218)).
>
> **CHOICE, weeks for the year, windows for the causes.** *Code*: the same. Two bad windows in a row make five drought weeks and two counts. The numbers in the lists are windows of four weeks that overlap, so they must not be read as weeks.
>
> **CHOICE, `top` = 3.** *Code*: 3. It does not say what was left out. The two numbers after the list do.
>
> **CHOICE, a missing index is normal.** *Code*: the same. So "VCI normal" can mean that there is no VCI.
>
> **CHOICE, which of the two rules.** This is the local one. The older script has 21 numbered paths and scores, other limits, and known faults (boundary). We recommend this one.

**Examples.** *Calm* is a window without a trigger. Unless said, windows are counted from week 19.

1. Onset 21, sown 80 of 100. Five calm windows, then three with all triggers, SPI -2,000, VCI 3,000 and MAI 4,000, then one with `scanty`, SPI 0, VCI 5,000 and MAI 6,000, then calm. The labels are 3 from week 24 to 29, and 2 in week 30: 7 drought weeks. First list: severe with all triggers, VCI and MAI severe and area sown moderate, 3; moderate with `scanty` and all levels moderate, 1. Second list: empty.
2. Two such windows with `dry`, sown 100 of 100: 5 drought weeks, no drought year. With `least` 5 it is one, with 2 windows in the first list.
3. *All once.* Onset 19, sown 80 of 100. VCI 5,000 and MAI 6,000 in four windows with `dry`, `scanty`, SPI -1,501, and `dry` and `scanty`. Then one with `dry`, VCI 1,000 and MAI 1,000. The first list: the severe one, then moderate with `spi`, then moderate with `dry` and `scanty`. There are 5 different causes.
4. SPI -1,500 or missing in all windows, no other trigger: 0 drought weeks.

## 10. Points made explicit

The second program found these places open. Step 4 of section 2 was corrected by it: the code gives a watershed without pixels all that it touches, its middle included.

1. *A watershed partly beyond the grid*: only pixels of the grid count in step 3. If no centre inside it lies on the grid, it has the pixels of the grid that it touches.
2. *A ring with one corner* has an edge from the corner to itself, and touches the pixel around it.
3. *The mask with `reach` 0 and an outline without width along a line of the grid* has 0 columns or rows. It is empty and not refused. In the same way a square that lies just outside the part of the grid, and exactly `reach` away, is not in the mask, though "exactly `reach` is near enough" inside it. With `reach` 5, squares of 10 and one corner in the middle of a square, the mask is that one square, and its four neighbours are exactly 5 away.
4. *Values without effect* are checked and refused all the same: `times` for the median, the weights for the ratio, the labels and windows before the onset, and all windows without an onset or with `crop` 0. Second values are only looked at for the ratio.
5. *A list of values that is longer than the list of groups*, or shorter, is refused before everything else in section 3.
6. *The class of the area sown* in section 8 takes the exact percent or missing. 33.3 is 333/10, so a third is class 2. It is no part of the most frequent class.
7. In a season that is no drought year there are no lists of causes. The labels are given with the causes.
8. In section 9 the level of the area sown never settles the order, as it is one for the season.

The examples of the rules miss many small mistakes. A program needs its own for ties, for the 10 cells to each side, for equal areas, and for the exact limits of section 9.

## 11. What a reader of the figures has to look at

These change no answer. They came up in reviews of the proofs: 1 to 7 for [sections 7 to 9](../../../native/dry_weeks/README.md), 8 to 11 for [sections 2 to 6](../../../native/drought_layers/README.md).

1. *A late onset.* Drought weeks are counted from the onset to week 43. With `least` 6 a season whose onset is in week 39 (24 September) or later can never be a drought year, however bad it is, and with `least` 5 from week 40 on. With an onset in weeks 41 to 43 no window can count at all, and the answer is 0 drought weeks as in a good season. The code of CoRE Stack looks for the onset until 31 August, which is in week 35, so this does not happen there. It matters to anybody who takes another onset.
2. *What is missing makes a drought look milder.* A missing index has the level normal, and no window with a normal level is severe. So without the area sown no window can be severe, and without VCI and MAI all are mild and there are 0 drought weeks. The answer does not say that something was missing.
3. *SPI of exactly -1,500* is in class 7 of section 8, the second driest, as is every value down to just above -2,000. In section 9 it is no trigger, and the values below it are.
4. *MAI above 100 percent* is missing in section 8 with `script`, and a level like others in section 9.
5. *The most frequent class* can rest on one value among many missing ones. The answer gives the number of its windows, and not how many had a value.
6. *A negative percent of the area sown* gives class 3 in section 8, the worst. In section 9 a missing area is -1, so a caller who uses that here too gets the worst class for a missing value.
7. *The area sown has two pairs of limits*: 33.3 and 50 percent in section 8, 75 and 85 percent in section 9. They come from the two programs of CoRE Stack. With 70 percent of the usual area sown the first gives the best class and the second the worst.
8. *A small area gets pixels much larger than itself.* An area without the centre of a pixel has all that it touches. Of the villages of Chintamani, taken as areas, one of 15 ha gets 5 pixels, about 107 ha, so its figure is mostly that of its neighbours. None of the 114 watersheds there is such a case: their pixels and their areas differ by 2.2% (median) and at most by 11.6%.
9. *A number that stands for "no data" has to be made missing before it comes here.* With 24 pixels of VCI 45 and one of -9999 the mean is -357. MODIS evapotranspiration has codes from 32,701 on, for water, towns and bare land.
10. *A mean can rest on a few pixels.* 2 of 25 pixels with a value decide it.
11. *The median of two groups of equal weight is the lower one*: onsets on day 166 and 201 give 166.
