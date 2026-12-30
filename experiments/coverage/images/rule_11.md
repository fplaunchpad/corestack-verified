# The place of a pixel, its cells of weather, and its zone: the rule in words

For 34 and 36 of CoRE Stack at revision `800ff992`, which count in part because a caller works out where the pixel lies, and for the same places in the monthly half of 35. This file replaces those numbers by stored ones. All else is rule 1, 8, 9 and 10, whose sections are named. Draft of 30 December 2026.

*Run* means asked on Earth Engine or worked out by a script in [runs/11](runs/11), *read* means from the code or a page only. **CHOICE** is a decision for the team, *Code* what CoRE Stack does.

## 0. The answer in short

| Missing step | From which stored numbers | Complete? | New proofs |
|---|---|---|---|
| 34, 35: place between four cells of the weather | longitude and latitude of the pixel | yes: an exact fraction | none in Lean |
| 34, 35: mean of 16 cells | the cells of GLDAS and their place in its grid | yes: an exact fraction, with odd weights at the coast | none in Lean |
| 34: the zone | the outline of the area and those of the zones | yes, with sides straight in degrees. Earth Engine takes great circles | none: the test of [native/places](../../../native/places/README.md) |
| 36: place between four cells of MODIS | longitude and latitude of the pixel, or its row and column in a grid of degrees | yes: one cosine with bounds | the bounds of [slopes](../../../native/image_chains_2/slopes/README.md) for cos φ and any fraction φ |
| all: longitude and latitude of a pixel of **UTM** | zone, row, column | **no**, stays an input | sine, cosine, their hyperbolic forms, arctangent, root and logarithm, see section 6 |

**What this means.** With the position in degrees as an input, 34, 36 and the evapotranspiration half of 35 can be complete, and nothing is left to the caller but to look up stored numbers. But the code works on pixels of UTM, so for its own pixels one conversion of coordinates stays outside. We count the position as a stored fact of the pixel, like its class or its weight: the question is about a place on the earth, and longitude and latitude name it. Beside each entry stands that the conversion from UTM is not proved.

**In UTM or in degrees?** *Read*: the weather is put on the grid of each Landsat scene (`aet.py:174`, `:191`), and PET on that of one scene of the year (`helper.py:496-516`, `pet.py:68`). The code takes the one that `first()` gives and does not sort, so it need not be the earliest. A region has one grid, also when it lies in two zones of UTM. Both are UTM with 30 m. Tehsils are exported on that grid. Whole zones are exported in degrees (`helper.py:233-245`), but the values are still made in UTM before. *Run*: an output pixel in degrees shows the pixel of the scene in which its centre lies, for 64 of 64. So its own centre is up to 21 m, 0.046 of a MODIS cell, from the place that was used. Only without any Landsat scene in the year is the grid itself in degrees.

## 1. Numbers

As in rule 9, section 1: whole numbers and `M`, exact fractions, one rounding with a half up at the end, one name for a refusal. **Down**(v) is the largest whole number that is at most v, and the *rest* of v is v - down(v).

## 2. The position

λ is the longitude and φ the latitude of the centre of the pixel, in degrees, as exact fractions. Two forms:

- `point`: whole numbers x and y, and `under` from 1 to 10^18. λ = x / `under`, φ = y / `under`.
- `grid`: whole numbers `west` and `north`, `size` from 1 to 10^18, `under` as above, and `column` and `row` from 0 to 10^7, counted from 0 at the north-west corner. λ = (2 · `west` + (2 · `column` + 1) · `size`) / (2 · `under`) and φ = (2 · `north` - (2 · `row` + 1) · `size`) / (2 · `under`).

**Refused** as *Position*: a number outside its range, λ outside -180 to 180, or φ outside -60 to 60. The four ends are inside. The other whole numbers have no range of their own.

A pixel of UTM is given as `point`. At least 12 digits after the point are enough where all four cells have a value: 10^-12 of a degree is 2.4 · 10^-10 of a MODIS cell. Beside a missing cell they are not when the pixel lies on a line of centres, as a cell counts there or not. At longitude 0 and latitude 1/480, with the two upper cells missing and 32,000 in the lower ones, the answer is `M`, 2. With the latitude 0.002083333333 it is 4,000.

A **block** is a rectangle of stored cells of a grid: its first column and row, its width and height, from 1 to 400, and for each image its numbers row by row, from the north-west. It has to lie in the grid, or it is refused as *Block*, as for a width or height outside 1 to 400. A list of numbers of another length than width · height is no question. The rule picks the cells that it needs. If a cell with a weight above 0 is not in the block, the question is refused as *Cells*. A cell with weight 0 is not needed. The grids do not go round: beside the meridian of 180°, and for the weather next to 60° south, a cell with a weight above 0 can lie outside the grid, and then the question is refused as *Cells* too.

## 3. The place between four cells

For a pixel with the column C and the row L, *counted between centres*, the left column is k = down(C), the upper row r = down(L). With `right` = the rest of C and `down` = the rest of L the weights are

| lower left | lower right | upper left | upper right |
|---|---|---|---|
| (1 - `right`) · `down` | `right` · `down` | (1 - `right`) · (1 - `down`) | `right` · (1 - `down`) |

for the cells (k, r + 1), (k + 1, r + 1), (k, r), (k + 1, r). The value is that of rule 8, section 3, step 3, with `short`.

| Grid | Columns, rows | C | L |
|---|---|---|---|
| `degree`: whole degrees | 360, 180 | λ + 180 - 1/2 | 90 - φ - 1/2 |
| `quarter`: GLDAS | 1,440, 600 | 4(λ + 180) - 1/2 | 4(90 - φ) - 1/2 |
| `modis`: 463.3 m | 86,400, 43,200 | 240(180 + λ · cos φ) - 1/2 | 240(90 - φ) - 1/2 |

A tile h, v of MODIS begins at column 2,400 h and row 2,400 v.

**The cosine.** It is needed in C of `modis` only. L is an exact fraction. For λ = 0, for φ = 0 and for φ = ±60 the product is λ or λ/2, and all is exact. Else cos φ is no fraction (Niven, for a fraction φ from -60 to 60), and so C is none: it is never a whole number, and `right` is never 0. India needs φ from 6° to 38°.

**How it is decided** (36). Where C is an exact fraction, all is exact and decided, also when C is a whole number. In all other cases a program works with two bounds of C, at most 10^-30 apart. As cos φ is multiplied by at most 43,200, bounds of the cosine 10^-35 apart are enough. Those of `slopes` are 10^-40 apart.

1. If a whole number lies between the bounds or on one of them, the column is not decided. The figure is `M`, reason 5, for each window, and so is k.
2. Else, with r and `down` exact, the value of an image between the cells grows or falls all the way as `right` grows from one bound to the other, also when cells are missing. So its value lies between those at the two bounds. The images with all their cells are added first, once at each bound, as they share one column: their sum is A + B · `right`, and it too lies between its values at the two bounds. Take the smaller and the larger of these two sums. Of an image with a missing cell, one with a weight above 0 and no valid number, the smaller and the larger value are taken by themselves and added to them. If both sums give the same figure after rounding, this is the answer. Else it is `M`, reason 5.

Reason 5 may be given **only when** a whole number lies within 10^-30 of C, or when columns within 10^-30 of C give another figure, one column for all images with all their cells and for each image with a missing cell its own. In all other cases the figure has to be given. No real question is known that comes so close. With no missing cell the figure before rounding is A + B · `right` with fractions A and B. If B = 0 both sums are the same and the figure is decided, also when it is a tie: 100 and 180 in one image and 180 and 100 in the next give 280 / 16 = 17.5 everywhere, so 18. Else it is never a tie, and bounds that are close enough decide. With missing cells this fails, and a figure can stay open for any bounds. At latitude 45 and longitude 1/120 of a degree C is 43,199.5 + √2. With the block (43200, 10799, 2, 2) two images of 8 days with the numbers 7, 0, `M`, 0 and 8, 0, 8, 0 have the values 8√2 - 11 and 12 - 8√2. Their sum is exactly 1, so half of it is a tie that no bounds show, and the answer may be `M`, reason 5. Such a question was only met where it was made on purpose. An image that lacks both cells of one side has the same value at both bounds, and is no reason to leave a figure open: its value is used as an exact fraction.

*Run*, at 405 pixels in degrees and 405 of UTM in five places from Kerala to Assam ([grids_11a.py](runs/11/grids_11a.py), [places_11b.py](runs/11/places_11b.py)):

- The places of Earth Engine in `modis` are those of the table to 1.9 · 10^-6 of a cell. The latitude of WGS 84 goes into the sphere as it is. The rest comes from the stored transform, which is rounded: with its own constants, 463.3127165279165 m, the edge at -20,015,109.354 m and the radius 6,371,007.181 m, the difference is 1.2 · 10^-11.
- The line between four cells takes C and L as above, to 1.5 · 10^-11 for `modis` and 10^-14 for `degree`.
- With holes in a made-up image, the cells that are there are used alone, `leave`: 288 pixels, to 10^-12. This was only read for MODIS before.
- PET itself: at 264 pixels in Assam and Garhwal the line between the stored cells gives the value of Earth Engine to 2 · 10^-6.

> **CHOICE, the grid of MODIS.** *Code*: the stored transform. Here 240 cells in a degree, which is what the constants stand for. The difference of 2 · 10^-6 of a cell is about 10^-6 of a mm per day where neighbours differ by 40 stored units, the most that we met.

## 4. The weather of a day at the pixel

**Input.** The position. A block of GLDAS cells. 0 to 100 images, each with its time and, for each of the 17 quantities, the numbers of the block, in billionths, from -10^18 to 10^18 or `M`. `cells`: `degree` or `quarter`. `parts`: `code` or `alike`. `short`.

**Rule.** Take the images of the 24 hours by rule 8, section 3, step 2. For each quantity:

1. With `quarter` the number of a cell in an image is the stored one.
2. With `degree` a cell stands on 4 by 4 cells of GLDAS: column j of `degree` on the columns 4j to 4j + 3, and so for rows. They are four *groups* of 2 by 2. A group with n numbers, n from 1 to 4, has their mean, and the weight

   | n | 1 | 2 | 3 | 4 |
   |---|---|---|---|---|
   | `code` | 64 | 128 | 191 | 255 |
   | `alike` | 1 | 2 | 3 | 4 |

   The number of the cell is Σ weight · mean / Σ weight over the groups with a number, and `M` when none has one. With `alike` this is the mean of the numbers that are there.
3. The number of a cell for the day is the mean over the images in which it has one, or `M`.
4. The quantity is the line between the four cells by section 3. Each of the four counts alike, however few of its 16 are there.

*Run* ([cells_11c.py](runs/11/cells_11c.py), [coast_11g.py](runs/11/coast_11g.py), [means_11e.py](runs/11/means_11e.py)), for two quantities on 27 December 2022, coasts of south India, Gujarat and Bengal:

- 42 whole-degree cells with all 16: their mean, to 3 · 10^-5. 46 and 45 with some: `code` to 3 · 10^-5, which is the rounding of 32 bits. `alike` is up to 0.13 off for the soil water (kg per m²) and 0.0016 K for the air. The mean of the four means, each with the same weight, is up to 42 off.
- The four numbers are 1/4, 1/2, 3/4 and 1 in parts of 255, nearest. That this is how masks are held in 8 bits is our reading.
- Step 4 at 99 points beside a cell that is not full: to 5 · 10^-5. If such cells counted less, it would be up to 53 off.
- That step 2 comes before step 3 was seen with another product, with gaps from clouds, and not with GLDAS (rule 8, section 3, *Missing cells of GLDAS*). No cell of GLDAS had a number in some of the 8 images only.

> **CHOICE, `cells`.** *Code*: `degree`, by accident ([#1034](https://github.com/fplaunchpad/core-stack-backend/issues/1034)). We recommend `quarter`, with trees that were made with it.
>
> **CHOICE, `parts`.** *Code*: `code`. Rule 8 and rule 10 say "the mean of those that are there", which is `alike`. We recommend `alike`, as nobody chose 191.

## 5. The zone

**Input.** The *area*: one outline with the parts of all its watersheds. The *zones*: 0 to 100, each with a number from 1 to 100, all different, and an outline, in the order of the table. Corners are in 10^-15 of a degree. All together have at most 1,000,000 corners. A line without an area is a ring of two corners for each of its pieces.

**Rule.** The zone is the first in the list that the area touches. *Touch* is that of [places, section 2](../places/rule_1.md): a side of one and a side of the other have a point in common, or a corner of one is in the other. So a corner in common is enough. Sides are straight in degrees.

*Run* ([zones_11d.py](runs/11/zones_11d.py), [sides_11f.py](runs/11/sides_11f.py)):

- `filterBounds` takes made-up squares that share an area, a side or one corner, and one inside the other. It does not take one with a gap of 10^-8 of a degree, one in a hole, or one that is only in the surrounding rectangle. 13 cases, the same with both kinds of sides, and all as *touch* says.
- `first` gives the first in the order of the table, whatever its number.
- The table has 20 zones in the order **1 to 6, 16 to 20, 7 to 15**. A tehsil in zone 8 that touches zone 3 or 19 gets the trees of that one. The outlines have 580 to 77,601 corners, and those of zones 2 and 5 hold single lines too.
- The sides of all zones are great circles. A made-up square just north of a side of 10° was taken with these, and not with straight ones. In zones 3, 7, 8 and 9 the middle of a side is at most 6.5 m from the straight one. The other 16 were not measured. The sides of the area are great circles in the code too. So in the four measured zones the test here can differ from the code only for an area that ends within a few metres of a zone, and for the others we do not know how far. A caller of the code can also name the zone (`aez`, `model_aez`), and then no zone is looked for.
- Zones 3 and 7, and 3 and 8, overlap by slivers of 3 · 10^-7 square degrees, about 3,000 m².

An exact test for great circles needs the sine and cosine of every corner. We advise against it.

> **CHOICE, the first or the largest.** *Code*: the first that touches ([#145](https://github.com/fplaunchpad/core-stack-backend/issues/145)). We recommend the zone with the largest shared area, which [native/overlaps](../../../native/overlaps/README.md) decides exactly.

## 6. The questions

**`pet of a month`** (36). Windows. The position. A block of `modis`. The images of rule 1, section 5, each with the stored numbers of the block, from -10^6 to 10^6 or `M`. `lo`, `hi`, `short`, `by`, `what`, `least`, scale. The rule is that of rule 9, section 6, with the weights of section 3 here. Answer: k and r, and for each window the figure, the reason, n and C. When the column is not decided, k, n and C are `M`. **Refused**: *Window*, *Size*, *Position*, *Block*, *Image*, *Value*, *Least*, *Scale*, *Cells*, in this order. *Cells* is not asked when the column is not decided. When the column is decided and the figure is not, n and C are given. In the answer C is the number of days, as in rule 9, and not the column.

**`evapotranspiration of a day`** (34). The eight numbers of the pixel and its time. The position, and the weather of section 4. The area and the zones of section 5. The forests of rule 8, section 3. `short`, scale. The zone is that of section 5, the 17 quantities are those of section 4, and all else is rule 8, section 3, steps 4 to 6 and its reasons 0 to 5. The weather is asked in billionths, so whoever asks rounds the 32-bit fractions of GLDAS first, and a number just beside a limit of a tree can then fall on its other side. Nothing here can be undecided. **Refused**: *Size*, *Scene*, *Time*, *Position*, *Block*, *Weather*, *Cells*, *Outline*, *Zone*, *Tree*, *Scale*, in this order. *Size*: more than 100 images, 100 zones or 1,000,000 corners, and rule 8 for the forests. *Time*: also that of a weather image and their order, as in rule 8. *Cells*: with `degree` a cell with a weight above 0 needs all its 16 cells in the block, and it is asked also when no image is in the 24 hours. *Outline*: a corner outside -180 to 180 or -60 to 60. *Zone*: a number outside 1 to 100, or the same one twice, among the zones or among the forests.

**`evapotranspiration of a month`** (35). Windows by rule 1, section 2; `zone` is 0. The longitude and the latitude of one position, each a whole number of billionths of a degree. A block of GLDAS cells. `cells`. `short`, scale. The scenes and the times of rule 10, section 2: 0 to 400 scenes, each with its time and its eight numbers. 0 to 5,000 weather images, each with its time and, for each of the 17 quantities, the numbers of the block, as in section 4. One forest of 1 to 1,000 trees. All times are from 0 to 10^13. The cells and the weights are those of sections 3 and 4 with `alike`, for each scene over the images of its own 24 hours, and all else is rule 10, section 2: the value of a scene, the windows, the reasons 0 to 2, and for each window the figure, the reason, the number of scenes and that of those with a value. **Refused**: *Window*, *Size*, *Scene*, *Time*, *Position*, *Block*, *Weather*, *Cells*, *Tree*, *Scale*, in this order. *Size*: more than 400 scenes or 5,000 images, or the number of windows. *Weather*: a number of the block outside its range, also of a cell that does not count. *Cells*: a cell with a weight above 0 that is not in the block, with `degree` one of its 16; it is asked also without a scene or an image. A cell with the weight 0 is passed over: whether it is in the block, and whether it is `M`, changes nothing, also with `none`.

By hand, with the two trees of rule 10, example 14, in millionths, so 1,100,000 for the first scene there, and one weather image:

| | Input | Answer |
|---|---|---|
| 35 a | λ = φ = 1/8, the centre of the cell (720, 359) of `quarter`. Block (720, 359, 2, 2): 7, `M`, `M`, `M` for each quantity, `none` | the three others have the weight 0: 1100000, 0, 1, 1. With `M`, 7, 7, 7: `M`, 2, 1, 0 |
| 35 b | the cell at the coast of example 10, and one tree: rain up to 18.01 gives 1, above it 2 | `alike`: the rain is 18, so **1**. With the weights of `code` it would be 5750/319 = 18.025, and the figure 2 |

*What is left out of 35, and why.* The following is not in this question, so nothing said about it holds for scenes that need it. **A position for each scene**: the code puts the weather on the grid of each scene, so scenes in two zones of UTM can have two positions (read, not run). They differ a little. Here all scenes have one, as in rule 10. **Free fractions** for the position, or a pixel of a grid: billionths of a degree are 0.1 mm on the ground, and with them the shares are whole billionths, as rule 10 asks for them. **`code`**: rule 10 has the mean of the numbers that are there, which is `alike`. The two differ only where one of the 16 cells has no number, which means at the coast. **The zone**: the forest is an argument in the code too, so its zone is no step of this entry.

**From UTM to degrees**, for whoever makes the positions. The code's own pixels need it. *Run*: the series of Krüger to the fourth power of n, inverse, with the constants of WGS 84, gives the positions of Earth Engine to 1.1 · 10^-10 of a degree at 297 pixels, and those of PROJ 9.8.1 to 2 · 10^-13. The pixel with its centre at 180,510 m east and 1,483,260 m north in zone 44 is at 78.0501755434° and 13.3998364360°. We estimate 800 to 1,200 lines of Lean for bounds of the whole chain, and we would not begin with it: a proof would be about the map of the earth, not about CoRE Stack.

**What it costs.** Our estimates, by the size of what is there: sections 4 and 5 need no new theorem in Lean, only definitions and a second statement in Vox, about 400 lines, with *touch* taken over from native/places. Section 3 needs about 100 lines of Lean, as the cosine of `slopes` is that of 2φ for the rows of a grid, and in Vox the step with two bounds, about 200 lines. The largest zone has 77,601 corners, so *touch* against a tehsil of thousands of corners is slow when each pair of sides is looked at. A first look at the surrounding rectangle of each side helps, and needs a small law.

## 7. Examples

By hand, and checked by [examples.py](runs/11/examples.py) with [rule.py](runs/11/rule.py): 53, 0 different. The author of a second program should not open rule.py. A block is (first column, first row, width, height).

**Position.** 1. `grid` with `west` 78, `north` 14, `size` 1, `under` 4, column 0, row 1: λ = 157/8 = 19.625 and φ = 25/8 = 3.125.

**`pet of a month`**, window from day 0 to 31, one image of 8 days on day 0, scale 1, `leave`.

| | Input | Answer: figure, reason, n, C |
|---|---|---|
| 2 | λ = φ = 0, block (43199, 21599, 2, 2): 80, 160, 80, 160 | C = 43,199.5 and L = 21,599.5, so all weights are 1/4. 120 / 8: 15, 0, 1, 8 |
| 3 | λ = 1/480, φ = 60, block (43199, 7199, 2, 2), the same numbers | cos is 1/2, so C = 43,199.75 and `right` 3/4. 140 / 8 = 17.5: **18**, 0, 1, 8 |
| | the same λ, φ = 0, block (43200, 21599, 1, 2): 160, 160 | C = 43,200 exactly: 20, 0, 1, 8. The right cells are not needed. With height 1: refused, *Cells* |
| 4 | λ = 78.05, φ = 13.4, block (61421, 18383, 2, 2): 0, 32000, 0, 32000, `a` = 100 | C = 61,421.537750618..., L = 18,383.5: 215100, 0, 1, 8. With `a` = 10^8: 215100247367. With the place rounded to millionths the last digits differ |
| 5 | the same place: 80, `M`, 80, 32701, `hi` 32,700 | 10, 0, 1, 8. With `none`, or all `M`: `M`, 2, 0, 0. No image: `M`, 1, 0, 0 |
| 6 | place of 2: `M`, 160, 80, `M`. `M`, 160, 80, 80 | 15, 0, 1, 8. 320 / 3 / 8 = 13.3: 13, 0, 1, 8 |

**Weather**, λ = 78.05 and φ = 13.4. In `degree` C = 257.55 and L = 76.1, in `quarter` C = 1,031.7 and L = 305.9.

| | Input | Answer |
|---|---|---|
| 8 | whole-degree cells: 1 lower left, 2 lower right, 3 upper left, 4 upper right | 1 + 0.55 + 2 · 0.9 = **3.35** |
| 9 | `quarter`: 0 lower left, 1 lower right, 2 upper left, 3 upper right | 0.7 + 2 · 0.1 = **0.9** |
| 10 | λ = 77.5, φ = 12.5, the centre of a cell. Of its 16, the north-west group is 10, 10, 10, 10, one cell of the north-east group is 50, the others `M` | (255 · 10 + 64 · 50) / 319 = 5750/319 = 18.025. With `alike` (40 + 50) / 5 = **18** |
| | the same with a second image that has 20 everywhere, `alike` | 19 |
| 11 | λ and φ of 8; only the lower left cell has numbers, all 100 | 100. With `none`: `M` |

**Zone.** The area is the square from (0, 0) to (10, 10).

| | Zones in the order of the table | Touched |
|---|---|---|
| 12 | 3: (10, 10) to (12, 12). 8: (2, 2) to (40, 40) | 3, then 8. So the zone is 3, by one corner. In the other order it is 8 |
| | 3 from (11, 10) | 8 alone |
| | 3 with a hole from (-5, -5) to (15, 15) around the area | none. With the hole only to 10 in the east: 3 |
| | 3: a square inside the area. One around it. A line from (-5, 5) to (15, 5) | 3 in each case |

**A pixel on one day.** The place and the weather of 8, all 17 quantities alike, one image 6 hours before the scene, the zone 8 around the area. One tree: "feature 9 at most 3.35?", with the leaves 1,000,000 and 2,000,000. `a` = 1, `b` = 10^4. Answer: figure, reason, zone.

| | Change | Answer |
|---|---|---|
| 13 | none | **100**, 0, 8. The quantity is at the limit |
| | the limit is 3.349999999 | 200, 0, 8 |
| | λ = 78.050000001 | 200, 0, 8: a billionth of a degree goes the other way |
| 14 | zone 3 of 12 stands first, without a forest | `M`, 2, 3 |
| | no zone touches | `M`, 1, `M` |
| | T is `M`. The image 12 hours after the scene. The last quantity is `M` | `M` with 3. With 4. With 5. The zone is 8 |
| | the image exactly 12 hours before the scene | 100, 0, 8 |

**Refusals with two faults.** λ = 181 and a damaged tree: *Position*. A damaged tree and `b` = 0: *Tree*. φ = 61 and a block of width 0: *Position*. A block that leaves the grid and a stored 10^7: *Block*. Zone 8 twice and a damaged tree: *Zone*. A stored 10^7 in a block without the cells: *Value*.

## 8. What a reader of the figures has to look at

- **The zone can come from a corner.** One corner in common with a zone that stands earlier in the table changes the trees for the whole tehsil.
- **At the coast a whole-degree cell can stand on one of its 16 cells** and still counts fully in the line. So the weather of a pixel can be that of land 100 km away.
- **30 m is the size of the picture, not of the knowledge.** PET is known for each 463 m, the weather for each 25 km.
- **What stays outside**: which stored pixel of a scene an output pixel shows, the conversion from UTM, and the floating point of Earth Engine.
