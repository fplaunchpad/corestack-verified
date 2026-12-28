# Where to recharge ground water: the rule in words

For CoRE Stack at revision `d5cdc25d`. Draft of 28 December 2026. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* says what CoRE Stack does. What is known of a site is in [rule_2.md](rule_2.md), which shares nothing with this file. [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong.

| Section | Question | Entry | Where the definition comes from |
|---|---|---|---|
| 2 | length of streams in a watershed, by order, and its density | 157, 32 | only the code. Length over area is the usual drainage density; the weights have no source |
| 3 | a number of an outline as a map of pixels | 158 | only the code |
| 4 | class of a rock, from the aquifer that fits it best | 159 | only the code |
| 5 | recharge potential | 160 | only the code. It names no manual |
| 6 | CLART class | 161 | only the code. The names of the classes are in the style of the map, `testClart.sld` |
| 7 | yield of an aquifer from a text | 22 | only the code |

Each section is a question of its own, with its own input, answer and refusals. In the code the answer of 2 goes through 3 into 5, that of 4 through 3 into 5, and that of 5 into 6.

## 1. Numbers

- Inputs are whole numbers, texts or marks, and in section 6 also fractions. Sums, products and quotients are exact fractions. Rounding happens only where it is said.
- **Nearest** is the largest whole number that is at most v + 1/2. A half goes up, and -2.5 gives -2.
- **Missing** is a mark of its own and not a number.
- **Positions** are degrees on WGS 84, longitude `x` to the east and latitude `y` to the north, in *units* of 10^-15 degree. `x` is from -180 to 180 degrees and `y` from -60 to 60.
- A **ring** is a list of corners. An edge joins each corner to the next and the last to the first. A **part** is a list of rings, the first its outer one and the others holes. An **outline** is a list of parts. All edges are straight in degrees. An empty list and a ring of one or two corners are allowed.
- **In an outline.** A point is in a ring when an odd number of its edges count. An edge counts when exactly one of its two ends is strictly north of the point, and it passes strictly east of the point at the latitude of the point. A point is in a part when it is in an odd number of its rings, and in the outline when it is in at least one part. So of a rectangle the west and the south side are in, and the east and the north side are out. This is the definition of [native/outline](../../../native/outline/README.md).
- **Edges of odd rings.** A ring of one corner has one edge, from the corner to itself. A ring of two corners has two edges on the same line. The edges of holes are edges of the outline too.
- **Texts** are lists of Unicode characters. A **blank** is the space, U+0020, and nothing else. A tab or a no-break space is a character like any other.
- **What is no input.** A number that is not whole where a whole one is asked for, a mark that is not one of those named, a `lineament` other than 0 and 1, a class of rock or a potential other than 1, 2 and 3, or a list that is longer than the one it belongs to: nothing is said about these. Missing is always allowed where it is named.
- **Refusals.** The reasons of a section are looked at in the order of its list. The first that holds is the answer, and there are no figures then.

## 2. Streams in a watershed (entries 157 and 32)

**Input.**

| | Range |
|---|---|
| the outline of the watershed | |
| `kx`, `ky`: length of a degree to the east and to the north, mm | 1 to 120,000,000 each |
| `area` of the watershed, cm² | 0 to 10^17 |
| lines, each with an `order` from -1,000,000 to 1,000,000 and a list of parts; a part is a list of corners, each joined to the next, the last to none | |
| `times` | 1 or 100 |
| lines, parts, rings and corners, of the outline and the lines, counted together | at most 100,000,000 |

`kx` and `ky` are those at the centre of the watershed, as [native/near](../../../native/near/README.md) proves them.

**Rule.**

1. For an edge of a line from P to Q, let q = ((Q.x - P.x) · `kx`)² + ((Q.y - P.y) · `ky`)², with differences in degrees. Its *length*, that of the whole edge and rounded before anything is multiplied, is the root of 1,000,000 · q to the nearest whole number, in thousandths of a millimetre: the whole number d ≥ 0 with (2d - 1)² ≤ 4 · 1,000,000 · q < (2d + 1)², where for d = 0 only the second half is asked.
2. Its *share* is the part of the edge that is in the outline: of all s from 0 to 1, the total length of those for which P + s (Q - P) is in the outline. This is an exact fraction. Single points add nothing.
3. L(k) is the sum of share times length over all edges of all lines of order k, for k = 1 to 11. L(other) is the same sum over all lines of any other order. A line that is given twice counts twice.
4. The weight of order k is w(k) = (65 - 5k) / 385: 60, 55, 50, ..., 10 over 385. The eleven weights add up to 1.
5. With lengths in km and the area in km²:
   - *plain* density = (L(1) + ... + L(11)) / `area`, whatever `times` is
   - *density of order k* = `times` · w(k) · L(k) / `area`
   - *weighted* density = the sum of the exact densities of the orders.

**Answer.** L(1) to L(11) and L(other) in whole mm, nearest. The plain density, the eleven densities of the orders and the weighted density in millionths of a km per km², nearest. When `area` is 0, all densities are missing, and the lengths are given.

In whole numbers: with L in thousandths of a mm and `area` in cm², plain is nearest(10^7 · L / `area`), and order k is nearest(10^7 · `times` · L(k) · (65 - 5k) / (385 · `area`)).

An edge between two equal corners has length 0 and adds nothing.

**Refused:** 1. *Long*: too many lines, parts, rings and corners. 2. *Scale*: `kx` or `ky` out of range. 3. *Area*. 4. *Corner*: a corner of the outline or a line out of range. 5. *Times*. 6. *Order*: out of range.

**How the two entries differ.** They have the same clip, weights and formula. This is all that is not the same:

| | 157, `clart/drainage_density.py` | 32, `misc/drainage_density_local_compute.py` |
|---|---|---|
| Plain density | not given | given |
| Weighted density | `DD` | `drainage_density_weighted` |
| Area 0 or below | divides by it | leaves the watershed without figures |
| Goes to | the map of recharge potential | the layer, the sheets and the public API |

> **CHOICE, `times`.** *Code*: 100 for both, though 32 is published in km per km² ([#314](https://github.com/fplaunchpad/core-stack-backend/issues/314)). We recommend 1. The recharge class of section 5 is the same for both, as it uses only the place between the smallest and the largest.
>
> **CHOICE, the ground.** *Code*: lengths on EPSG:7755, a map of all India. Its scale is 0.981 at 24° north, 0.997 at 13.5° and 1.018 at 8°. The area comes from another source, so this error does not cancel. The rule measures on the ground at the centre of the watershed. For a watershed that reaches 5 km from its centre, `kx` is off by about 0.02% at 13.5°.
>
> **CHOICE, a line along a common side** counts for the watershed to its east or north only. *Code*: for both, once in each.
>
> **CHOICE, other orders.** Lines of order 0, 12 and above are in no density. *Code*: the same, and it does not say how much was left out. Here L(other) does.
>
> **CHOICE, `area`** is an input. *Code*: the attribute `area_in_ha`. In Chintamani it is 0.37% to 0.38% above the area on the ellipsoid.

**Examples.** `kx` = `ky` = 100,000,000, so a degree is 100 km. The watershed is a square of 0.01 degree, from (0, 0) to (0.01, 0.01), and `area` = 10^10 cm² is 1 km². Corners are written in thousandths of a degree. Densities are in millionths.

1. A line of order 1 from (-10, 5) to (30, 5): 4 km, share 1/4. L(1) = 1,000,000 mm, plain 1,000,000, weighted 155,844. With `times` 100: 15,584,416.
2. A line of order 1 along the west side, or the south side: plain 1,000,000. Along the east or the north side: 0.
3. A line of order 3 from (0, 0) to (10, 10): L(3) = 1,414,214 mm, plain 1,414,214, weighted 183,664.
4. With a hole from (4, 4) to (6, 6): the line (0, 5) to (10, 5) gives plain 800,000. A line on the west side of the hole, (4, 4) to (4, 6), gives 0. On its east side, (6, 4) to (6, 6), 200,000.
5. Four level lines from x = 0: order 1 to x = 10, order 11 to x = 10, order 12 to x = 10, order 0 to x = 5. Plain 2,000,000, L(other) 1,500,000 mm, order 1 155,844, order 11 25,974, weighted 181,818. Here the rounded orders add up to it. In general they need not.
6. The same with `area` 0: densities missing, L(1) = 1,000,000 mm.
7. *A half.* `kx` = `ky` = 1, `area` = 1, a square of one degree. A line from (0, 0) to (0.0005°, 0) is 0.5 thousandths of a mm long, which gives 1, and plain 10,000,000. One unit shorter gives 0.
8. No line, or a line of one corner: all lengths and densities 0.
9. `kx` = 0 and `area` = -1: *Scale*. `area` = -1 and `times` = 7: *Area*. A corner at 60.001° and `times` = 7: *Corner*. An order of 1,000,000 counts in L(other), 1,000,001 is *Order*, and with `times` = 7 it is *Times*.
10. *Rounded before the share.* `kx`, `ky`, `area` and the square of example 7. A line of order 1 from (-0.0006°, 0) to (0.0006°, 0) is 1.2 thousandths of a mm long, which gives 1. Half of it is in: L(1) is 0.5 thousandths, given as 0 mm, and plain is 5,000,000, not 6,000,000.

## 3. A number of an outline as a map (entry 158)

**Input.** A list of outlines, each with a value from -10^15 to 10^15 or missing. Outlines, parts, rings and corners are at most 100,000,000 together. `side`, the side of a pixel in units, 1 to 10^15. `edge` = `cut` or `whole`. `take` = `centre` or `touched`.

**Rule.**

1. `west`, `east`, `south` and `north` are the smallest and largest `x` and `y` of all corners of all outlines, also of holes and of outlines without a value.
2. The number of columns is (`east` - `west`) / `side`, the number of rows (`north` - `south`) / `side`. A fraction is rounded down with `cut`, up with `whole`.
3. Pixel (r, c), with row 0 in the north and column 0 in the west, is the square from `west` + c · `side` to `west` + (c + 1) · `side`, and from `north` - (r + 1) · `side` to `north` - r · `side`.
4. With `centre`, an outline *takes* a pixel when the centre of the pixel is in it. With `touched`, it takes this pixel, and also each pixel for which an edge of the outline has a point strictly within the square. An edge between two equal corners is that point.
5. A pixel has the value of the last outline in the list that takes it, also when that value is missing. A pixel that none takes is missing.

**Answer.** Rows, columns, and the values row by row.

**Refused:** 1. *Long*: too many outlines, parts, rings and corners. 2. *Side*. 3. *Corner*: out of range. 4. *Value*. 5. *Empty*: no outline has a corner. 6. *Small*: no row or no column, also with `whole` when all corners are on one line to the north or to the east. 7. *Large*: more than 10^9 pixels.

*Code*: `side` = 278,000,000,000, which is 0.000278 degree, `cut` and `touched`.

> **CHOICE, no value.** *Code*: 0, for land outside all outlines and for a value that is missing, and 0 is not marked as "no data". For the drainage density 0 is also a true answer. The rule says missing.
>
> **CHOICE, `edge`.** *Code*: `cut`. A strip of less than one pixel in the east and in the south is not on the map, and a shape that is narrower than a pixel ends with an error. We recommend `whole`.
>
> **CHOICE, `take`.** *Code*: `touched`. A pixel on a common border goes to whichever watershed is later in the list. We recommend `centre`: then the order matters only where outlines overlap. In Chintamani the two differ in 17,002 of 1.52 million pixels, and with `touched` a reversed list changes 33,455.

**Examples.** `side` = 10. A rectangle is written as west, south, east, north.

1. (0, 0, 36, 26) with value 5. `cut`: 2 rows of 3 columns, all 5. `whole` with `centre`: 3 rows of 4, all 5: the last centre is at x = 35, y = 1.
2. (0, 0, 34, 24), `whole`. `centre`: the last column and the last row are missing, as x = 35 and y = -1 are outside. `touched`: all 5.
3. *A border through centres.* A = (0, 0, 15, 20) with 1 and B = (15, 0, 40, 20) with 2. The centre at x = 15 is on B's west side. `centre`: each row is 1 2 2 2, for both orders of the list. `touched`: 1 2 2 2 for A, B and 1 1 2 2 for B, A.
4. (0, 0, 20, 10) with 1, and after it (10, 0, 20, 10) without a value: 1, missing.
5. *A border on a line of the grid.* (0, 0, 20, 10) with 1 and (20, 0, 30, 10) with 2, `touched`: 1 1 2. The common side has no point strictly in a square.
6. (0, 0, 9, 30) with `cut`: *Small*. (0, 0, 9, 10), `whole`, `centre`: one pixel, 1. (0, 0, 5, 10): one pixel, its centre is on the east side, missing.
7. No outline, or one without a corner: *Empty*. No outline and `side` = 0: *Side*.
8. *One corner.* (0, 0, 20, 10) with 1, and after it a ring with the only corner (13, 4) with 2. `touched`: 1 2. `centre`: 1 1.
9. *All corners set the map.* (0, 0, 10, 10) with 1 and (20, 0, 30, 10) without a value: one row, 1, missing, missing. A part with the outer ring (0, 0, 10, 10) and a hole (20, 0, 30, 10) beside it, with 1: 1, missing, 1, as the last centre is in one ring.
10. *The edge of a hole.* (0, 0, 30, 30) with a hole (12, 12, 18, 18) and 1: the middle pixel is missing with `centre` and 1 with `touched`. With a hole (10, 10, 20, 20) it is missing with both.
11. *No width.* A ring with the corners (0, 0) and (0, 10) alone: *Small*, also with `whole` and `touched`.

## 4. Class of a rock (entry 159)

**Input.** A rock with three texts, `group`, `name` and `age`. A list of aquifers, each with three texts, `principal`, `major` and `age`, and a `factor`, the part of the rain that goes into the ground, in hundredths of a percent, 0 to 10,000 or missing. Each text can be missing. `may`: a list of the aquifers that this rock may get, by their numbers from 1. A number in it that no aquifer has, or that comes twice, has no effect. *Code*: all of the state. There are at most 1,000,000 aquifers and 1,000,000 numbers in `may`, each from -1,000,000 to 1,000,000, and a text has at most 10,000 characters. `how` = `word` or `part`; `skip` and `once`, each 0 or 1.

**Words of a text.** Letters A to Z are made small. No other character is changed. The text is cut at each blank, comma, `/`, `\`, `(`, `)`, `&`, `*` and `-`. The pieces that are not empty are its words. For each of the three texts of the rock, its age too: with `skip` = 1 the words *and, in, of, or, to, with* are left out. With `once` = 1 a word that comes more than once is kept once. A missing text has no words.

**Hits** of a text of the rock in a text of an aquifer: the number of words of the first that are found in the second. With `word` a word is found when it is one of the words of the aquifer's text (all of them, `skip` plays no part there). With `part` it is found when it stands anywhere in that text, made small, also inside a longer word. That text is not cut, and keeps its blanks and commas. Nothing is found in a missing text.

**Rule.**

1. For each aquifer that is allowed, *fit* is the sum of four hits: `group` in `principal`, `name` in `major`, `name` in `principal`, `group` in `major`.
2. An aquifer with fit 0 is out, whatever its age. For the others the *score* is fit plus the hits of `age` in `age`.
3. The aquifer with the highest score is chosen, among equals the first in the list.
4. The class is 3 when its factor is below 1,000, 2 from 1,000 to 1,500 with both ends, 1 above 1,500, and missing when the factor is missing. Class 1 lets most water in.

**Answer.** The number of the aquifer and its score, or 0 and 0 when none is left. The class, or missing. `open`: true when another aquifer that is allowed and has fit above 0 has the same score and another class. A missing class is another class than 1, 2 and 3, and the same as a missing one.

**Refused:** 1. *Long*: too many aquifers or numbers in `may`, or a text that is too long. 2. *May*: a number in it out of range. 3. *Factor*: that of any aquifer, allowed or not.

*Code*: `how` = `part`, `skip` = 0, `once` = 0, and a missing text is the word `None` or `nan`.

> **CHOICE, `how`.** *Code*: `part`, so *sand* is found in *Sandstone*. We recommend `word`. Neither finds *Sandstones* in *Sandstone*.
>
> **CHOICE, `skip` and `once`.** We recommend 1 for both. *And* is found in *Sandstone* with `part` ([#252](https://github.com/fplaunchpad/core-stack-backend/issues/252)). The list of words is the one that [PR 253](https://github.com/fplaunchpad/core-stack-backend/pull/253) proposes.
>
> **CHOICE, `may`.** *Code*: every aquifer of the state, also one far away. We recommend those that share an area with the rock, by [native/overlaps](../../../native/overlaps/README.md).
>
> **CHOICE, a tie.** *Code*: the first, and it does not say so. Here `open` does.
>
> **CHOICE, a chosen aquifer without a factor** gives no class. It could give way to the next one.
>
> **CHOICE, the unit of the factor.** The code does not state it. We take percent.

**Examples.** Aquifers: S = Sandstone, Sandstone, Eocene, 1,200. L = Limestone, Limestone, Eocene, 600. H = Shale, Shale, Eocene, 400. The group of the rock is QQ and its age ZZ unless given. "Recommended" is `word`, 1, 1 and "code" is `part`, 0, 0. The answer is number, score, class, `open`.

1. SHALE AND LIMESTONE with S, L, H. Recommended: 2, 2, 3, false (H has the same score and class). Code: 1, 2, 2, true.
2. Sand with S and Alluvium / Sand / 2,200. Recommended: 2, 1, 1, false. Code: 1, 2, 2, false.
3. LIMESTONE (LIMESTONE)/SANDSTONE with S, L. Recommended: 1, 2, 2, true. Code: 2, 4, 3, false.
4. Name QX, age EOCENE, with S: only the age fits. 0, 0, missing, false. SHALE LIMESTONE of age Jurassic with L and Shale / Shale / Jurassic / 1,200: 2, 3, 2, false.
5. Factor 0 or 999: class 3. 1,000 and 1,500: 2. 1,501: 1. Missing: missing.
6. Group and age missing, name QX, one aquifer with `principal` missing, `major` Rock, factor 2,000: 0, 0, missing, false.
7. SHALE with H, L and `may` = 2 only: 0, 0, missing, false.
8. A factor of 10,001: *Factor*. With 1,000,001 in `may` too: *May*.
9. *`open` and `may`.* SHALE with H and K = Shale, Shale, Eocene, 1,200. `may` = 1: 1, 2, 3, false. `may` = 1, 2: 1, 2, 3, true. `may` = 1, 1, 7: as for 1.
10. *`open` without a factor.* SHALE with Shale / Shale without a factor, then H: 1, 2, missing, true. With both factors missing: 1, 2, missing, false.
11. *Only the space is a blank.* SHALE, a tab, LIMESTONE is one word: with L, H 0, 0, missing, false.
12. *Age.* SHALE of age EOCENE OF EOCENE with H. Recommended: 1, 3, 3, false. Code: 1, 4, 3, false.
13. *Not across a cut.* SANDSTONE with `principal` and `major` both Sand/stone: 0, 0, missing, false, also with `part`.

## 5. Recharge potential (entry 160)

**Input.** For each pixel of one grid: whether it is in the `region`, its drainage `density` (a whole number in any one unit, from -10^15 to 10^15), `lineament`, 1 for a fracture of the rock and 0 for none, and `rock`, the class 1 to 3 of section 4. The last three can be missing. `limits` = `own`, or two whole numbers `lo` and `hi`, each from -10^15 to 10^15. There are at most 10^9 pixels. The range of a density is asked for in all pixels, also outside the region.

**Rule.**

1. With `own`, `lo` and `hi` are the smallest and largest density of the pixels in the region that have one, also of those without a `lineament` or a `rock`. If there is none, no pixel has a potential.
2. A pixel outside the region, or with one of the three missing, has no potential.
3. The *score* of the density d is 1 when 1,000 · (d - `lo`) ≤ 334 · (`hi` - `lo`), else 2 when 1,000 · (d - `lo`) ≤ 667 · (`hi` - `lo`), else 3.
4. With a lineament the potential is 1. Without one it depends on the product of score and `rock`: 1 or 2 gives **1, high**; 3 or 4 gives **2, medium**; 6 or 9 gives **3, low**.

**Refused:** 1. *Long*: too many pixels. 2. *Bounds*: `lo` or `hi` out of range. 3. *Limits*: `lo` above `hi`. 4. *Density*: out of range.

*Code*: `own`. It multiplies by 10 for a lineament and lists the products 10, 20, 30, 40, 60 and 90 as high, which is all that can come out. A missing class of rock is 0 there and gives 0, not "missing". With `lo` = `hi` everything has score 1, as Earth Engine gives 0 for a division by 0.

> **CHOICE, `limits`.** *Code*: `own`, so the potential of a place depends on the tehsil that is worked out, and changes when a watershed is added. With fixed limits it does not. The code has no such limits, so the team would have to give them.
>
> **CHOICE, a missing density or class under a lineament** gives no potential, though every value would give 1. *Code*: the same for a masked pixel.

**Examples.** All in the region, no lineament unless said.

1. Densities 0, 334, 335, 667, 668, 1000. Rock 1: 1 1 1 1 2 2. Rock 2: 1 1 2 2 3 3. Rock 3: 2 2 3 3 3 3.
2. Rock 3, with lineaments, densities 0 and 1000: 1 1.
3. Rock 3 and the same density everywhere: 2 for all.
4. A pixel outside with density 0, then 500 and 1000 with rock 2: missing, 1, 3. The one outside does not set `lo`. With `lo` = 0 and `hi` = 1000 the last two are 2, 3.
5. `lo` = `hi` = 5, rock 2, densities -5, 9, 5: 1, 3, 1.
6. One of the three missing, also under a lineament: missing.
7. `lo` = 2 and `hi` = 1: *Limits*. `lo` = 10^15 + 1 and `hi` = 1: *Bounds*. A density of 10^15 + 1 outside the region: *Density*, and with `lo` = 2 and `hi` = 1 *Limits*.
8. *Own limits from a pixel without a potential.* Densities 0, 500, 1000, the first without a class of rock, the others with rock 2: missing, 2, 3. Without the first the answer for 500 would be 1. It is the same when the first has a rock and no `lineament`.

## 6. CLART class (entry 161)

**Input.** For each pixel: whether it is in the `region`, its potential of section 5 or missing, and `T`, the square of the tangent of its slope, or missing. `T` is a fraction from 0 to 242,000,000, and its denominator in lowest terms is at most 1.6 · 10^25. A `T` with a larger denominator is refused as *Slope*, like one out of the range. There are at most 10^9 pixels. The range of `T` is asked for in all of them, also outside the region. `gap` = `leave` or `fill`. `top` = `own`, or a slope in hundredths of a percent, 0 to 1,000,000.

**`T` from heights.** This is a question of its own, with its own refusals. Input: a map with `H` rows and `W` columns, each from 1 to 40,000, row 0 in the north and column 0 in the west; a height for each pixel, from -100,000 to 1,000,000 cm, or missing; and for each row `east` and `south`, each from 1,000 to 1,000,000 mm.

`T` comes from the heights and the two sizes on the ground in mm for each row, `east` and `south`, by the definition of program C of [native/forest_maps](../additionality/rule_1.md), section 8: `gx` = 10 (right - left) / (2 `east`), or 10 (right - own) / `east` and 10 (own - left) / `east` when only one neighbour is there; `gy` in the same way with the pixels below and above and `south`; missing when the own height or both neighbours in one direction are missing. Then `T` = `gx`² + `gy`². The slope in percent is 100 · √`T`. No angle and no root is needed. A neighbour beyond the map is not there, and one with a missing height is not there either.

*Refused:* 1. *Size*: `H` or `W` out of range. 2. *Lists*: `east` or `south` does not have `H` numbers. 3. *Ground*: one of these out of range. 4. *Map*: a wrong number of rows or columns. 5. *Height*: out of range. Every `T` that comes out is in the range above: the largest is 2 · 11,000².

**Rule.**

1. `Tm` is the largest `T` of the pixels in the region that have one, also of those without a potential, or 0 without any. With a given `top` it is (`top` / 10,000)².
2. For each pixel, the first that holds:
   1. outside the region, or potential or `T` missing: missing;
   2. 100 · `T` > 9 · `Tm`: **5**;
   3. `Tm` > 0 and 16 · `T` ≥ `Tm`: **4**;
   4. 25 · `T` ≤ `Tm`: the potential, **1, 2 or 3**;
   5. potential 2, or `gap` = `fill`: the potential;
   6. otherwise **0**, no class.

So the limits are at 20%, 25% and 30% of the steepest slope. Names in the style of the map: 1 good recharge, 2 moderate recharge, 3 surface water harvesting, 4 regeneration, 5 high runoff zone.

**Refused:** 1. *Long*: too many pixels. 2. *Top*: out of its range. 3. *Slope*: a `T` out of range.

> **CHOICE, `gap`.** *Code*: `leave` ([#69](https://github.com/fplaunchpad/core-stack-backend/issues/69)): potential 1 and 3 between 20% and 25% have no class. We recommend `fill`.
>
> **CHOICE, `top`.** *Code*: `own`. One steep pixel decides the map. In Chintamani the steepest slope is 313%, so 20% of it is a slope of 63%, and 99.88% of the land lies below. The slope has almost no influence there. We recommend a fixed `top`, which the team would have to choose.
>
> **CHOICE, land that is flat everywhere** keeps its potential. *Code*: 4 for all, as a slope of 0 is then at 25% of the steepest.
>
> **CHOICE, a limit.** 20% exactly is still the potential, 25% exactly is 4, also for potential 2, and 30% exactly is 4. *Code*: the same.

**Examples.** Slopes as tangents, `gap` = `leave`, `top` = `own`.

1. Slopes 1, 0.2, 0.2001, 0.2499, 0.25, 0.3, 0.3001. Potential 1: 5 1 0 0 4 4 5. Potential 2: 5 2 2 2 4 4 5. Potential 3: 5 3 0 0 4 4 5.
2. The same with `fill` and potential 1: 5 1 1 1 4 4 5.
3. Two pixels with slope 0 and potential 3: 3 3.
4. Potential 1. Slopes 0.1 and 3: 1 5. Slopes 0.1 and 0.4: 4 5, for the same 0.1. With `top` = 4,000, which is 40%: 4 5 for both pairs.
5. A pixel outside with slope 1, one inside with 0.1: missing, 5. The inside pixel is the steepest itself.
6. Heights 0, 300, 1,200 cm in each of two rows, `east` = `south` = 30,000: `T` in a row is 1/100, 1/25, 9/100, from one, two and one neighbour. With potential 1: 100 · 1/100 = 1 is above 9 · 9/100 = 0.81, so all are 5.
7. *The steepest pixel has no potential.* Slope 1 without a potential, slope 0.1 with potential 1: missing, 1. By itself the second would be 5.
8. *Ranges.* Heights 1,000,000 and -100,000 in the first row, twice -100,000 in the second, sizes 1,000 mm: the first pixel has `T` = 242,000,000, which is taken. `T` = 242,000,001: *Slope*, and with `top` = 1,000,001 *Top*. A height of 1,000,001: *Height*.

## 7. Yield of an aquifer from a text (entry 22)

**Input.** A list of at most 1,000,000 texts, each of at most 10,000 characters or missing. `take` = `top` or `middle`.

**Rule.** Blanks at both ends of a text are taken off. A missing text is the empty text. Then the text has to be one of these 37, letter for letter. The yield is in ten-thousandths.

| Kind | Texts |
|---|---|
| no yield, missing | the empty text; `-`; `Not Explored` |
| one number | `Upto 1%` 100; `Upto 1.2%` 120; `Upto 1.5%` 150; `Up to 1.5%` 150; `Upto 2%` 200; `Upto 2.5%` 250; `Upto 3%` 300; `Upto 3 %` 300; `Upto 3.5%` 350; `Upto -3.5%` 350; `Upto 4%` 400; `Upto 5%` 500; `Upto 5-2%` 500; `Upto 6%` 600; `Upto 8%` 800; `0.08` 800; `Upto 9%` 900; `Upto 15%` 1,500 |
| lowest and highest | `1-1.5%` 100, 150; `1-2%` 100, 200; `1-2.5` 100, 250; `1.5-2%` 150, 200; `2-3%` 200, 300; `6 - 8%` 600, 800; `6 - 10%` 600, 1,000; `6 - 12%` 600, 1,200; `6 - 15%` 600, 1,500; `6 - 16%` 600, 1,600; `8 - 10%` 800, 1,000; `8 - 12%` 800, 1,200; `8 - 15%` 800, 1,500; `8 - 16%` 800, 1,600; `8 - 18%` 800, 1,800; `8 - 20%` 800, 2,000 |

One number is the yield itself. Of two, `top` gives the highest, and `middle` half their sum, which is a whole number for each of them.

**Answer.** A yield or missing for each text. An empty list gives an empty list.

**Refused:** 1. *Long*: too many texts, or a text that is too long before the blanks are taken off. 2. *Text*: a text that is not in the table, with its place in the list from 1. The first such text is named. No yield is given then, also not for the texts before it.

> **CHOICE, `take`.** *Code*: `top` ([#898](https://github.com/fplaunchpad/core-stack-backend/issues/898)). A higher yield makes the change of the wells smaller.
>
> **CHOICE, an unknown text** stops everything. *Code*: the local one the same. On Earth Engine `aquifer_vector.py` makes it "no yield" without a word, `well_depth.py` asks the table without an answer for it. The two do not take off blanks. The table is the same in all three.
>
> **CHOICE, `Upto x`** is x with both values of `take`, and `Upto 5-2%` is 5%.

**Examples.**

1. `top`: `Upto 2%`, ` 2-3% `, `8 - 18%`, `-`, missing, `Not Explored`, `0.08`, `Upto 5-2%`: 200, 300, 1,800, missing, missing, missing, 800, 500.
2. `middle`: `Upto 2%`, `2-3%`, `8 - 18%`, `1-1.5%`, `1-2.5`: 200, 250, 1,300, 125, 175.
3. `-`, `2 - 3%`, `x`: *Text* 2, for the blanks inside. `upto 2%`: *Text* 1. `Upto 2%` with a tab after it: *Text* 1.
4. A text of 10,001 blanks: *Long*. One of 10,000 blanks: missing.

## 8. What a reader of the figures has to look at

1. **The weighted drainage density is an index.** With `times` 1 it is at most 60/385 of the plain one, and 0 with it. A stream of order 1 counts six times as much as one of order 11.
2. **Potential and CLART class are ranks inside one region**, with `own`. Two tehsils cannot be compared, and the same field can change its class at the border of a tehsil.
3. **A lineament outweighs dense drainage and tight rock**: they are still "high" under it. It does not outweigh a missing density or class.
4. **One steep pixel**, right or wrong in the height map, moves all limits of section 6.
5. **A watershed without streams on the map has density 0**, the best score for recharge. That can also mean that the map of streams has a gap there.
6. **A rock gets a class as soon as one word fits.** A score of 1 says little. `open` shows only exact ties.
7. **All pixels of a watershed have one density**, so the borders of watersheds show in the potential.
8. **Yields come from a table of ranges.** "Up to 2%" can be anything below.
9. **Steep land can be "good recharge"**, with `own`. In Chintamani, on the SRTM heights, 1,347 of the 1,512 ha that are steeper than 30% stay below the first limit and keep their potential ([#1016](https://github.com/fplaunchpad/core-stack-backend/issues/1016)). This is what the slope does by itself: the potentials there are not known to us.
10. **The rule does not know water.** A lake is level, so it keeps its potential like a level field. Take water bodies out before areas of a class are added up.
11. **The limits of the region matter as much as its land.** If each watershed of Chintamani is its own region, the slope alone gives 29% of the land another class.
12. **Words are compared as they are written.** "Metabasalt" does not hold the word "basalt", and "meta-basalt" does. Words such as "complex" or "rocks" can decide a class by themselves.
13. **One watershed can change the potential of many others**, with `own`. In the published densities of Chintamani, 24 of the other 113 watersheds, 31,355 of 141,333 ha, get a worse score when the densest one, of 539 ha, is left out ([#1025](https://github.com/fplaunchpad/core-stack-backend/issues/1025)). When the densities are off by up to 5%, 16% of the land changes its score on average.
14. **The scores say nothing about how far apart the densities are.** The smallest density always gets 1 and the largest 3, also when they differ by 1%. In Chintamani the plain density goes from 1.7 to 2.7 km per km². Show the range beside the map.
15. **The order of two yields can turn round** with `middle`: "Upto 2%" gives 200 and "1-2%" gives 150.
