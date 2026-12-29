# Shapes of water bodies, and what is joined to them: the rule in words

For CoRE Stack at revision `d5cdc25d`. Draft of 29 December 2026. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* says what CoRE Stack does. Grids and tables are in [rule_2.md](rule_2.md), of which nothing is needed here. [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong.

| Section | Question | Entry | Where the definition comes from |
|---|---|---|---|
| 2 | which points a repaired shape has | 335 | only the code, which leaves it to `buffer(0)` of a library |
| 3 | which shapes and watersheds of a list remain | 335, 341 | only the code. The limit of 400 ha has no source |
| 4 | largest stream order and catchment at a water body | 333, 334, 137 | only the code |
| 5 | identifier of a water body, and the villages that it meets | 136, 140 | only the code |
| 6 | the census record of a water body | 142 | only the code |
| 7 | water bodies and ponds, merged | 143 | only the code |

Each section is a question of its own, with its own input, answer and refusals.

## 1. Numbers and shapes

- Inputs are whole numbers, texts or marks. Sums, products and quotients are exact fractions. Rounding happens only where it is said.
- **Nearest** is the largest whole number that is at most v + 1/2. A half goes up, and -2.5 gives -2.
- **Missing** is a mark of its own and not a number. 0 and an empty text are known.
- **Positions** are degrees on WGS 84, longitude `x` to the east and latitude `y` to the north, in *units* of 10^-15 degree. `x` is from -180 to 180 degrees and `y` from -60 to 60.
- **On the ground**, `kx` and `ky` are the lengths of a degree to the east and to the north in mm, each from 1 to 120,000,000. A step from P to Q is ((Q.x - P.x) · `kx`, (Q.y - P.y) · `ky`), with differences in degrees. [native/near](../../../native/near/README.md) proves both numbers for a position.
- **Areas** are in cm², but in m² in section 6. 1 m² is 10,000 cm², 1 ha is 100,000,000 cm² or 10,000 m². An area in square degrees times `kx` · `ky` / 100 is in cm².
- A **ring** is a list of corners. An edge joins each corner to the next and the last to the first. A **part** is a list of rings, the first its outer one and the others holes. An **outline** is a list of parts. All edges are straight in degrees. An empty list and a ring of one or two corners are allowed. A ring of one corner has one edge, from the corner to itself.
- **In an outline.** A point is in a ring when an odd number of its edges count. An edge counts when exactly one of its two ends is strictly north of the point, and it passes strictly east of the point at the latitude of the point. A point is in a part when it is in an odd number of its rings, and in the outline when it is in at least one part. So of a rectangle the west and the south side are in, and the east and the north side are out. This is the definition of [native/outline](../../../native/outline/README.md).
- **Belongs to an outline.** A point belongs to an outline when it is in it, or lies on an edge of any of its rings, also of a hole. So all four sides belong, and a ring of one corner has that one point.
- **Long.** Outlines, parts, rings and corners each count as one thing.
- **What is no input.** A number that is not whole, a mark that is not one of those named, a list that is longer or shorter than the one it belongs to where no refusal names this: nothing is said about these. Missing is allowed only where it is named.
- **Refusals.** The reasons of a section are looked at in the order of its list. The first that holds is the answer, and there are no figures then. All inputs are looked at, also those that play no part in the answer.

## 2. The points of a repaired shape (entry 335)

A shape whose lines cross each other can be read in several ways. This section says which points it has, not how a library finds its new edges.

**Input.** An outline, `kx` and `ky`, a list of points, and `fill` = `odd`, `round` or `side`.

**Turns.** For a ring and a point, take the edges that count (section 1). An edge from P to Q goes *up* when Q is north of P, else *down*. The *turns* are the number that go up less the number that go down. The *direction* of a ring is 1 when the sum of P.x · Q.y - Q.x · P.y over its edges is above 0, and else -1, also when it is 0. In a plain ring all points have turns equal to its direction.

**Rule.** A point is in the repaired shape

- with `odd`: when it is in the outline (section 1);
- with `round`: when for at least one part the turns of its first ring are not 0 and those of each of its holes are 0;
- with `side`: when S ≥ 1. S is a sum over all rings of all parts of direction times turns, where that of a first ring is added and that of a hole is subtracted.

A part without a ring has no points.

**Answer.** For each point, in or not. `area`, the area of the repaired shape. `lost`, the area of the points that are in with `odd` and not with the `fill` that is asked. `added`, the reverse. All three in cm² on the ground with `kx` and `ky`, nearest. `same`: true when for each two of the three ways the points on which they differ have no area. `same` does not depend on `fill`.

**Refused:** 1. *Long*: more than 100,000,000 things, where each point of the list counts too. 2. *Scale*: `kx` or `ky`. 3. *Corner*: a corner out of range. 4. *Point*: a point of the list out of range.

> **CHOICE, `fill`.** *Code*: `side`. On 22,000 made-up points `buffer(0)` of the library GEOS never differs from it; on 20,000 other made-up shapes a reviewer found 10 where it does, most with sides that touch. For all 2,676 water bodies, 114 watersheds and 443 villages of Chintamani the three ways agree. Of a figure of eight it keeps one half, and says nothing. `make_valid` of the same library gives `odd`, but for places in two parts, which it leaves out, and in a few made-up shapes whose sides touch or lie on one another. We recommend `odd`, since all our other programs read an outline this way, and to look at each shape for which `same` is false. `round` is better for a track that a person walked, where the end runs over the start: with `odd` the place that was walked round twice is out.

**Examples.** `kx` = `ky` = 100,000,000. Corners are in thousandths of a degree, 100 m, so a square of 1 is 1 ha. Areas are in ha.

| | Outline | `odd` | `round` | `side` | `same` |
|---|---|---|---|---|---|
| 2.1 | square (0,0) (2,0) (2,2) (0,2) | 4 | 4 | 4 | true |
| 2.2 | figure of eight (0,0) (2,2) (2,0) (0,2) | 2 | 2 | 1, the east half, lost 1 | false |
| 2.3 | the same from the end to the start: (0,2) (2,0) (2,2) (0,0) | 2 | 2 | 1, the west half, lost 1 | false |
| 2.4 | uneven halves: (0,0) (0,4) (3,1) (3,3) | 5 | 5 | 4, the west half, lost 1 | false |
| 2.5 | the square of 2.1 twice in one ring, eight corners | 0 | 4, added 4 | 4, added 4 | false |
| 2.6 | a track over its start: (0,0) (4,0) (4,4) (1,4) (1,1) (3,1) (3,3) (0,3) | 11 | 15, added 4 | 15, added 4 | false |
| 2.7 | square (0,0) to (4,4) with a hole (3,1) to (6,2), beyond its side | 17 | 15, lost 2 | 15, lost 2 | false |
| 2.8 | two parts, (0,0) to (2,2) and (1,0) to (3,2) | 6 | 6 | 6 | true |
| 2.9 | a part (0,0) to (2,2) with a hole (1,0) to (3,2), and a part (2,0) to (4,2) | 6 | 6 | 4, lost 2 | false |
| 2.10 | two parts with a common side, (0,0) to (2,2) and (2,0) to (4,2) | 8 | 8 | 8 | true |
| 2.11 | no part, or a ring (0,0) (2,2) | 0 | 0 | 0 | true |

2.12. *Points.* In 2.1, (0,1) and (1,0) are in, (2,1) and (1,2) are out, for all three. In 2.10 (2,1) is in. In 2.6, (2,2) is out with `odd` and in with the others.
2.13. `kx` = 0 and a corner at 60.001°: *Scale*. A corner and a point at 60.001°: *Corner*. The point alone: *Point*.

## 3. Which shapes remain (entries 335 and 341)

**Input.** At most 1,000,000 shapes. For each: `drawn`, the area of its outline, or missing when it has no outline; `stored`, an area that came with it, or missing. Both from 0 to 10^17. `source` = `column`, `each` or `drawn`. `least`, from 0 to 10^17, in the code 40,000,000,000, which is 400 ha. A layer without a column of stored areas is one where all are missing.

`drawn` is `area` of section 2, or that of [native/overlaps](../../../native/overlaps/README.md) on the ellipsoid.

**Rule.** For each shape, the first that holds:

1. `drawn` is missing: out, reason 1, no outline.
2. `drawn` is 0: out, reason 2, no area.
3. Its *area* is `drawn` when `source` = `drawn`. With `each` it is `stored`, or `drawn` when that is missing. With `column` it is `stored`, also when that is missing, if some shape that is not out by 1 or 2 has a `stored` that is known. If none has, it is `drawn`.
4. The area is missing: out, reason 3.
5. The area is at most `least`: out, reason 4.
6. Else it remains, reason 0.

**Answer.** The numbers of the shapes that remain, from 1, in the order of the list. For each shape its reason and its area, which is missing for 1, 2 and 3.

**Refused:** 1. *Long*. 2. *Least*. 3. *Area*: a `drawn` or `stored` out of range.

> **CHOICE, `source`.** *Code*: `column`. So one blank area takes its watershed away, though its outline is there, and if all are blank all are measured. We recommend `each`, or `drawn` for all: the stored area of Chintamani is 0.38% larger than the outline ([faults of overlaps](../overlaps/faults.md), 2), so a mixed list has two measures.
>
> **CHOICE, a limit.** Exactly `least` is out. *Code*: the same.

**Examples.** `least` = 400 ha, areas in ha.

| | `drawn`, `stored` | `column` | `each` | `drawn` |
|---|---|---|---|---|
| 3.1 | 500, 400; 500, 401; 390, 401 | 2, 3 | 2, 3 | 1, 2 |
| 3.2 | 500, 500; 500, missing | 1, the second has reason 3 | 1, 2 | 1, 2 |
| 3.3 | 500, missing; 300, missing | 1 | 1 | 1 |
| 3.4 | missing, 900; 500, missing | 2: the 900 is no known area of the list | 2 | 2 |
| 3.5 | 0, 900; 500, 0 | none: 2 and 4 | none | 2 |
| 3.6 | empty list | none | none | none |

3.7. `least` = -1 and an area of -1: *Least*. 400 ha and 1 cm² remains, 400 ha is out. A `stored` of 10^17 + 1 is *Area*, also with `drawn`.

## 4. Largest stream order and catchment at a water body (entries 333, 334 and 137)

**Input.**

| | Range |
|---|---|
| the outline of the body | |
| `kx`, `ky` at its centre | 1 to 120,000,000 |
| `area` of the body, cm² | 0 to 10^17 |
| `grow`, mm; 15,000 in the code | 0 to 1,000,000 |
| `small`, cm²; 9,000,000 in the code, which is 900 m² | 0 to 10^17 |
| `take` = `centre` or `touched` | |
| two maps, of stream order and of catchment, each with its own grid: `x0`, `y0`, the west and north side | -180 to 180 and -60 to 60 degrees |
| `dx`, `dy`, the size of a pixel | 1 to 10^15 units |
| rows from the north, each a list of values | -10^15 to 10^15 or missing |

Pixel (r, c), counted from 0, is the square from `x0` + c · `dx` to `x0` + (c + 1) · `dx`, and from `y0` - (r + 1) · `dy` to `y0` - r · `dy`. A map without rows is allowed.

**Rule.** For each map:

1. The *margin* g is `grow` when `area` is below `small`, and else 0.
2. With `centre` the body *takes* a pixel when the centre of the pixel is in the outline, or when g > 0 and the centre is at most g from an edge of the outline on the ground. The distance to an edge is that to its nearest point, its ends included. The edges of all rings count, also those of holes: a centre in the middle of a hole of 20 m by 20 m is taken with a margin of 15 m.
3. With `touched` it takes a pixel when the centre is in the outline, or when an edge has a point strictly within the square. An edge between two equal corners is that point. The margin plays no part.
4. The figure is the largest known value of the pixels that it takes, and missing when there is none.

**Answer.** For each map the figure, the number of pixels that the body takes, and how many of them have a value. Only pixels of the map are counted.

**Refused:** 1. *Long*: more than 100,000,000 things in the outline, or more than 10^9 pixels in both maps together, rows of different length counted as they are. 2. *Scale*. 3. *Area*. 4. *Corner*. 5. *Margin*: `grow` or `small`. 6. *Grid*: `x0`, `y0`, `dx` or `dy` of either map. 7. *Map*: two rows of one map with different lengths. 8. *Value*.

Entry 334 is `centre`, 137 is `touched`. With `grow` = 0, `centre` is `coarse` of [native/near](../../../native/near/README.md), which also has the pixels of a finer map, and a test whether order and catchment fit together.

> **CHOICE, `take`.** *Code*: Earth Engine as we read its documentation `centre`, the local code `touched`. A pixel that is touched only at a side or a corner is not taken here. For a pond beside a river, `touched` gives the order of the river. We recommend `fine` of native/near where the pixels of the body are known, and else `centre`.
>
> **CHOICE, nothing found.** *Code*: 0, which is also written for a pixel without a stream. Here it is missing.
>
> **CHOICE, `small`.** 900 m² is the area of one pixel. A body of that area or more can still miss every centre, when it is narrow: example 4.2. Of the 2,676 bodies of Chintamani 15 to 31 are in this case, by the place of a grid of 30 m, for 21 places in line with the 10 m pixels or at random. The grid of the published map was not at hand. A margin for each body that has no pixel would be better.
>
> **CHOICE, a simpler outline.** *Code*: before the margin, Earth Engine joins the parts, which changes no point, and leaves corners out as long as no side moves by more than 1 m. How it chooses them is not written down, so the rule leaves it out. It can only matter for centres within 1 m of the edge that decides. A comment in the code says that holes are removed. Here they stay.

**Examples.** `kx` = `ky` = 100,000,000, so 0.00001 degree is 1 m, and positions are in m. A grid of 30 m with `x0` = 0, `y0` = 90 and the rows 1 2, 3 4, 5 6. The centres are at x = 15 and 45, y = 75, 45 and 15. A rectangle is written as west, south, east, north. `grow` = 15 m, `small` = 900 m².

| | Body and area | `centre` | `touched` |
|---|---|---|---|
| 4.1 | (0, 0, 10, 89), 890 m²: the centres are 5 m away | 5, 3 pixels | 5, 3 pixels |
| 4.2 | (0, 0, 10, 90), 900 m²: no margin | missing, 0 pixels | 5, 3 pixels |
| 4.3 | (30, 0, 40, 30), 300 m²: 15 m from one centre, 5 m from the other | 6, 2 pixels | 6, 1 pixel |
| 4.4 | (31, 0, 40, 30), 270 m² | 6, 1 pixel | 6, 1 pixel |
| 4.5 | (0, 0, 60, 60) with a hole (10, 10, 20, 20), 3,500 m² | 6, 3 pixels | 6, 4 pixels |
| 4.6 | the same, `small` = 3,501 m² | 6, 6 pixels: also the two with y = 75, 15 m to the north | 6, 4 pixels |
| 4.7 | a ring with the one corner (15, 0), area 0 | 5, 1 pixel | missing, 0 pixels: it is on a side |
| 4.8 | (100, 0, 110, 10), beside the map | missing, 0 pixels | the same |

4.9. The body (0, 0, 60, 30) with the last row 5, missing: 5, 2 pixels, 1 with a value. With both missing: missing, 2 and 0.
4.10. `area` = -1 and `grow` = -1: *Area*. `grow` = -1 and `dx` = 0: *Margin*. A row too short and a value of 10^15 + 1: *Map*.

## 5. Identifier and villages of a water body (entries 136 and 140)

**Input.** A list of outlines, the bodies. A list of watersheds, each a text, its number, and an outline. A list of villages, each a name, which can be missing, and an outline; the whole list can be *absent*, which is not the same as empty. `meet` = `touch` or `area`. A text has at most 10,000 characters of Unicode, however many bytes they take.

**Meets.** Two outlines meet with `touch` when some point belongs to both, so also when they share a side or a corner only, or one lies in the other. They meet with `area` when the points that are in both have an area above 0. Two outlines touch exactly when an edge of one has a point in common with an edge of the other, or a corner of one belongs to the other.

**Rule.** For each body, with its place i in the list from 0:

1. The *identifier* is the texts of all watersheds that it meets, in the order of their list, with `_` between two, then `_`, and then i in decimal digits. If it meets none, it begins with `_`.
2. The *names* are the different known names of all villages that it meets, in growing order. Texts are compared by the numbers of their characters in Unicode, the first difference decides, and a text comes before a longer one that begins with it.
3. The *text* is these names with a comma and a space between two, and missing when there is none.
4. The *list* is `[`, the names with a comma between two, and `]`. Each name stands between two `"`. In it `"` becomes `\"`, `\` becomes `\\`, and the characters 8, 9, 10, 12 and 13 become `\b`, `\t`, `\n`, `\f` and `\r`. Every other character below 32 becomes `\u` and four digits of base 16, with small letters. All others stay.

**Answer.** For each body: the identifier; how many watersheds it meets; how many villages it meets, each line of the list once; how many of these have no name; how many different names; the text; the list. When the villages are absent, the last five are missing.

**Refused:** 1. *Long*: more than 100,000,000 things in all outlines, or a text that is too long. 2. *Corner*. 3. *Number*: a watershed whose text is missing.

No two bodies of one list get the same identifier, as i differs and stands after the last `_`.

> **CHOICE, an identifier that lasts.** *Code*: this one. It changes for all later bodies when one body is added before them, and when a new year changes the list. Whoever stores it, such as a plan of works, then points at another body. The rule states it as it is. Something that comes from the body itself, or a table of old and new identifiers, would last ([rule C](../../pipelines/C/rule.md), step 9).
>
> **CHOICE, `meet`.** *Code*: `touch`; on Earth Engine also up to 1 m away. A tank that ends at the border of a village gets the neighbour too. We recommend `area`.
>
> **CHOICE, names or villages.** *Code*: gives the number of different names as the number of villages. Two villages with one name count once, and one without a name does not count. Here both numbers are given. A village that has two lines counts twice. For numbers of the census see [native/villages](../../../native/villages/README.md).

**Examples.** Rectangles as west, south, east, north, in thousandths of a degree. Watersheds `12_100` (0, 0, 10, 10) and `12_101` (10, 0, 20, 10).

| | Body | `touch` | `area` |
|---|---|---|---|
| 5.1 | 0: (8, 4, 12, 6) | `12_100_12_101_0` | the same |
| 5.2 | 1: (2, 2, 3, 3) | `12_100_1` | the same |
| 5.3 | 2: (4, 10, 6, 12), a common side | `12_100_2` | `_2` |
| 5.4 | 3: (20, 10, 22, 12), a common corner | `12_101_3` | `_3` |
| 5.5 | 4: (30, 0, 31, 1) | `_4` | `_4` |

5.6. Villages Tara, Asha, Asha, one without a name, and `Do"b`, all with the outline (0, 0, 10, 10), and the body (2, 2, 3, 3): 5 villages, 1 without a name, 3 names, text `Asha, Do"b, Tara`, list `["Asha","Do\"b","Tara"]`.
5.7. Only the village without a name: 1, 1, 0, text missing, list `[]`. An empty list of villages: 0, 0, 0, missing, `[]`. An absent one: five times missing.
5.8. The body (4, 4, 5, 5) and a village (0, 0, 10, 10) with a hole (3, 3, 6, 6): they do not meet. With the hole (4, 4, 5, 5) they do with `touch`, and not with `area`.
5.9. A body with a ring of the one corner (10, 5): both watersheds with `touch`, none with `area`.
5.10. A corner at 60.001° and a watershed without a text: *Corner*.

## 6. The census record of a water body (entry 142)

**Input.** *Bodies*: an outline, `size` in m² from 0 to 10^13, and a value for each column of the bodies. *Points* of the census: a position, `kx` and `ky` there, `size` in m² from 0 to 10^13 or missing, and a value for each column of the census. A value is a text or missing. The names of the columns of each table are texts. `reach`, from 0 to 10,000,000 mm, 90,000 in the code. `noarea` = `zero` or `only`. `keep` = `closest` or `first`.

The size of a point comes from its spread area, or its capacity over its depth, as in step 10 of [rule C](../../pipelines/C/rule.md). The layer has the size of a body in ha: 1 ha is 10,000 m².

**Rule.** Bodies and points have their places in the lists, from 1, as numbers.

1. A body is *near* a point when the point belongs to it, or is at most `reach` from one of its edges on the ground, with the `kx` and `ky` of the point. Exactly `reach` is near.
2. A point with a size *chooses* the near body for which the difference of the two sizes is smallest, the lowest number among equals, and none when no body is near. A point without a size does the same with size 0 when `noarea` = `zero`. When it is `only`, it chooses the near body if there is exactly one, and else none.
3. A body *keeps* one of the points that chose it. With `closest`: that with the smallest difference. A point without a size comes after all others when `noarea` = `only`, and has the difference to 0 when it is `zero`. Among equals the lowest number. With `first`: the lowest number. A point that is not kept does not choose again.
4. The columns of the answer are those of the bodies in their order, and then those of the census that the bodies do not have, in their order. A census column with the name `uid` is left out. If the bodies have a column `uid`, it stays with their own values.
5. The value of a body in a column is that of the point it keeps, if the census has this column and the value is known. Otherwise it is the body's own value, and missing when the bodies do not have the column.

**Answer.** For each point the body that it chose, for each body the point that it keeps, 0 for none. The columns, and the values of each body.

**Refused:** 1. *Long*: more than 1,000,000 points, 100,000,000 things in the outlines, or 1,000 columns in a table. 2. *Reach*. 3. *Scale*. 4. *Corner*. 5. *Point*: a position out of range. 6. *Area*: a size. 7. *Names*: two columns of one table with the same name, also two columns `uid` of the census. 8. *Fields*: a row that has not one value for each column of its table.

Steps 1 to 3 are proved apart: 1 as section 9 of native/near, 2 and 3 in native/villages.

> **CHOICE, `noarea`** ([#977](https://github.com/fplaunchpad/core-stack-backend/issues/977)). *Code*: `zero`, so such a point goes to the smallest body near it. We recommend `only`.
>
> **CHOICE, `keep`.** *Code*: `closest` in the local code, `first` on Earth Engine ([#894](https://github.com/fplaunchpad/core-stack-backend/issues/894)).
>
> **CHOICE, no limit for the difference.** *Code*: the same. A record of 50 ha can go to a pond of 0.02 ha, if that is the only one near.
>
> **CHOICE, a body without a point.** *Code*: writes the text `NA` in the columns of the census, and leaves a value blank that the point does not have. Here both are missing, and the number of the point tells them apart.

**Examples.** Positions in m, as in section 4. Body 1 is (0, 0, 10, 10), 100 m². Body 2 is (60, 0, 100, 50), 2,000 m². `reach` = 90 m.

1. A point at (100, 5) is 90 m from body 1 and belongs to body 2. Size 1,050: the differences are 950 and 950, so body 1. Size 1,051: body 2.
2. At (100.001, 5) only body 2 is near: size 1,050 gives body 2. At (200, 5), size 5: none.
3. *No size.* At (30, 5) both are near: `zero` gives body 1, `only` none. At (150, 5): body 2 with both.
4. *Two points.* At (30, 5), sizes 3,000 and 1,900: both choose body 2. `closest` keeps 2, `first` keeps 1. Body 1 has none.
5. *Two alike.* Sizes 2,100 and 1,900 at (30, 5): `closest` keeps 1.
6. *One without a size.* At (150, 5) a point without a size and one of 9,000: `only` and `closest` keep 2, though the difference is 7,000. With `zero` the first has 2,000, and is kept.
7. *Columns.* Bodies `name`, `depth` with body 2 = Kere, 3. Census `depth`, `uid`, `owner` with its point = missing, 77, Asha. The answer has `name`, `depth`, `owner`: Kere, 3, Asha. With a depth of 5 at the point: Kere, 5, Asha. Body 1 without a point: its own two values, and missing.
8. *The first in the order of refusals.* `reach` = -1 and `kx` = 0: *Reach*. A size of -1 and `depth` twice: *Area*.

## 7. Water bodies and ponds (entry 143)

**Input.** A list of outlines, the bodies, and one of ponds. `meet` as in section 5. `join` = `groups` or `each`.

**Rule.**

- `groups`: a body and a pond that meet are in one group, and so is whatever is tied to them by further bodies and ponds that meet. Two bodies that meet each other, or two ponds, are not tied by this alone. Each group is one line. First come the groups with a body, by their lowest body, then the others, which are single ponds, by the pond.
- `each`: one line for each body, in order, with all ponds that it meets, and then one for each pond that meets no body, in order.

**Answer.** For each line its bodies and its ponds, each by number from 1 in growing order, and its outline: all parts of its bodies in this order, then all parts of its ponds. Then the ponds that are in more than one line, in growing order. With `groups` there are none.

The outline is not melted into one, but by section 1 a place in two parts is in it once. So its area is right by section 2, or by native/overlaps.

**Refused:** 1. *Long*: more than 100,000,000 things. 2. *Corner*.

> **CHOICE, `join`.** *Code*: neither ([#894](https://github.com/fplaunchpad/core-stack-backend/issues/894)). A body that meets one pond is joined with it only if the pond meets no other body; else the body stays as it is and the pond is in no line. A body that meets several ponds comes once for each of them, each time with the whole union. We recommend `groups`: only there no land is lost and none is there twice, as long as bodies do not overlap each other and ponds do not either.
>
> **CHOICE, `meet`.** *Code*: `touch`. We recommend `area` where ponds and bodies come from different maps, and `touch` where they come from one.

**Examples.** Squares of side 2, by their south-west corner in thousandths of a degree. Bodies 1 (0, 0), 2 (3, 0), 3 (10, 0). Ponds 1 (1, 1), 2 (2, 1), 3 (20, 0), so body 1 is met by ponds 1 and 2, with a common side for pond 2, and body 2 by both, with a common side for pond 1.

1. `groups`, `touch`: bodies 1, 2 with ponds 1, 2; body 3; pond 3. Three lines.
2. `each`, `touch`: body 1 with 1, 2; body 2 with 1, 2; body 3; pond 3. Ponds 1 and 2 are in more than one line.
3. `area`: body 1 with pond 1; body 2 with pond 2; body 3; pond 3, for both values of `join`.
4. The line of body 1 and pond 1 has an area of 4 + 4 - 1 = 7 squares.
5. No body: each pond alone. No pond: each body alone. Neither: no line.
6. Two bodies with one outline and no pond: two lines.
7. *A chain.* Bodies 1 (6, 0), 2 (0, 0), 3 (3, 0) and ponds 1 (1.5, 0), 2 (4.5, 0), `groups` and `area`: one line, bodies 1, 2, 3 and ponds 1, 2.

## 8. What a reader of the figures has to look at

1. **A repaired shape gives no sign of what it lost.** In the code half of a watershed can go without a word. `lost` and `same` say so. `side` keeps the larger half of a figure of eight. When both are equal, the direction in which it was drawn decides, and the map does not show that.
2. **A walked track** that overlaps its start loses the double place with `odd`. For a field of 1 ha with an overlap of 20 m by 50 m that is 10%.
3. **Watersheds of up to 400 ha are left out** of whatever is worked out from section 3. Totals over what remains are not totals of the tehsil, and small watersheds lie often at its border.
4. **Order and catchment are the largest at any pixel**, and not those of the water that fills the body. A farm pond of 100 m² is widened by 15 m, so a river pixel with its centre 10 m from its bund can give it order 6 and a catchment of thousands of hectares. Whoever designs a spillway from such a catchment builds it far too large. How often this happens is not known: in the published layer of Chintamani 294 of the 1,157 bodies below 900 m² have order 4 or more, 237 of them not on a drainage line. That is 25%, and of the larger bodies, which are not widened, 24% have it too. So these figures do not show an effect of the widening. Whether the body lies on a drainage line is another field.
5. **The two maxima can come from different pixels.** They are not the order and the catchment of one place.
6. **A narrow tank of more than 900 m²**, such as a stretch of a stream 10 m wide, can have no order at all, while a smaller one has. In the code it reads as order 0, no stream.
7. **An identifier is not a name.** `12_100_7` in the layer of this year and in that of last year can be two tanks.
8. **The number of villages** says how many outlines a body meets, not who uses its water. A village whose land is all below the tank may not meet it. A sliver counts as much as a shore: of the bodies of Chintamani, 33 have less than 1% of their area in some village, and `area` meets the same villages as `touch` there. The town of Chintamani has 32 lines, so the 22 bodies in it meet 32 or 33 "villages". Count the different numbers of villages: 12 names in the layer belong to several villages, and 68 of its 443 lines have the number 0. A body that meets no village can lie where the layer has none: this one covers 62% of the area of the watersheds, and 884 of the 2,676 bodies meet no village in it, though the published layer of the bodies names some for each.
9. **The census record is that of the closest size within 90 m.** If the tank that was counted has dried up and is not on the map, its record goes to a pond beside it, with the owner, the depth and the state of repair of the other. Compare the two sizes before a work of repair is planned from it. A size of 0 in the census can be a blank. It is then given to the smallest body near, also with `only`, which knows a missing size and not a 0. In Chintamani 46 of the 212 matched records have a spread of 0. Where several ponds lie side by side with alike sizes, the choice says little.
10. **A merged group can be a chain.** With `touch` or `area`, tanks some hundred metres apart become one body when ponds lie between them. With `each`, adding up the areas of the lines counts shared ponds twice.
