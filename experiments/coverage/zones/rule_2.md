# What a water body or a point lies near: the rule in words

For a water body: whether a drainage line meets it, whether it belongs to a river or a canal, the largest stream order and catchment in it, its best year, and the corner that is farthest from its centre. For a point, such as a place where silt was taken out: the nearest water pixel, and the watersheds around it.

The rule follows CoRE Stack at revision d5cdc25d. A line with **CHOICE** is a decision that the team should confirm. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does. [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong. How water bodies are found is in [rule_1.md](rule_1.md). Nothing of it is needed here.

A program is exact in all of this except `kx` and `ky`. For these two it has to find bounds that are at most 10^-6 apart, and say in `sure` whether the bounds round to one number.

## 1. Numbers

| Quantity | Unit and range |
|---|---|
| Position | degrees on WGS 84, longitude `x` east and latitude `y` north, as exact numbers. `x` from -180 to 180, `y` from -60 to 60 |
| Limit of a distance | whole metres, 0 to 10,000 |
| Distance that is given out | whole millimetres; -1 for none |
| Share of a season | whole hundredths of a percent, 0 to 10,000; -1 for missing |
| Stream order, catchment | whole numbers. The catchment is in hundredths of a hectare. -1 for missing |

"Exact" means that a decimal or binary number of a file is taken as the fraction that it is, and sums and products are not rounded. **Nearest** is the nearest whole number, and a half goes up: `floor(v + 1/2)`.

No square root is needed. Distances are compared by their squares. The nearest whole number to the root of a fraction `q ≥ 0` is `d` when `(2d - 1)² ≤ 4q < (2d + 1)²`, with only the second half of this for `d = 0`.

## 2. Shapes and geometry

**Shapes.** A *line* is a list of parts, and each part is a list of 1 or more corners joined in order. A part of one corner is a point. An *outline* is a list of parts, and each part a list of rings of at least 3 corners. The last corner of a ring is joined to the first. The first ring of a part is its outer ring, and the others are holes. All edges are straight in degrees.

**In an outline.** A point is in a ring when a ray from it to the east crosses the ring an odd number of times, where an edge counts when exactly one of its ends is strictly north of the ray and it passes strictly east of the point. A point is in a part when it is in an odd number of its rings. **A point that lies on an edge or a corner of any ring of a part is in the part**, also on the edge of a hole. A point is in the outline when it is in any part. So the border belongs to the shape, the inside of a hole does not, and parts that overlap do no harm. A ring that crosses itself is read by the same rule and not refused.

**The flat map.** Distances are measured in millimetres on a flat map made for one position `c`. The point `p` is at `((p.x - c.x) * kx, (p.y - c.y) * ky)`. With `φ` the latitude of `c` in radians, `a = 6378137000`, `f = 1/298.257223563`, `e² = f(2 - f)` and `w = 1 - e² sin²φ`:

- `kx` = nearest whole number to `(π/180) · a · cos φ / √w`
- `ky` = nearest whole number to `(π/180) · a · (1 - e²) / (w · √w)`

At 13.5°: `kx` = 108,263,475 and `ky` = 110,634,813. At 0°: 111,319,491 and 110,574,276. At 60°: 55,800,002 and 111,412,287.

For a point, `c` is the point. For a water body it is its centre: over all rings add `A = Σ t`, `X = Σ (x_i + x_{i+1}) t`, `Y = Σ (y_i + y_{i+1}) t`, with `t = x_i y_{i+1} - x_{i+1} y_i`, each ring with its sign turned so that its own `A` is not negative, outer rings added and holes subtracted. The centre is `X / 3A`, `Y / 3A`, each rounded to the nearest 10^-9 degree. A body with `A ≤ 0` has no centre and is refused.

**CHOICE, the geometry.** *Code*: Earth Engine measures on the ground, with a tolerance of 1 m. The local code measures in the UTM zone of the whole layer. A line at 495 m is then at 495.09 to 495.45 m, and at 500.7 m if the layer reaches from 77° to 90° east. The flat map is within 0.02 m of the ellipsoid at 1500 m and 13.5°, and within 0.05 m at 37°. For a body some kilometres long the scale at its ends differs from that at its centre: at 5 km from the centre and 13.5°, by about 0.02%, which is 0.1 m in 500 m.

**Distance** between two shapes is the smallest distance between a point of one and a point of the other. It is 0 when they share a point, for example when a line lies inside the body. It is reached at a corner of one of the two, or it is 0. So for a body and a line it is the smallest over all pairs of an edge of a ring and an edge of the line, unless a corner of the line is in the body. For a line inside a hole it is the distance to the edge of the hole. When both shapes are outlines, such as a tank and the outline of a river, it is also 0 when a corner of the body is in the other one.

**Touching** means distance 0. It does not depend on `kx` and `ky`.

## 3. On a drainage line

`true` when the body touches at least one drainage line, also at one corner or along its side. `false` when there is no line. *Code*: the same.

## 4. River, canal or neither

**Inputs.** The body; a list of rivers and one of canals, each a line or an outline with its fields: name, number and code for rivers, name, code and project for canals. A field can be missing. A whole list can be *absent*, which is not the same as empty. A limit `D`, usually 500 m.

A river is *near* when its distance from the body is at most `D`. Exactly `D` is near.

The type is the first of these that holds:

1. both lists are absent: `unknown`;
2. there is a near river that counts: `river`;
3. there is a near canal that counts: `canal`;
4. `individual`.

A river wins over a canal that is nearer. An absent list has no feature. The answer also says which lists were there.

**CHOICE, one list absent.** `partial` = `plain`: as above. *Code*: this, with two flags in the layer. `partial` = `unknown`: when the rivers are absent, every body is `unknown`; when the canals are absent, a body without a near river is.

**The match**, whose fields are copied. `pick`:

- `nearest`: the near one with the smallest distance, and among equals the first in the list. *Code*, local: the nearest, and it does not say which among equals;
- `first`: the first near one in the list. *Code*, Earth Engine.

Recommended: `nearest`. For a river the canal fields are empty, and the other way round. Without a match all are empty.

**CHOICE, features without a name.** `unnamed` = `accept`: they count like others. *Code*, Earth Engine. `unnamed` = `skip`: a river counts only when its name or its number is there, a canal only when its name or its code is there. Those that do not count are left out before the nearest is looked for. *Code*, local, is neither: it finds the nearest first and then drops it when both fields are missing, although a named river may be a little further away. Recommended: `accept`, since the question is whether there is a river.

## 5. Largest stream order and catchment

**Inputs.** The body as a set of pixels of the land cover map (10 m), or as an outline. A map of stream order and one of catchment area, each on its own grid of larger pixels (30 m). A number that the file marks as no data, or a pixel outside the map, is missing.

`pick`, for each map alone:

- `fine`: for each pixel of the body, the large pixel that holds its centre;
- `coarse`: the large pixels whose centre is in the outline, where here a centre on an edge belongs to the outline to its east, and on a level edge to the one north of it.

A pixel holds its west and north side and not its east and south side. The result is the largest number among these pixels that is not missing, and missing when there is none.

**CHOICE.** Recommended: `fine`. Every body has at least one such pixel. *Code*, local: every large pixel that the outline touches, which can add neighbours that only share a side. It is not offered. *Code*, Earth Engine: we believe `coarse`. In Chintamani 648 of 2,676 bodies hold no centre of a 30 m pixel.

**CHOICE, nothing found.** The rule says missing. *Code*: 0. The older function in `catchmentarea.py` leaves it empty.

**A check.** A stream of order `n` has at least `2^(n-1)` sources, so at least that many pixels drain into it. When the largest catchment has fewer pixels than that for the largest order, the two maps do not fit together, and the answer says so: `fits` is false. This needs the catchment area of one pixel, 9 hundredths of a hectare for pixels of 30 m: `fits` is `9 · 2^(n-1) ≤ catchment`, for `n ≥ 1`. When either is missing or `n < 1`, `fits` is not given. *Code*: no such check. It fails for 278 of the 2,676 published bodies.

## 6. Best year for water

**Input** for a body: for each of its years, oldest first, the share of its extent that has water in kharif (`k`), in kharif and rabi (`kr`), and in all three seasons (`krz`).

`score` = `lead`: take the first of the lists `krz`, `kr`, `k` whose largest number is above 0. The best year is the one with this largest number, the earliest among equals, and the score is this number. *Code*: this.

`score` = `sum`: for each year in which none of the three is missing, `k + kr + krz`. The best year is the one with the largest sum, the earliest among equals, if this is above 0.

A missing share is never the largest. When no share is above 0 there is no best year. *Code*: gives the first year with score 0 (123 bodies in Chintamani, in the seven years that the code reads), and fails on a missing share.

**CHOICE.** With `lead`, a year with 1% of water in all seasons beats one with full kharif and rabi. In Chintamani the year it takes has less than half of the best kharif share for 87 bodies. Recommended: `sum`.

**CHOICE, the years.** All that the body has. *Code*: 2017-18 to 2023-24 only. With all nine years the answer changes for 269 of 2,676 bodies.

**One year for a layer.** `layer` = `top`: the best year of the body with the highest score, the first in the list among equals. *Code*: this, but it does not say which among equals. `layer` = `votes`: the year that is the best one for most bodies, the earliest among equals. **CHOICE**: recommended `votes`. With `top` the scores of different seasons are compared, and in Chintamani 985 bodies share the top score of 100%, with all seven years among them. No body with a best year: no year.

## 7. Farthest corner

The corner of an outer ring with the largest distance from the centre of the body, on the flat map at the centre. Among equals the first, by part and then by place in the ring. The answer is the corner and its distance in whole millimetres, nearest.

`parts` = `all`: over the outer rings of all parts. `parts` = `first`: only that of the first part, though the centre is that of the whole. *Code*: `first`. **CHOICE**: recommended `all`. In Chintamani 601 bodies have several parts, and for 370 of them the first part does not have the farthest corner. The largest gap is 724 m.

No point of a body with an area is farther than its farthest corner, so nothing is lost by looking at corners only. Whether this corner is the outlet of a tank, which the code seems to want, is another question.

## 8. Nearest water pixel

**Inputs.** A point. One or more maps of land cover on one grid: north-west corner (`x0`, `y0`), pixels of `dx` by `dy` degrees, row 0 in the north, and column 0 in the west. A limit `D`, usually 1500 m.

A pixel is *water* when its code is 2, 3 or 4 in at least `need` of the maps. A missing code is not water. `need` is from 1 to the number of maps. **CHOICE**: *code*: 2 of the maps in the function in use, 1 of one map in the older one. With `need` above the number of maps nothing would ever be water, so it is refused.

The pixel of the point has the column `floor((x - x0) / dx)` and the row `floor((y0 - y) / dy)`, if that is on the map.

1. If this pixel is water: `here`, the position of the point itself, distance 0.
2. Otherwise, among the water pixels whose centre is at most `D` from the point: the one with the smallest distance, and among equals the one in the lowest row, then the lowest column. `near`, the centre of this pixel, and the distance.
3. Otherwise `none`, no position, and distance -1.

The point may lie outside the map. A map has to reach `D` beyond the point on all sides, or nearer water can be missed. The answer says so in `reaches`: true when the four points `D` to the west, east, north and south of the point are on the map, its border included.

**CHOICE, the distance is to the centre of the pixel** and not to its edge, so it is up to about 7 m too long for pixels of 10 m. *Code*: the same. It works out the number on a sphere of 6,371 km. For 1500 m on the ellipsoid that gives 1498 to 1508 m at 13.5°, by direction.

## 9. Watersheds near a point

All watersheds whose distance from the point is at most `D`, usually 1500 m, in the order of the list. A watershed that holds the point has distance 0. A point in a hole has the distance to the edge of the hole. None is an answer: the empty list.

*Code*: those that meet a circle of 1500 m, which Earth Engine draws with corners. The result can differ for a watershed that comes within centimetres or metres of the limit.

**CHOICE, the limit.** *Code*: 1500 m from the water, not from the place that was given.

## 10. What is refused

A refusal says which of these it is, and gives no figures.

- One body or watershed: no part, a ring with fewer than 3 corners, a corner out of range, more than 2 degrees across; for sections 4 and 7 also no area. The others are not affected.
- A line without a part, or a part without a corner.
- The run: a point out of range, a limit out of range, `dx` or `dy` not above 0, maps of different size, no map, `need` out of range, lists of shares of different length, a share that is not from -1 to 10,000.

An empty list of bodies, lines, rivers, canals or watersheds is not refused.

## 11. Examples

Computed by a program from this text. `Q` is the outline (78, 13), (78.002, 13), (78.002, 13.001), (78, 13.001). Its centre is 78.001, 13.0005, with `kx` = 108,484,539 and `ky` = 110,630,490. `H` is `Q` with the square hole from (78.0002, 13.0002) to (78.0006, 13.0006).

| | Body and line | Touches |
|---|---|---|
| 1 | `Q`, line from its corner (78.002, 13.001) to (78.003, 13.002) | yes |
| 2 | `Q`, line along its north side | yes |
| 3 | `Q`, level line at 13.001000001 | no, it is 0.11 mm away |
| 4 | `Q`, line inside it from (78.0005, 13.0005) to (78.0006, 13.0005) | yes |
| 5 | `H`, line inside the hole from (78.0003, 13.0003) to (78.0005, 13.0005) | no, distance 10,848 mm |

Types for `Q`, limit 500 m. Features are level lines north of it.

| | Rivers | Canals | Arguments | Type and match |
|---|---|---|---|---|
| 6 | one at exactly 500,000 mm | none | | river |
| 7 | one at 500,001 mm | none | | individual |
| 8 | one at 400 m | one at 50 m | | river |
| 9 | at 400 m, at 100 m | absent | `nearest` | river, the second |
| 10 | the same | none | `first` | river, the first |
| 11 | without name and number at 100 m, `P` at 200 m | none | `accept` | river, the first, no name |
| 12 | the same | none | `skip` | river, `P` |
| 13 | without name and number at 100 m | one at 300 m | `skip` | canal |
| 14 | two at 100 m | none | `nearest` | river, the first |
| 15 | empty | empty | | individual |
| 16 | absent | absent | | unknown |
| 17 | absent | one at 600 m | `plain` | individual; with `unknown` it is unknown |

Best year among 17-18, 18-19, 19-20:

| | `k` | `kr` | `krz` | `lead` | `sum` |
|---|---|---|---|---|---|
| 18 | 10000 9000 10000 | 5000 8000 8000 | 0 100 0 | 18-19, score 100 | 19-20, 18000 |
| 19 | 10000 9000 10000 | 5000 8000 8000 | 0 0 0 | 18-19, score 8000 | 19-20, 18000 |
| 20 | 0 0 0 | 0 0 0 | 0 0 0 | none | none |
| 21 | -1 3000 3000 | 0 0 0 | 0 0 0 | 18-19, score 3000 | 18-19, 3000 |

Farthest corner:

22. `Q`: all four are equally far, so the first, (78, 13), 121,773 mm.
23. `Q` and a second part from (78.004, 13) to (78.005, 13.001), starting at (78.004, 13), then (78.005, 13): with `all` the corner (78.005, 13), 312,310 mm. With `first` (78, 13), 241,471 mm.

Nearest water on a map of 5 by 5 pixels, `x0` = 78, `y0` = 13.5, `dx` = `dy` = 0.0001. The middle of pixel (2,2), row and column, is `M` = (78.00025, 13.49975). There `kx` = 108,263,587 and `ky` = 110,634,811.

| | Water | Point | Answer |
|---|---|---|---|
| 24 | (2,2) | 78.00021, 13.49979 | here, the point itself, 0 |
| 25 | (0,2), (2,0) | `M` | near, (2,0) at 78.00005, 13.49975, 21,653 mm. A step to the west is shorter than one to the north |
| 26 | (1,2), (2,1), (2,3), (3,2) | `M` | near, (2,1), 10,826 mm. (2,3) is as near and comes later |
| 27 | none | `M` | none, -1 |
| 28 | (0,0) | `M`, limit 30 m | none, -1: it is 30.96 m away |
| 29 | (0,0) | 78.0011, 13.4989, off the map | near, (0,0), 162,534 mm |
| 30 | (2,2) | 78.0003, 13.4998, a corner of four pixels | the point is in pixel (2,3). Near, (2,2), 7,740 mm |
| 31 | (2,3) | the same | here, 0 |

This map is far smaller than the limit, so `reaches` is false in all eight.

Watersheds, limit 1500 m, with `Q` as the watershed:

32. The point (78.002, 13.0005), on its side: distance 0, in the list.
33. A point 1,500,000 mm to the east of that side: in the list. At 1,500,001 mm: not.
34. `H`, the point (78.0004, 13.0004) in the hole: 21,697 mm.

Section 5. Large pixels of 0.0003 by 0.0003 degrees from the corner (78, 13.5), one row with stream orders `1 5` and catchments `9 100`; small pixels of 0.0001:

35. A body of the small pixel (0,2): `fine` gives order 1 and catchment 9, and `fits` is true. `coarse` gives missing for both.
36. A body of (0,2) and (0,3): `fine` gives 5 and 100. `fits` is false, since order 5 needs 144.
37. A body of (0,4), whose map of stream order has no data there: order missing, catchment 100, and `fits` is not given.

One year for a layer:

38. Three bodies: that of line 19, one with `k` 3000 0 0 and one with `k` 2000 1000 0, the rest 0. With `lead`, `top` gives 18-19 and `votes` gives 17-18. A layer whose only body is that of line 20 has no year.

## 12. Points made explicit

The second program found these places open. They are decided as it read them.

1. A field with an empty text or only spaces is there. Whoever reads the files has to turn a blank field into a missing one, if that is what the source means.
2. `fine` is only for a body given as a set of pixels. For an outline alone it is refused. `coarse` for a set of pixels takes the squares of the pixels as the outline. With both, a set of pixels is refused when the outline of its squares would be: without a pixel, beyond the range of positions, or more than 2 degrees across.
3. A river or canal that is an outline is refused for no part, a ring with fewer than 3 corners, or a corner out of range, but not for its width.
4. A faulty line, river or canal refuses the answer of the body it is given with, also when it is far away.
5. A stream order or a catchment of -1 is missing, also where the file does not mark it. Other numbers below 0 are present.
6. With `partial` = `unknown` and `unnamed` = `skip`, "a body without a near river" means without a near river that counts.
7. A ring with `A` = 0 adds nothing to `X` and `Y`.
8. A centre that is out of range is refused as a corner out of range.
9. A corner of a line that is out of range is refused.
10. A first corner repeated at the end of a ring is a corner like others. So a ring A, B, A has 3 corners, no area, and is not refused for the number of its corners.
11. A part of an outline without a ring is refused.
12. A map without rows or columns is accepted and holds no water. A map that leaves the range of positions is not refused.
13. `sure` belongs to every answer that uses `kx` or `ky`, so not to sections 3, 5 and 6.

The distance of the match in section 4 and of each watershed in section 9 is given out too.

## 13. What a reader of the figures has to look at

These change no answer. They came up in a review.

1. *`fits` is false* when the two maps do not fit together, and also when the catchment is missing at the pixel of the largest order but there at another pixel. Orders 1 and 5 with catchments 9 and missing give 5, 9 and false.
2. *Missing land cover* counts as not water. `reaches` says only that the map is large enough, so an answer "none" with `reaches` true can come from a map with holes.
3. *`sum`* adds the shares of `k`, `kr` and `krz`, so water that stays all year counts three times and water of kharif alone once. That favours lasting water. The rule does not check that `krz ≤ kr ≤ k`.
4. *A river given as a line* has no width. A body in a wide river bed can be more than `D` from the line and come out as `individual`. "Near a river" says how far the river is, and not that water flows between the two.
5. *One scale for each body.* The length of a degree is taken at one latitude for the whole body. The reviewer estimates the error from east to west, at 1 degree from the centre, as 0.4% at 13.5° north and 1.3% at 37°. We have not measured it.
