# Water bodies and their zones of influence: the rule in words

From yearly maps of land cover: which pixels form a water body, its area and its centre, the radius of the zone of influence, the circle and its area. Also the centre of a watershed, and the years that a window of dates stands for.

The rule follows CoRE Stack at revision d5cdc25d. A line with **CHOICE** is a decision that the team should confirm. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does. [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong. What a water body lies on or near is in [rule_2.md](rule_2.md), which can be read alone.

## 1. Numbers

| Quantity | Unit and range |
|---|---|
| Position | degrees on WGS 84, longitude `x` east and latitude `y` north, as exact numbers. `x` from -180 to 180, `y` from -60 to 60 |
| Centre that is given out | whole 10^-9 degrees (about 0.1 mm) |
| Area of a pixel, a body or a watershed | whole square centimetres. A body has 1 to 10^15 (10,000,000 ha) |
| Area of a zone | whole hundredths of a hectare |
| Length | whole millimetres |
| Year | the calendar year in which a July-June year begins |

"Exact" means that a decimal or binary number of a file is taken as the fraction that it is, and sums and products are not rounded. Rounding happens only where the rule says so. **Nearest** is always the nearest whole number, and a half goes up, towards plus infinity: `floor(v + 1/2)`.

## 2. The geometry

- **Edges.** The edge between two corners is a straight line in degrees, on the plane with axes `x` and `y`. It is not the shortest way over the ground.
- **Centres** are worked out on this plane of degrees, exactly.
- **Distances** are measured on a flat map in millimetres that is made for one position `c`, with a scale to the east `kx` and one to the north `ky` that fit the WGS 84 ellipsoid at the latitude of `c`. The squared distance from `c` to `p` is

  `((p.x - c.x) * kx)² + ((p.y - c.y) * ky)²`

With `φ` the latitude of `c` in radians, `a = 6378137000` mm, `e² = f(2 - f)`, `f = 1/298.257223563` and `w = 1 - e² sin²φ`:

- `kx` = nearest whole number to `(π/180) · a · cos φ / √w`
- `ky` = nearest whole number to `(π/180) · a · (1 - e²) / (w · √w)`

| Latitude | `kx`, mm per degree | `ky` |
|---|---|---|
| 0 | 111319491 | 110574276 |
| 13.5 and -13.5 | 108263475 | 110634813 |
| 28.6 | 97811668 | 110829194 |
| 60 | 55800002 | 111412287 |

Against the geodesic on the ellipsoid, a distance of 1500 m is off by at most 0.02 m at 13.5° and 0.05 m at 37°, one of 2000 m by at most 0.03 m and 0.09 m (20,000 directions tried at each).

**CHOICE, the geometry.** *Code*: four of them. Earth Engine takes centres, areas and circles on the ground. The local code takes the centre of a watershed in degrees, the centre and circle of a body in the UTM zone of the whole layer, and the area in EPSG:6933. In Chintamani this matters little: the centres of the 114 watersheds in degrees are at most 0.60 m from those in UTM and 0.67 m from those in EPSG:6933, and those of the 2,676 water bodies at most 0.01 m from UTM. The rule has one geometry that needs no projection.

Not handled: shapes across the 180° meridian, and shapes wider or higher than 2 degrees. They are refused.

## 3. Water bodies from maps

**Inputs.** `n ≥ 1` maps of land cover, one for each year, oldest first, all on one grid. The grid has its north-west corner at (`x0`, `y0`) and pixels of `dx` by `dy` degrees, both above 0. Row 0 is the northern one, column 0 the western one. For each pixel: whether it is inside the area of interest. For each row: the area of one of its pixels. A code of land cover from 1 to 13 is known. Every other number, 0 among them, means missing.

**Water in a year.** The code is 2, 3 or 4.

**Wet pixel.** It is inside the area, and

- `gap` = `ignore`: it has water in at least one of the years used;
- `gap` = `strict`: the same, and its code is known in all the years used.

**CHOICE, a year without data at a pixel.** The rule recommends `ignore`. *Code*: not known. It joins the years with `Or`, and as we read Earth Engine's documentation a pixel that is masked in one year is masked in the result, which is `strict`. In Chintamani the pixels without data are the same in all nine years, so nothing shows it.

**CHOICE, the years used.** `all`: every map. `but_last`: every map but the last one, except when there is only one map. *Code*: `but_last`, which is a fault ([#22](https://github.com/fplaunchpad/core-stack-backend/issues/22)). The published layer has the last year. Recommended: `all`.

**Body.** Two wet pixels are joined when one can walk from one to the other over wet pixels, each a neighbour of the one before. A body is a set of all wet pixels that are joined to one of them. So each wet pixel is in exactly one body.

- `join` = 8: neighbours share a side or a corner. *Code*: this. `join` = 4: they share a side. **CHOICE**: with 8, two ponds that touch at one corner are one body. In Chintamani there are 3,361 bodies with 8 and 4,249 with 4.
- The walk may not leave the area of interest. So a pond that the border cuts is as many bodies as it has pieces inside, each with the area of its piece. **CHOICE**: *code*, local: cuts the shape along the line, through pixels. The rule takes whole pixels by their centre, as for land cover. In Chintamani this moves 25 centres, by at most 15 m.
- **CHOICE**, `least`: bodies with fewer than `least` pixels are left out. *Code*: no such step, so 1. The published layer has no body of one pixel, so 2: 684 of the 3,361 have one pixel.

**Order.** Bodies are numbered 0, 1, 2, ... by their first pixel, the one in the lowest row, and in that row in the lowest column. Those left out get no number.

**For each body:** its pixels, their number, its area, which is the sum of the areas of its pixels, and its centre. The centre is `(X, Y)`, each to the nearest 10^-9 degree, where `X` is the mean of the longitudes of the centres of its pixels, and `Y` that of the latitudes. The centre of the pixel in row `r` and column `c` is at `x0 + (c + 1/2) dx`, `y0 - (r + 1/2) dy`. This is also the centre of the outline by section 4.

No map with a wet pixel: an empty list. That is an answer and not a refusal.

## 4. Centre and area of an outline

For a watershed, and for a water body that is given as an outline.

**An outline** is a list of parts. A part is a list of rings: the first is its outer ring, the others are its holes. A ring is a list of at least 3 corners, and the last one is joined to the first one. A first corner that is repeated at the end changes nothing.

For a ring with corners `(x_i, y_i)` let `t_i = x_i y_{i+1} - x_{i+1} y_i`, and

- `A = Σ t_i`, `X = Σ (x_i + x_{i+1}) t_i`, `Y = Σ (y_i + y_{i+1}) t_i`.

If `A` is negative, all three change their sign, and if it is 0 the ring adds nothing, so the direction of a ring does not matter. Add the three over all outer rings and subtract those of all holes. This gives `A`, `X`, `Y` of the outline.

- The **centre** is `X / 3A`, `Y / 3A`, each to the nearest 10^-9 degree.
- The **area** is the nearest whole number to `A/2 · kx · ky / 100`, with the `kx` and `ky` of the rounded centre. For the 2,676 water bodies of Chintamani it agrees with EPSG:6933 to 1 part in a million. For a shape of the size of a tehsil it should be summed over pixels.

What this means for odd shapes:

- **Several parts**: all count, by their area. The centre can lie between them. **CHOICE**: *code*: the same. The alternative is the largest part.
- **The centre can lie outside the shape**, for a curved shape too. This is so for 134 of the 2,676 water bodies in Chintamani, and for none of its 114 watersheds. **CHOICE**: *code*: the same. The alternative is the point of the shape that is nearest to it.
- **A ring that crosses itself**: the formula is applied as it is. The two sides of a figure of eight then count against each other. The rule does not look for this. *Code*: the same formula for UTM and degrees; Earth Engine is not known. One of the 2,676 published water bodies crosses itself.
- **No area** (`A ≤ 0`): a line, a point, a figure of eight with equal sides, holes as large as the part, or no part at all. There is no centre and no area, and the outline is refused. *Code*: gives the middle of the line, or an empty point.

For a watershed the answer is the centre: longitude and latitude.

## 5. The area that sets the zone

A water body from section 3 uses its own area. A body from a layer has an outline and may have a stored area in hectares, as text or number (`area_ored`).

1. The stored area is read as a decimal number, with spaces around it allowed, also as `1e-3`. It is multiplied by 10^8 and taken to the nearest whole number of square centimetres.
2. If that number is above 0, it is the area.
3. Otherwise, and when there is no stored area or it is not a number (`N/A`, empty, `1,2`, `nan`, `inf`), it is the area of the outline by section 4.

An area above 10^15 or below 1 is refused.

**CHOICE, a stored area that does not belong to the shape.** *Code*: as above. In Chintamani 21 bodies have a stored area more than 10% above that of the shape, up to 5.8 times, because the shape was cut at the border of the tehsil. Their zone has the size for the whole body and the centre of the piece ([#99](https://github.com/fplaunchpad/core-stack-backend/issues/99)). `prefer` = `stored` is the code. `prefer` = `shape` always takes step 3.

## 6. Radius of the zone

**The function.** For an area of `A` hectares, over the real numbers, with `ln` the natural logarithm and `exp` its inverse:

- `s(A) = 1 / (1 + exp(-50 (A - 0.2)))`
- `small(A) = 126.84 · ln(A + 0.05) + 383.57`
- `large(A) = 140 · ln(A + 0.05) + 500`
- `f(A) = (1 - s(A)) · small(A) + s(A) · large(A)`, in metres.

The constants are exact decimals. `A` is the whole number of square centimetres divided by 10^8. `s` is a weight that goes from 0 to 1 around 0.2 ha: it is 0.0067 at 0.1 ha and 0.9933 at 0.3 ha.

**The radius `R`, in millimetres.** `round` is the argument:

- `none`: the nearest whole number to `1000 · f(A)`;
- `second`: the nearest whole number to `1000 · ((1 - s(A)) · small(A) + m)`, where `m` is the nearest whole number to `s(A) · large(A)`;
- `whole`: 1000 times the nearest whole number to `f(A)`.

**CHOICE.** *Code*: `second`. It rounds only the second term to whole metres. Recommended: `none`, or `whole` if whole metres are wanted. With `second` a larger body can get a smaller zone, see below. `second` and `whole` are each at most about half a metre from `none`.

**How close a program has to come.** `f(A)` is not a fraction, so a program works with bounds. It has to find bounds for each number that it rounds which are at most 10^-6 mm apart, and give

- `R`, and
- `sure`: true when the bounds round to one number, for `R` and also for `m`. Then `R` is exactly the number defined above. When it is false, `R` is one of the two numbers on either side.

We know of no area where `sure` has to be false. With 60 digits all areas that we tried are decided. Two programs that both say `sure` have to agree exactly. The same holds for `kx`, `ky` and the area of the zone. The code works with 64-bit numbers. For 20,000 areas from 10^-8 to 10^7 ha it is within 10^-12 m of the function.

**Does it behave?** Computed, and by the formula:

- `f` grows with `A` everywhere from 0, since `small` and `large` grow and `large - small = 13.16 · ln(A + 0.05) + 116.43` is above 77. So with `none` and `whole` a larger body never has a smaller zone.
- With `second` it can. The curve falls between its jumps, for areas from about 0.149 to about 0.578 ha, by up to 0.58 m. In Chintamani 463 of 2,676 bodies have a zone smaller than that of some smaller body, by up to 0.51 m.
- At 0 it is not 0 but 3.59 m, and it is steep there: one more square metre adds 0.25 m. Around 0.2 ha a second steep part adds up to 0.18 m for each square metre, so one pixel of 10 m more or less moves the radius by about 17 m. The radius goes from 144 m to 352 m between 0.1 and 0.3 ha.
- `f` is above 0 for every area. So the test "radius above 0" of the code never leaves a body out.
- It has no upper limit, but grows very slowly: 1,145 m at 100 ha, 1,467 m at 1,000 ha, 1,789 m at 10,000 ha. **From 614.9 ha the zone has less area than the body itself.** The circle of 1,000 ha of water has 676 ha. It cannot reach the fields around a reservoir of that size.

So the function is sensible from about one pixel to a few hundred hectares. **CHOICE, large bodies**: *code*: no limit. The rule gives the zone as the function has it, and says in `beyond` when it is smaller than the body: true exactly when `π R² / 100 < area`, with the area in cm². What the team wants for such bodies, such as a band around the shore, is an open question. The largest body in Chintamani has 103 ha.

## 7. The zone

- **Zone**: all points `p` whose squared distance from the centre, by section 2 with `kx` and `ky` at the rounded centre, is at most `R²`. The circle itself belongs to it.
- **Area of the zone**: the nearest whole number to `π R² / 10^8`, in hundredths of a hectare. A half cannot happen. *Code*: the same from the radius before it is rounded to millimetres; 22 of 2,676 bodies differ by 0.01 ha.

The zone is a full circle, whatever the shape of the body. It includes the water itself. It is not cut at the border of the tehsil, and zones may overlap. *Code*: the same, drawn with 64 corners on the circle, so the drawn shape has up to 0.9% less area than the number that goes with it.

## 8. Years of a window

**Input**: a first and a last date, both included. A year `Y` runs from 1 July `Y` to 30 June `Y + 1`. In place of the first date the year `Y1` can be given, which means 1 July `Y1`, and in place of the last date the year `Y2`, which means 30 June `Y2 + 1`. If a date and a year are given for the same end, the date counts. **CHOICE**: *code*: this, without a message. The alternative is to refuse when they disagree.

A date belongs to the year of its calendar year when its month is 7 or later, and to the one before otherwise. The answer is the first and the last year, and every year between them.

`part`, for a year that the window has only a part of:

- `accept`: it counts as a full year. *Code*: this. A window of one day gives one year;
- `whole`: only years that lie completely in the window. If there is none, the window is refused;
- `refuse`: a window that does not begin on 1 July and end on 30 June is refused.

**CHOICE.** Recommended: `whole`. A map of land cover is for a full year, so a window of a day would show a year's crops.

Dates are of the Gregorian calendar, years 1 to 9999. 29 February in a year without one is refused, and so is a first date after the last, or an end without a date and without a year.

## 9. What is refused

A refusal says which of these it is, and gives no figures.

- The whole run: no map; maps, inside and areas that do not fit together; `dx` or `dy` not above 0; a grid that is not within the ranges of section 1; an area of a pixel that is not from 1 to 2 · 10^9; `least` below 1; a window as in section 8.
- One outline: no area, fewer than 3 corners in a ring, a corner out of range, more than 2 degrees across; an area out of range. The other outlines are not affected. *Code*: a body without a shape is left out; if the layer has no other body, or a stored area is `inf`, the run stops with an error.

## 10. Examples

Computed by a program from this text. Grid: `x0` = 78, `y0` = 13.5, `dx` = `dy` = 0.0001. The rows have pixels of 1,200,000, 1,200,001 and 1,200,002 cm².

| | Input | Result |
|---|---|---|
| 1 | one year, rows `2 6 6 8`, `6 3 6 6`, `6 6 6 4`, all inside, `join` 8, `least` 1 | body 0: pixels (0,0) and (1,1), 2,400,001 cm², centre 78.0001, 13.4999. Body 1: pixel (2,3), 1,200,002 cm², centre 78.00035, 13.49975 |
| 2 | the same, `join` 4 | three bodies of one pixel, in the order (0,0), (1,1), (2,3) |
| 3 | the same, `join` 8, `least` 2 | body 0 only |
| 4 | three years of one row: `2 6 6 6`, `6 6 6 6`, `6 6 6 4`, years `all` | two bodies, columns 0 and 3 |
| 5 | the same, `but_last` | one body, column 0 |
| 6 | two years: `2 2`, `0 6`, `ignore` | one body of 2 pixels, 2,400,000 cm² |
| 7 | the same, `strict` | one body, column 1 |
| 8 | `2 2 2`, the middle pixel outside the area | two bodies, columns 0 and 2 |
| 9 | `1 5 6 13` | no body, accepted |

Outlines. `Q` is the ring (78, 13), (78.002, 13), (78.002, 13.001), (78, 13.001).

| | Outline | Centre | Area, cm² |
|---|---|---|---|
| 10 | `Q`, in either direction | 78.001, 13.0005 | 240,033,954 |
| 11 | `Q` with the hole from (78.0002, 13.0002) to (78.0006, 13.0006) | 78.001052174, 13.000508696 | 220,831,230 |
| 12 | `Q` and a second part from (78.004, 13) to (78.005, 13.001) | 78.002166667, 13.0005, which is in neither part | 360,050,931 |
| 13 | triangle (78, 13), (78.001, 13), (78, 13.001) | 78.000333333, 13.000333333 | 60,008,528 |
| 14 | (78, 13), (78.001, 13), (78.002, 13) | refused, no area | |
| 15 | (78, 13), (78.001, 13.001), (78.001, 13), (78, 13.001), a figure of eight | refused, no area | |
| 16 | (78, 13), (78.002, 13.001), (78.002, 13), (78, 13.0005) | 78.002, 13.0005: crosses itself, taken as it is | 60,008,489 |

Stored areas: 17. `0.5222651771` gives 52,226,518. 18. `0.000000005` gives 1, and `0.000000004` gives 0, so the shape counts. 19. `N/A`, empty, `0`, `-1`: the shape counts.

Radius in mm, and area of the zone in hundredths of a hectare:

| | Area, cm² | Hectares | `none` | `second` | `whole` | `beyond`, for `none` |
|---|---|---|---|---|---|---|
| 20 | 1 | 10^-8 | 3,595; 0 | 3,591; 0 | 4,000; 1 | no |
| 21 | 970,000 | 0.0097 | 26,087; 21 | 26,079; 21 | 26,000; 21 | no |
| 22 | 10,000,000 | 0.1 | 143,551; 647 | 143,983; 651 | 144,000; 651 | no |
| 23 | 19,317,544 | 0.19317544 | 244,868; 1884 | 245,365; 1891 | 245,000; 1886 | no |
| 24 | 19,340,929 | 0.19340929 | 245,273; 1890 | 244,856; 1884 | 245,000; 1886 | no |
| 25 | 20,000,000 | 0.2 | 256,826; 2072 | 256,866; 2073 | 257,000; 2075 | no |
| 26 | 100,000,000 | 1 | 506,831; 8070 | 507,000; 8075 | 507,000; 8075 | no |
| 27 | 5,000,000,000 | 50 | 1,047,823; 34493 | 1,048,000; 34504 | 1,048,000; 34504 | no |
| 28 | 61,400,000,000 | 614 | 1,398,811; 61471 | 1,399,000; 61487 | 1,399,000; 61487 | no |
| 29 | 61,500,000,000 | 615 | 1,399,038; 61491 | 1,399,000; 61487 | 1,399,000; 61487 | yes |
| 30 | 10^15 | 10^7 | 2,756,533; 238713 | 2,757,000; 238794 | 2,757,000; 238794 | yes |

23 and 24 are two sizes that occur in Chintamani: with `second` the larger one has the smaller zone.

31. Centre 78.001, 13.0005, so `kx` = 108,484,539 and `ky` = 110,630,490. The point (78.001, 13.0015) is 110,630.49 mm away. It is outside the zone with `R` = 110,630, and inside with 110,631. The point (78.001, 14.0005) is exactly 110,630,490 mm away: inside with that `R`, and outside with one less.

Windows:

| | Dates | `accept` | `whole` | `refuse` |
|---|---|---|---|---|
| 32 | 2017-07-01 to 2018-06-30 | 2017 to 2017 | 2017 to 2017 | 2017 to 2017 |
| 33 | 2018-06-30 to 2018-07-01 | 2017 to 2018 | refused | refused |
| 34 | 2017-07-01 to 2017-07-01 | 2017 to 2017 | refused | refused |
| 35 | 2017-08-01 to 2020-06-29 | 2017 to 2019 | 2018 to 2018 | refused |
| 36 | 2018-07-01 to 2018-06-30 | refused | refused | refused |

## 11. Points that were left open

Found by the author of the second program, and settled on 28 December 2026. They are part of the rule.

1. **A ring with `A` = 0** adds nothing to the outline: its `X` and `Y` count as 0 too. So the direction of a ring never matters.
2. **A centre out of range.** An outline whose centre is not within -180 to 180 and -60 to 60 is refused, as "a corner out of range". It can happen when the sides of a figure of eight nearly cancel.
3. **A body from maps** that is wider or higher than 2 degrees, from the outer edge of its first pixel to that of its last, or has more than 10^15 cm², is refused. The other bodies keep their numbers, and so does it.
4. **A stored area** is the exact decimal of its text: an optional sign, digits with at most one point and at least one digit, and optionally `e` or `E` with an optional sign and digits. Spaces before and after are allowed. Everything else is not a number, and so is a text of more than 40 characters. `0.123456785` gives 12,345,679. A program that reads a 64-bit number takes its shortest decimal text.
5. **A stored area above 0** is used also if the area of the outline is out of its range. The outline still needs `A` above 0 and a centre.
6. **A year that is given beside a date** for the same end is not looked at, whatever it is.
7. **A map** has at least one row and one column, and at most 50,000 of each.
8. **The 40 characters** of a stored area count the spaces around it.
9. **A part without a ring** adds nothing.
10. **A watershed** gets its centre also if its area is out of range. The range of areas is for bodies and their zones.
