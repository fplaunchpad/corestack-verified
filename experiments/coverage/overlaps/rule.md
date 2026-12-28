# The area that two shapes share, and what is made of it: the rule in words

From outlines of watersheds, farms or tehsils and a layer of polygons or pixels: the area that they share, exactly. Then the largest, a share, or a mean weighted by it: specific yield, aquifer class, stage of groundwater extraction, agroecological zone, mean of a farm, cropping intensity of a farm, and the villages of a watershed.

The rule follows CoRE Stack at revision d5cdc25d. A line with **CHOICE** is a decision that the team should confirm. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does. [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong.

## 1. Numbers

| Quantity | Unit and range |
|---|---|
| Position | degrees on WGS 84, longitude `x` east, `y` north, exact. `x` from -180 to 180, `y` from -60 to 60 |
| Area in the results | whole square centimetres |
| Share, yield in the results | whole millionths of 1 |
| Yield of an aquifer | whole ten-thousandths, 0 to 10,000, or not known. `Upto 1.5%` is 150 |
| Mean of a farm, cropping intensity | whole ten-thousandths of the unit of the raster, or of 1 |
| Key of a polygon | a whole number from 1 to 10^9, or 0 for none |

**Exact.** A number in a file is the fraction that its decimal text stands for. A number stored in 64 or 32 bits is that of its shortest decimal text that gives it back. So all positions are fractions. Sums, products, quotients and crossings of lines are fractions too, and none of them is rounded.

**Rounding** happens once, when a result is given out. **Nearest** is the nearest whole number, and a half goes up: `floor(v + 1/2)`. Every decision (does it meet, which is larger, is it enough) is made on the exact fractions, never on rounded numbers.

## 2. Shapes as sets of points

A **ring** is a list of corners. The last is joined to the first. Edges are straight lines in the plane of degrees with axes `x` and `y`. A **part** is a list of rings, the first its outer one, the others its holes. A **shape** is a list of parts.

- A point that is on no edge is **in a ring** when a ray from it to the east crosses an odd number of edges. A ray through a corner is avoided by one that points slightly further north, which gives the same answer.
- It is **in a part** when it is in an odd number of the part's rings.
- It is **in a shape** when it is in at least one part.

This is the definition of [`native/outline`](../../../native/outline/README.md). Points on an edge have no area together, so the areas below do not depend on where they are counted.

What follows for odd shapes. None of them is refused:

| Shape | Result |
|---|---|
| Direction, first corner, a first corner repeated at the end | no influence |
| Ring that crosses itself | both halves of a figure of eight are in; a place that the ring goes round twice is out |
| Parts that overlap | the place counts once |
| Hole that sticks out of its part, or is run twice | by the same words: in an odd number of rings |
| Line, point, fewer than 3 corners, no part | holds no point, has no area |

**CHOICE, rings that cross themselves.** *Code*: the local pipelines repair with `buffer(0)`, which drops one half of a figure of eight without a message ([faults.md](faults.md), 1). The others stop with an error, or as we understand it repair on Earth Engine. The alternative is to refuse such a shape. In Chintamani none of the 114 watersheds and 443 village shapes crosses itself.

## 3. The area

The **area** of a set of points is its area on the ground, taken in strips of latitude.

- Strip `j` holds the latitudes from `j/100` to `(j+1)/100` degree, for each whole number `j`, also below 0. A strip is about 1.1 km high. The strips are the same for all data.
- `K_j` is the area on the WGS 84 ellipsoid of the cell of strip `j` that is 1/1000 degree wide, to the nearest whole cm².
- The area of a set `S` is the sum over all strips of `100,000 · K_j ·` (area of the part of `S` in strip `j`, in square degrees). The area in square degrees is the plain one of plane geometry.

`K_j` = nearest of `10^4 · (π/180000) · a² (1 - e²) · (z(sin n) - z(sin s))`, with `s` and `n` the lower and upper latitude of the strip, `a = 6378137` m, `f = 1/298.257223563`, `e² = f(2 - f)`, `z(t) = (t / (1 - e²t²) + artanh(e t) / e) / 2`. It is the area of a pixel in [`native/ground`](../../../native/ground/README.md).

| Strip | from | `K_j`, cm² |
|---|---|---|
| 0 and -1 | 0 and -0.01 | 1,230,907,202 |
| 1300 | 13 | 1,200,148,557 |
| 1349 | 13.49 | 1,197,795,383 |
| 1350 | 13.5 | 1,197,746,466 |
| 2860 | 28.6 | 1,083,988,314 |
| 3699 | 36.99 | 987,894,388 |
| 5999 | 59.99 | 621,773,913 |

This says what the area is, not how a program finds it. Any way to cut the shapes gives the same number. Three facts follow, and the rest leans on them:

1. The areas of sets without a common point add up exactly.
2. A set inside another never has more area, also after rounding.
3. The area is a fraction. For shapes with positions that are fractions there is always one exact answer.

**The shared area** of `A` and `B` is the area of the points that are in both.

- A border or a corner that two shapes share has no area. **Two shapes meet when their shared area is above 0**, and not when they only touch.
- Rounding positions first is not allowed: it can turn a common border into an overlap.

**CHOICE, the surface** (`surface`). `steps`: as above, recommended. `degrees`: every `K_j` is replaced by the same number, so only shares have a meaning. *Code*: the plane of EPSG:6933 for aquifers and extraction; degrees for zones, farms and villages; the ground with a margin of 1 or 10 m on Earth Engine.

### How far this is from the ellipsoid

The true area here is that of the same points, with edges straight in degrees, on the ellipsoid.

| | `steps` | `degrees` | EPSG:6933 |
|---|---|---|---|
| A place, largest relative error at 13.5° | 2.0 · 10^-5 | 2.7 · 10^-4 in a region 0.13° high, 1.0 · 10^-3 in 0.5°, 4.5 · 10^-3 in 2° | |
| The same at 37° | 6.5 · 10^-5 | 8.4 · 10^-4, 3.3 · 10^-3, 1.4 · 10^-2 | |
| Chintamani, area of a watershed, relative | 2.3 · 10^-6 | | 5.3 · 10^-13 |
| Chintamani, share of a watershed in a village shape | 1.1 · 10^-6 | 2.0 · 10^-5 | 3.0 · 10^-7 |
| Random pairs of 50 m to 6 km, share, 8° to 37° | 1.7 · 10^-5 | | |

A whole strip has its true area, to the rounding of `K_j`. Inside a strip the error is at most `tan(latitude)` times half its height as an angle, about 8.7 · 10^-5 · tan. EPSG:6933 is closer, but it moves every corner to a number that is not a fraction. `steps` is exact for fractions and close enough: the published shares have two decimals of a percent.

**Which line an edge is** matters more than the surface, for long edges only. The middle of a slanted edge at 28.6° is off the geodesic by 0.03 m for an edge of 0.01° (about 1 km), 2.6 m for 0.1° and 264 m for 1°. From the straight line in EPSG:6933 it is 0.01, 0.9 and 93 m. The corners of Chintamani are close together: the areas of the watersheds with geodesic edges are within 2.3 · 10^-6 of those of this rule. **CHOICE**: a zone or district with edges of more than 0.1° should say in which projection its lines are straight.

## 4. How exact a result has to be

The results are the exact fractions, rounded once. Two programs have to agree in every digit.

A program that works with rounded numbers has to know bounds of each number, and may answer only if both bounds give the same rounded result and the same decision. Otherwise it has to work out that case exactly. Only `K_j` is not a fraction: a program has to show that its bounds round to one number.

A comparison with CoRE Stack may allow 2 units of the last place for a share, and for other results half a unit plus what the surface makes. A different largest key is a difference only if the two areas differ by more than the surface can explain. For the size of the usual errors: Shapely in degrees is within 1.8 · 10^-13 of the exact share on all 1,130 pairs of Chintamani.

## 5. A shape and a layer

**Input.** A shape `W` and a layer, a list of polygons, each with a key. Several polygons may have the same key. `W` can be a watershed, a farm, or all watersheds of a tehsil as one shape with many parts; places in two of them count once.

- The **region of a key** is the set of all points in at least one polygon with that key. A polygon with key 0 belongs to no region.
- `A` = area of `W`. If it is 0, `W` is refused.
- `I(k)` = shared area of `W` and the region of `k`. The keys with `I(k)` above 0 are those that `W` meets.
- `C` = area of the points of `W` that are in at least one region. `A - C` is **open**: gaps in the layer, places outside it and polygons without a key.
- `D` = sum of all `I(k)` minus `C`, the **double** area. It is above 0 exactly when regions overlap inside `W`.

**Results**: `A`; for each key that is met, in growing order, `I(k)` and the share `I(k) / A`; the shares `(A - C) / A` and `D / A`.

So for a layer that overlaps itself the shares can add up to more than 1, and `D` says by how much. No share is above 1. Shares are rounded one by one, so rounded shares need not add up to exactly 1,000,000.

**CHOICE, places in two regions.** The rule counts such a place in both and reports `D`. *Code*: the same, without the report. The alternative is to divide it. In Chintamani 9 watersheds have places in two village shapes, as villages 621738 and 621739 have the same outline.

**CHOICE, the area of the shape.** Shares are divided by `A`, the area of the shape itself. *Code*: the same, except that the local extraction stage and the overlaps in ha of the villages use the stored `area_in_ha`. In Chintamani that number is 0.38% above the area on the ellipsoid in all 114 watersheds ([faults.md](faults.md), 2).

**Slivers.** Every shared area above 0 counts here. In Chintamani 85 of 1,130 are below 1/1000 of the watershed and 2 are below 1 m². Rules that must not depend on them have a limit of their own.

## 6. The largest, and the list

**In order**: the keys that `W` meets, the larger `I(k)` first, and of two with the same exact area the lower key.

**The largest** is the first of them. Results: its key, its share, `tie` (another key has exactly the same area), and `enough` (its share is at least the argument `enough`). If `W` meets no key there is no largest. That is an answer and not a refusal.

- **CHOICE, ties.** *Code*: `sort_values` with rounded areas. Equal halves are decided by the last digit of a 64-bit number, and exact ties among 17 or more rows by the sorting method. The rule gives the lower key and says that there was a tie.
- **CHOICE, a zone that covers little.** *Code*: no limit, so `enough` = 0: a zone over 1% of a watershed gives its class to the whole. Recommended: 1/2 for a class that goes into a report, with "not known" when it is not reached. In Chintamani 104 of 114 watersheds have no village shape with half of them, so for a fine layer 1/2 is too much.

**The list**, with an argument `least`: the keys in order whose share is at least `least`. Exactly `least` is in.

## 7. Specific yield of a watershed

**Input**: `W`, and aquifer polygons with a yield `y` or none. Each polygon is a key of its own, by its position from 1. Polygons without a yield are left out before anything is measured. A yield of 0 is known.

- **Over the whole watershed**: `Σ I(k) y(k) / A`. What has no yield counts as 0. If nothing is known, the result is 0.
- **Known share**: `C / A`.
- **Over the known part**: `Σ I(k) y(k) / Σ I(k)`, if the known share is at least `known` and above 0. Otherwise it is not known. *Code*: `known` = 1/2, and exactly 1/2 is enough.
- `D / A`, as in section 5.

**CHOICE, which one.** Recommended for well depth: over the known part. *Code*: the local well depth uses it, Earth Engine and the aquifer layer use the whole ([#272](https://github.com/fplaunchpad/core-stack-backend/issues/272)). The first figure is the second one times the known share, if no polygons overlap.

**CHOICE, known share with polygons that overlap.** *Code*: the sum of the shares, cut at 1, so the same 40% twice gives 80%, and well depth is given. The rule measures the place once: 40%, not known.

The step from text to number, such as `8 - 18%` to 0.18, is another entry ([#898](https://github.com/fplaunchpad/core-stack-backend/issues/898)). A text that is not in the table must not become "no yield".

## 8. Rocks and the aquifer class

**Input**: `W`, and aquifer polygons with a rock as key; 0 is a blank name. `alluvium` is the key of alluvium. Every name in the source has a key, also those not in the list of 14.

- **Share of each rock**: by section 5. Polygons of the same rock count together, and a place once.
- **None**: the open share, `(A - C) / A`. *Code*, Earth Engine: 1 minus the sum, at least 0. Local: only polygons with a blank name, so land without a map is not reported ([#383](https://github.com/fplaunchpad/core-stack-backend/issues/383)).
- **Double**: the share `D / A` by section 5, of places that two rocks have both.
- **Dominant**, `by`: `rock`: the largest by section 6. `polygon`: the rock of the largest single polygon that has a rock. **CHOICE**: *code*: `polygon` ([#400](https://github.com/fplaunchpad/core-stack-backend/issues/400)). Recommended: `rock`.
- **Class**: `Alluvium` if the dominant rock is alluvium, `Hard-Rock` if it is another, `No Data` if there is none.

**CHOICE, rock without a yield.** *Code*: left out here too (#383). The rule uses every polygon. To get the code, give only polygons with a yield.

**CHOICE, more open than rock.** With 80% open and 20% alluvium the class is `Alluvium`. *Code*: the same where the map has nothing, but `Hard-Rock` if the 80% is a polygon with a yield and a blank name. The open share stands beside it. The alternative is `No Data` when the open share is the largest.

## 9. Stage of groundwater extraction

Each assessment polygon is a key by its position. The watershed takes the attributes of the largest by section 6, with its shared area and its share. No largest, or not `enough`: class `No Data`, and the attributes are not known. **CHOICE**: *code*: `enough` = 0, and writes -9999 for the numbers. If the largest polygon itself has no class, the class is `No Data` too, and the area and share are given.

**CHOICE, one block in several polygons.** *Code*: each polygon alone. If the source has a number of the block, that should be the key. We have not seen the source.

## 10. Agroecological zones

The key is the code of the zone. All polygons with one code are one region.

- **Zones of a tehsil** (`aez-zone-overlap-selection`): the list of section 6 with `least` = 1/1000. It may be empty: "in no zone". *Code*: an error then.
- **Zone of a study area** (`agroecological-zone-choice`): the largest, with `enough` = 0. None: "in no zone".

**CHOICE, one code in several polygons.** *Code*: compares single polygons in both. With zone 4 on 30% and 30%, and zone 13 on 40%, it takes 13, and the list is 13, 4, 4. The rule takes 4, and 4, 13.

*Code* also closes gaps of up to about 2 m between watersheds before it measures the tehsil. In Chintamani this adds 10^-8 of the area. The rule does not do it.

## 11. Mean of a raster over a farm

**Input**: a farm `W`, a grid and a value for each pixel, exact or missing. The grid has its north-west corner at (`x0`, `y0`), pixels of `dx` by `dy`, both above 0, and at least one row and column. The pixel in row `r` and column `c`, both from 0, is the rectangle from `x0 + c dx` to `x0 + (c+1) dx`, and from `y0 - (r+1) dy` to `y0 - r dy`. These borders are exact, so neighbours share them.

- A pixel **counts** when it has a value of at least 0 and shares an area above 0 with the farm.
- **Known share**: the shared area of all pixels that count, over `A`. `A` is the area of the whole farm, also of the part outside the grid.
- **Mean**: `Σ I(p) v(p) / Σ I(p)` over the pixels that count, if there is one and the known share is at least `enough`. Otherwise it is not known.

Each band by itself. Negative values are missing, 0 is a value. *Code*: the same. **CHOICE**, `enough`: *code*: 0, and no known share is given. A farm that lies in a pixel without data and 1 mm in the next one gets the value of the next one. Recommended: 1/2, as for the yield.

## 12. Cropping intensity of a farm

**Input**: a farm, a grid, and one land cover map for each year, all on that grid. A code from 1 to 13 is known, every other number is missing. `times` is 1 for the codes 8 and 9, 2 for 10, 3 for 11, and 0 for all others.

For a year `t`:

- **Known share**: shared area of the pixels with a known code in year `t`, over `A`.
- Pixels used, `gap`: `known`: those with a known code in year `t`. `zero`: all.
- `E` = shared area of the pixels used that have a code from 8 to 11 in **any** of the maps.
- **Intensity**: `Σ I(p) · times(code of p in year t) / E`, or 0 if `E` is 0. It is from 0 to 3.
- If the known share is 0 or below `enough`, intensity and `E` are not known.

**CHOICE, a year without data at a pixel.** *Code*: `zero`, and 0 for a farm without any data or outside the grid. A cloud then looks like fallow. Recommended: `known`.

**CHOICE, the maps used.** `E` depends on them, so all years that stand side by side need the same maps. *Code*: from 2017 to the last year asked. If years are added one at a time, each has its own `E` ([faults.md](faults.md), 3). `E / A` is given out, so that it can be seen.

A year without a map is not given. *Code*: this and all later years are empty, or the run stops.

## 13. Villages of a watershed

The key is the number of the village; 0 is not a village. Section 5 gives the villages that a watershed meets, with area and share. For [`native/villages`](../../../native/villages/README.md) the areas go to the nearest whole m², and pairs with 0 m² are left out. The double share `D / A` of section 5 is a result too, of all regions, also those with 0 m². Watersheds and villages have to be measured with the same rule. Then fact 2 of section 3 gives what that program asks for: no overlap is larger than its watershed or its village.

*Code*: area in ha = share in degrees times the stored area, two decimals, and only the last polygon of a village ([#585](https://github.com/fplaunchpad/core-stack-backend/issues/585)).

## 14. What is refused

A refusal says which of these it is, and gives no figures.

- One shape `W`: no area; a corner out of range. The other shapes are not affected.
- The whole run: a layer with a corner that is not a number, or not within -180 to 180 and -90 to 90; a key or yield out of range; `dx` or `dy` not above 0, or no pixel; maps on different grids; a grid that reaches beyond the ranges of section 1; no map; `least`, `enough` or `known` not from 0 to 1.

Not refused: an empty layer (all is open), polygons without area (they meet nothing), polygons outside `W`. Not handled: shapes across the 180° meridian. They have to be cut there first.

## 15. Examples

Computed by [examples.py](runs/examples.py) from this text. `W` is the rectangle from 78 to 78.01 and from 13.001 to 13.009, in strip 1300. `[a, b]` is the part of its height from `a` to `b` of its width, so `[0, 1/2]` is the west half. Areas in cm², shares in millionths.

| | Layer | Result |
|---|---|---|
| 1 | `W` itself | area 0.01 · 0.008 · 100,000 · 1,200,148,557 = 9,601,188,456, share 1,000,000 |
| 2 | `[0, 1/2]` | 4,800,594,228, share 500,000 |
| 3 | `[1, 2]`, shares a border | does not meet |
| 4 | (78.01, 13.009) to (78.02, 13.02), shares a corner | does not meet |
| 5 | `W` with the hole `[1/4, 3/4]` | share 500,000 |
| 6 | a large square with a hole around `W` | does not meet |
| 7 | one shape with parts `[0, 1/2]` and `[1/4, 3/4]` | 7,200,891,342, share 750,000 |
| 8 | figure of eight (78, 13.001), (78.01, 13.009), (78.01, 13.001), (78, 13.009) | share 500,000: both triangles |
| 9 | the ring of `[0, 1/2]` run twice | does not meet |
| 10 | triangle below the diagonal of `W` | share 500,000 |
| 11 | a line of two corners | does not meet |
| 12 | `W` = triangle (78, 13.001), (78.01, 13.001), (78.005, 13.009), layer = the same upside down | shared exactly 1/2: 2,400,297,114 of 4,800,594,228 |
| 13 | `W` from 12.995 to 13.005, layer = its halves south and north of 13 | 6,000,978,435 and 6,000,742,785 of 12,001,721,220; shares 500,010 and 499,990. With `degrees` both 500,000 |
| 14 | 1 = `[0, 0.5]`, 2 = `[0.5, 0.9]` | 500,000 and 400,000, open 100,000 |
| 15 | 1 = `[0, 0.6]`, 2 = `[0.4, 1]` | 600,000 each, open 0, double 200,000 |
| 16 | 7 = `[0, 0.3]` and `[0.7, 1]`, 3 = `[0.4, 0.6]` | 3: 200,000, 7: 600,000, open 200,000. Largest: 7 |
| 17 | 9 = `[0, 1/2]`, 4 = `[1/2, 1]` | largest: 4, `tie` |
| 18 | 4 = `[0, 0.4999999999]`, 9 = the rest | largest: 9, share 500,000, no tie |
| 19 | 5 = `[0.97, 2]` | largest: 5, share 30,000. With `enough` = 1/2: not enough |
| 20 | 5 = `[1, 2]` | no largest |
| 21 | 4 = `[0, 0.9984]`, 6 = `[0.9984, 0.9994]`, 2 = the rest | list with `least` 1/1000: 4, 6. With 0: 4, 6, 2 |

Yield, with `known` = 1/2:

| | Polygons, yield | Whole | Known share | Known part |
|---|---|---|---|---|
| 22 | `[0, 0.6]` 300, rest 200 | 26,000 | 1,000,000 | 26,000 |
| 23 | `[0, 0.6]` 300, rest none | 18,000 | 600,000 | 30,000 |
| 24 | `[0, 1/2]` 300 | 15,000 | 500,000 | 30,000 |
| 25 | `[0, 0.4999999]` 300, rest none | 15,000 | 500,000 (rounded) | not known |
| 26 | all none | 0 | 0 | not known |
| 27 | `[0, 0.4]` 300 and again 100 | 16,000 | 400,000, double 400,000 | not known |
| 28 | `[0, 1/2]` 0, rest 100 | 5,000 | 1,000,000 | 5,000 |

Rocks, 2 = basalt, 14 = alluvium:

| | Polygons | Shares | Class |
|---|---|---|---|
| 29 | 2 `[0, 0.3]`, 2 `[0.3, 0.6]`, 14 the rest | 2: 600,000, 14: 400,000, none 0 | `rock`: Hard-Rock. `polygon`: Alluvium |
| 30 | 0 `[0, 0.7]`, 14 `[0.7, 0.9]` | 14: 200,000, none 800,000 | Alluvium |
| 31 | 0 everywhere | none 1,000,000 | No Data |
| 32 | 2 `[0, 0.6]` twice, 14 the rest | 2: 600,000, 14: 400,000, none 0 | Hard-Rock |

Pixels. Grid: `x0` = 78, `y0` = 13.003, `dx` = `dy` = 0.001, 2 rows, 3 columns. The farm goes from (78.0005, 13.0015) to (78.0025, 13.0025). It shares 1/8, 1/4, 1/8 of its area with the pixels of each row. `P` is the farm that is exactly the middle pixel of row 0.

| | Values, row 0 / row 1 | Farm | Known share | Mean |
|---|---|---|---|---|
| 33 | `2 3 4` / `5 6 7` | farm | 1,000,000 | 45,000 |
| 34 | `2 - 4` / `-1 6 7` | farm | 625,000 | 50,000 |
| 35 | as 33 | `P` | 1,000,000 | 30,000 |
| 36 | as 34 | `P` | 0 | not known |
| 37 | as 33 | (78.002, 13.002) to (78.006, 13.003) | 250,000 | 40,000. With `enough` 1/2: not known |
| 38 | all 0 | farm | 1,000,000 | 0 |

Intensity of the farm, `enough` = 0:

| | Maps | Year | Known share | `E / A` | Intensity |
|---|---|---|---|---|---|
| 39 | `8 10 6`/`6 6 6`, `6 11 6`/`9 6 6`, `6 6 6`/`6 0 0` | 1st | 1,000,000 | 500,000 | 12,500 |
| 40 | the same | 2nd | 1,000,000 | 500,000 | 17,500 |
| 41 | the same | 3rd | 625,000 | 500,000 | 0 |
| 42 | only the first map | 1st | 1,000,000 | 375,000 | 16,667 |
| 43 | `8 8 8`/`8 8 8`, `8 0 0`/`8 0 0`, `known` | 2nd | 250,000 | 250,000 | 10,000 |
| 44 | the same, `zero` | 2nd | 250,000 | 1,000,000 | 2,500 |
| 45 | all 6 | 1st | 1,000,000 | 0 | 0 |
| 46 | all 0, `known` or `zero` | 1st | 0 | not known | not known |
| 47 | all 11 | 1st | 1,000,000 | 1,000,000 | 30,000 |

## 16. Points that are easy to leave open

1. **A latitude that is a whole multiple of 1/100** belongs to the strip north of it. It is a line, so it has no area.
2. **A corner that is repeated**, or an edge that goes out and back, changes nothing: an edge that is crossed twice does not change odd and even.
3. **A key whose polygons all miss `W`** is not in the results, not even with 0.
4. **Area that rounds to 0 cm²** but is above 0: the key is met and is given with area 0.
5. **Only `W` is limited to 60° north and south.** Strips are needed only where `W` is.
6. **Two farms or watersheds with the same outline** are worked out each by itself and get the same results.
7. **`enough` and `known` with 0 area**: a share of 0 is at least 0, but without an area to divide by there is still no mean, and without a key no largest.
8. **Shares are fractions of the exact areas**, not of the rounded ones that stand beside them.

## 17. Settled readings

Questions that came up when a second program was written from these words ([reference](../../../reference/overlaps/README.md)).

1. **Class of the aquifer (section 8)**: no limit. A rock on 1% of the watershed gives the class. The share of the dominant rock and the open share stand beside it, so a report can set its own limit.
2. **All watersheds of a tehsil are one shape.** A corner out of range in one of them refuses this shape. A watershed without area adds nothing.
3. **`by` = `polygon`**: each polygon is a key by its position, so of two with the same area the lower position comes first, and `tie` is true also when both have the same rock.
4. **Section 9, not `enough`**: neither the attributes nor the area and share are given. A class that is only blanks is no class.
5. **`degrees`**: only shares are given, no areas.
6. **A corner of `W` that is not a number** is a corner out of range. **A value of a raster that is not a number, or a class that is not whole**, is missing.
7. **Which refusal comes first**: those of the whole run before those of a shape. In a shape a corner out of range comes before no area.
8. **The list in m² of section 13** leaves out pairs of 0 m². The list of section 5 keeps them.
