# What the soil has, and what a site is like: the rule in words

For CoRE Stack at revision `d5cdc25d`. Draft of 28 December 2026. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* says what CoRE Stack does. Where to recharge ground water is in [rule_1.md](rule_1.md), which shares nothing with this file. [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong.

| Section | Question | Entry | Where the definition comes from |
|---|---|---|---|
| 2 | which way a pixel faces | 223, the half on aspect | Earth Engine's `ee.Terrain.aspect`; the direction was read off its published map |
| 3 | mean, smallest value, percentile and most frequent class of some pixels | used by 4 to 6 | percentiles as in NumPy; the rest from the code |
| 4 | soil of a watershed | 242 | only the code. The rasters come from the Harmonized World Soil Database 1.2, says `plantation_utils.py` |
| 5 | nutrients of a watershed | 240 | only the code and its README |
| 6 | summary of a plantation site | 232 | only the code |
| 7 | classes of a profile as codes | 236 | only the code |

## 1. Numbers

- Inputs are whole numbers, texts or marks. About a number that is not whole nothing is said, but for the percent of section 3, which is refused then. Sums, products and quotients are exact fractions, and each result is rounded once.
- **Nearest** is the largest whole number that is at most v + 1/2. A half goes up, and -2.5 gives -2.
- **Missing** is a mark of its own and not a number.
- **Values** of a map are in millionths of its unit, from -10^13 to 10^13. A number that a file stores in 32 bits is read to the nearest millionth, so 6.3 is 6,300,000.
- **Texts** are lists of Unicode characters. A **blank** is the space, U+0020, and nothing else.
- **What is no input.** A word for an argument that is not one of those named, or a list of weights that is longer or shorter than that of its values: nothing is said about these.
- **Refusals.** The reasons of a section are looked at in the order of its list. The first that holds is the answer, and there are no figures then.

## 2. Which way a pixel faces (entry 223)

**Input.** A map of heights with `H` rows and `W` columns, row 0 in the north and column 0 in the west. Each height is from -100,000 to 1,000,000 cm, or missing. For each row `east` and `south`, the distances on the ground in mm between two neighbours in the row and in the column, each from 1,000 to 1,000,000.

**Rule.** For a pixel with height `own` in row r:

1. If `own` is missing, the direction is missing.
2. X = (left - right) / (2 `east`(r)) when both neighbours in the row are there. X = (own - right) / `east`(r) with only the right one, and (left - own) / `east`(r) with only the left one. With none the direction is missing.
3. Y = (below - above) / (2 `south`(r)) when both neighbours in the column are there. Y = (own - above) / `south`(r) with only the one above, and (below - own) / `south`(r) with only the one below. With none the direction is missing. "Above" is the pixel to the north.
4. X points east and Y points north, both downhill. If both are 0, the pixel is **flat**.
5. **The sector.** Let a and b be X and Y without their signs.
   - If a < b and (a + b)² < 2 b²: *north* when Y > 0, *south* when Y < 0.
   - Else if b < a and (a + b)² < 2 a²: *east* when X > 0, *west* when X < 0.
   - Else by the signs: X > 0 and Y > 0 *north-east*, X > 0 and Y < 0 *south-east*, X < 0 and Y < 0 *south-west*, X < 0 and Y > 0 *north-west*.
6. **The aspect** is the angle from north, clockwise, to the direction (X, Y), from 0 to below 360 degrees. It is given in thousandths of a degree, nearest, where 360,000 is given as 0.

A neighbour beyond the map is not there, and one with a missing height is not there either.

**Answer.** For each pixel: missing, or flat, or the sector as a number (north 0, north-east 1, east 2, south-east 3, south 4, south-west 5, west 6, north-west 7) with the aspect.

**Why no limit is ever met.** The sectors meet at 22.5, 67.5, ... degrees. The tangent of 22.5 degrees is √2 - 1, which is no fraction, while X / Y is one. So step 5 is exact and never has a tie. The aspect has none at half a step either, as only multiples of 45 degrees have a tangent that is a fraction. 
**`sure`.** A program works with bounds, and gives with each aspect the mark `sure`, 1 or 0. Let v be the exact angle in degrees, and call the angles 0.0005, 0.0015, ..., 359.9995 the *half steps*.

- When v is 10^-9 of a degree or more from every half step, `sure` has to be 1.
- When `sure` is 1, the aspect has to be the right one, by step 6. So `sure` has to be 0 whenever the number that is given is not the right one.
- When v is less than 10^-9 of a degree from a half step, both are allowed. With `sure` = 1 the right number is given. With `sure` = 0 the number below that half step is given: 359,999 below the last one, and not 0.

Two right programs can differ only in this last case, in `sure` and then in the aspect by one step. The sector is exact and needs no `sure`. A flat or missing pixel has none.

**Refused:** 1. *Size*: `H` or `W` not from 1 to 40,000. 2. *Lists*: `east` or `south` does not have `H` numbers. 3. *Ground*: one of these out of range. 4. *Map*: a wrong number of rows or columns. 5. *Height*: out of range.

**The slope**, the other half of the entry, is program C of [native/forest_maps](../additionality/rule_1.md), section 8, with the same input. It is not written again.

> **CHOICE, downhill.** *Code*: the published aspect of Chintamani is that of the way down. The median difference from the rule is 0.0000045 degrees on Earth Engine's sphere and 0.14 on the ellipsoid.
>
> **CHOICE, flat land** has no direction. *Code*: 0, which is north. In Chintamani that is about one pixel in 30.
>
> **CHOICE, the edge.** One neighbour is enough, as for the slope. *Code*: Earth Engine asks for all four.

**Examples.** The pair is (X, Y) in any common unit; then sector and aspect.

1. (0, 1): 0, 0. (1, 0): 2, 90,000. (0, -1): 4, 180,000. (-1, 0): 6, 270,000. (0, 0): flat.
2. (1, 1): 1, 45,000. (1, -1): 3, 135,000. (-1, -1): 5, 225,000. (-1, 1): 7, 315,000.
3. *Beside a limit.* (2, 5): a + b = 7, 49 < 50, north, 21,801. (5, 12): 17² = 289, not below 288, north-east, 22,620. (12, 5): 1, 67,380. (5, 2): 2, 68,199. (-2, 5): 0, 338,199. (-5, 12): 7, 337,380.
4. (-1, 1,000,000,000): north, and the aspect 359,999.99994 is given as 0.
5. Three rows of three pixels with heights 0, 0 and 100 cm, all sizes 30,000 mm: the first row is flat, the other two are north. The land rises to the south.
6. *Close to a half step.* The angle 0.0005° has the tangent 1 / 114,591.559. (1, 114591) lies 2.4 · 10^-9 degrees above it: 1, `sure` 1. (1, 114592) lies 1.9 · 10^-9 below: 0, `sure` 1. (2, 229183) lies 2.6 · 10^-10 above: 1 with `sure` 1, or 0 with `sure` 0. All are north.
7. Two rows of 0, 100, 200: all west. One row alone: all missing, as it has no neighbour above or below.

## 3. Figures of some pixels

**Input.** `n` pixels, 0 to 10^9, each with a value or missing and a *weight* from 1 to 10^12. The weight is 1 when each pixel counts the same, or the area in cm² that it shares with the shape. `zero` = `value` or `missing`.

With `zero` = `missing` a value of exactly 0 is missing. The pixels whose value is not missing are the *known* ones. W is the sum of all weights and K that of the known ones.

| Figure | Rule | In |
|---|---|---|
| count | the number of known pixels | |
| known share | K / W, missing when `n` = 0 | millionths, nearest |
| mean | the sum of weight times value over the known pixels, divided by K | ten-thousandths of the unit, nearest |
| smallest | the smallest known value | millionths of the unit |
| percentile p, from 0 to 100 | below | ten-thousandths of the unit, nearest |

The last three are missing when no pixel is known. p is a whole number. A distance or another value below 0 is a value like any other.

**Percentile.** The weights play no part. Put the m known values in growing order, v(0) to v(m-1). Let (m - 1) · p = 100 q + r with 0 ≤ r < 100. The percentile is v(q) when r = 0, else v(q) + (v(q+1) - v(q)) · r / 100.

**Most frequent class.** Here the values are codes, whole numbers from -1,000,000 to 1,000,000 and not in millionths, and there is a *table* of codes, one of those in section 4. `listed` = `before` or `after`.

1. With `before`, a pixel whose code is not in the table is taken as missing.
2. For each code add the weights of its known pixels.
3. The code with the largest sum wins, among equals the lowest code. Without a known pixel there is none.
4. The answer is this code, without a count or a share. With `after` it is missing when the code is not in the table.

So `listed` = `before` leaves codes that are not in the table out before the count, and `after` lets them take part and win.

**Refused:** 1. *Size*: `n` too large. 2. *Weight*: out of range. 3. *Value*: a value or a code out of range. 4. *Percent*: p not a whole number from 0 to 100.

A wrong weight is refused also where it has no effect: that of a missing pixel, and for a percentile or the smallest value. **With several maps**, as in sections 4 to 6, each reason is looked for in all maps before the next reason.

> **CHOICE, a half.** Up. *Code*: Python's `round`, to the even neighbour, on a 64-bit number. It differs only for exact halves, and there it depends on the last bit: the mean of 1 and 1.0001 gives 1.0, and the number 1.00005 written as such gives 1.0001. Here both give 1.0001.
>
> **CHOICE, the kind of percentile.** Between two values, as NumPy does by default. The median of two values is their middle.
>
> **CHOICE, a tie of classes** goes to the lowest code. *Code*: the same. The answer does not say that there was a tie.
>
> **CHOICE, `listed`.** *Code*: the local program `after`, the script for all India `before`. We recommend `before`.

**Examples.** Weights are 1 unless said. Values are written in their unit, answers as given out.

1. 6.2, 0, 6.4, missing. `zero` = `missing`: count 2, known 500,000, mean 63,000, smallest 6,200,000. `zero` = `value`: 3, 750,000, 42,000, 0.
2. 1 with weight 3 and 2 with weight 1: mean 12,500.
3. *Halves.* 1 and 1.0001: 1.00005 gives 10,001. -1 and -1.0001: -10,000.
4. No pixel: count 0, all others missing. Two missing pixels: count 0, known 0, others missing.
5. 40, 10, 30, 20. Percentiles 0, 5, 10, 50, 90, 95, 100: 100,000, 115,000, 130,000, 250,000, 370,000, 385,000, 400,000. For 5: 3 · 5 = 15, so q = 0 and r = 15, 10 + 10 · 0.15.
6. 7 and a missing one: every percentile is 70,000. All missing: missing.
7. *Refusals.* A missing value with weight 0: *Weight*. p = 101: *Percent*, and with that weight *Weight*.
8. 0 and 0.0001, percentile 50: 0.00005, given as 1. 0 and 0.000098: 0.
9. *Classes*, table 1 to 3. Codes 3, 3, 1, 1: 1. Codes 9, 9, 9, 2: 2 with `before`, missing with `after`. Code 1 with weight 5, 2 and 3 with weight 3 each: 1. Codes 0 and missing with `zero` = `missing`: none.

## 4. Soil of a watershed (entry 242)

**Input.** For each of twelve maps the pixels whose centre is in the watershed, all with weight 1. Which these are is proved in [native/outline](../../../native/outline/README.md). The choices `drains`, below, and `listed` = `before` or `after`, by section 3: whether a code that is not in the table is left out before the most frequent one is looked for, or can win and then gives a missing class.

**Rule.** Each column is one figure of section 3.

| Columns | Figure | `zero` |
|---|---|---|
| bulk density, exchange capacity, organic carbon and pH, each of the topsoil and of the subsoil | mean | `missing` |
| texture of the topsoil, texture of the subsoil, available water capacity | most frequent class, then its name or number | `missing` |
| drainage | most frequent class, then its name | `value` with `from0`, else `missing` |

*Texture of the topsoil*: 1 Coarse, 2 Medium, 3 Fine.

*Texture of the subsoil*: 1 Clay (heavy), 2 Silty clay, 3 Clay, 4 Silty clay loam, 5 Clay loam, 6 Silt, 7 Silt loam, 8 Sandy clay, 9 Loam, 10 Sandy clay loam, 11 Sandy loam, 12 Loamy sand, 13 Sand.

*Available water*, in mm per m: 1 150, 2 125, 3 100, 4 75, 5 50, 6 15, 7 0.

*Drainage*:

| | Excessively drained | Somewhat excessively drained | Well drained | Moderately well drained | Imperfectly drained | Poorly drained | Very poorly drained |
|---|---|---|---|---|---|---|---|
| `from0` | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| `from1` | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| `turned` | 7 | 6 | 5 | 4 | 3 | 2 | 1 |

**Answer.** Twelve columns: a number for the eight means and for available water, a name for the two textures and for drainage, or missing. A watershed without any soil has twelve missing ones. Refusals are those of section 3.

> **CHOICE, `drains`.** *Code*: `from0` for this layer and for sites, `from1` for the profile of section 7. Which one the raster has is open ([#116](https://github.com/fplaunchpad/core-stack-backend/issues/116)). `turned` fits what is published for deserts. It has to be the same in sections 4, 6 and 7.
>
> **CHOICE, 0.** Taken as "no soil" for all but `from0`, where it is a class, so land without soil is "excessively drained" ([#332](https://github.com/fplaunchpad/core-stack-backend/issues/332)). *Code*: the same. The local program looks at each map alone. The script for all India also drops a watershed unless some pixel has a number on all twelve maps, not all of them 0.
>
> **CHOICE, `listed`.** *Code*: `after` in the local program, `before` in the script for all India. We recommend `before`.
>
> **CHOICE, available water** is a class here and not a mean. *Code*: the same, with a note in it that asks whether a mean would be better.

**Examples.**

1. pH 2, 0, 3: 2.5, given as 25,000.
2. Drainage codes 0, 0, 4. `from0`: Excessively drained. `from1`: 0 is missing, so 4, Moderately well drained.
3. Code 5 is Poorly, Imperfectly or Well drained, by `drains`.
4. Water code 7 everywhere: 0 mm per m. This is an answer and not "missing".
5. Subsoil 13 in seven pixels and 3 in three: Sand.
6. Topsoil codes 9, 9, 9, 2: Medium with `before`, missing with `after`.
7. *Two maps.* A pH of 10^13 + 1 and a code of 1,000,001: *Value*.

## 5. Nutrients of a watershed (entry 240)

**Input.** For each of the five maps N, K, P, OC and OC_OLM the pixels whose centre is in the watershed, with weight 1. A pixel whose land cover is not asked for is missing. That step is another entry (239).

**Rule.** With `zero` = `value`: count, mean, and the percentiles 5, 10, 20, 30, 40, 50, 60, 70, 80, 90 and 95 of section 3.

**Answer.** Fourteen numbers for each map: the count, the known share, the mean and the eleven percentiles. Without a known pixel the count is 0, and mean and percentiles are missing. The known share is then 0, or missing when the map has no pixel, by section 3.

> **CHOICE, 0 is a value here** and not in section 4. *Code*: the same.

**Examples.** 0, 0, 50: count 3, known 1,000,000, mean 166,667. Percentile 90: 2 · 90 = 180, so q = 1 and r = 80, 40, given as 400,000. Percentile 50: 0. With a missing pixel beside them only the known share changes, to 750,000. One missing pixel alone: count 0, known 0, the others missing.

## 6. Summary of a site (entry 232)

**Input.** For each property the pixels that share an area with the site, weighted by that area ([native/overlaps](../../../native/overlaps/README.md) proves it). `drains` as in section 4. For the direction, the sectors 0 to 7 or flat by section 2, or missing. For the three distances, a number in millionths of a metre for each pixel, or missing. How they are measured is proved in [native/suitability](../../../native/suitability/README.md).

**Rule.**

| Property | Figure |
|---|---|
| yearly rain, mm; mean temperature, °C; aridity index; evapotranspiration, mm; elevation, m; slope, degrees | mean, `zero` = `value` |
| pH, bulk density, organic carbon and exchange capacity of topsoil and subsoil | mean, `zero` = `missing` |
| texture of topsoil and subsoil, drainage, available water | as in section 4, with these weights and `listed` = `before` |
| direction | below |
| distance to roads, drainage lines, settlements | smallest value with `zero` = `value`, in whole mm, nearest. 0 is a distance: the site is on the road |

**Direction of a site.** The pixels that are missing are left out. If none is left, it is missing. If all are flat, it is flat. Otherwise add the weights for each sector, without the flat pixels. The sector with the largest sum is the answer, among equals the one with the lowest number.

**Answer.** One figure for each property, and with each mean its known share. Available water is a number, the other three classes are names, and the direction is flat or a number from 0 to 7. Refusals are those of section 3, where a sector that is not from 0 to 7 is a *Value*.

> **CHOICE, classes.** *Code*: the mean of the codes, cut to a whole number ([#334](https://github.com/fplaunchpad/core-stack-backend/issues/334)). It can name a soil that is not there.
>
> **CHOICE, direction.** *Code*: the plain mean of the angles with flat pixels as 0, and then its sector ([#117](https://github.com/fplaunchpad/core-stack-backend/issues/117)). Of 19,996 squares of 5 by 5 pixels in Chintamani the two agree for 29%, and for 12% no pixel faces the way that the mean says. The alternative is the sum of arrows of length 1. It can point to a sector that no pixel has.
>
> **CHOICE, no value.** Missing for all. *Code*: 0 m for a distance ([#913](https://github.com/fplaunchpad/core-stack-backend/issues/913)), `None` for a class and for the direction, and also `None` when the mean is exactly 0, as we understand `ee.Algorithms.If`.
>
> **CHOICE, 0 in the soil maps** is "no soil", as in section 4. *Code*: 0 goes into the mean.

The name of the aridity class is entry 233, proved in `native/suitability`.

**Examples.** Weights are 1 unless said.

1. Sectors north, north, north-west: north. North-east and north-west: a tie, 1, north-east.
2. Flat, flat, south: south. Flat and missing: flat. Missing only, or no pixel: missing.
3. North-east with weight 2, south-west with 3, north-east with 2: north-east, 4 against 3.
4. Subsoil 13 on 70% and 3 on 30%: Sand. *Code*: the mean is 10, Sandy clay loam.
5. pH 6.4 on 40% and 0 on 60%: 64,000 with known share 400,000. With 0 as a value it would be 25,600.
6. *Distances* in m. 0 and 40: 0. 12.0005 and 40: 12,000.5 mm, given as 12,001. A missing one and 40: 40,000. Only missing ones: missing.
7. *Two faults.* A yearly rain of 10^13 + 1 and a weight of 0 for the settlements: *Weight*. A sector 8 alone: *Value*.

## 7. Classes of a profile as codes (entry 236)

**Input.** A `variable`, a text with names of classes, at most 10,000 characters long and never missing, and `drains`, which has an effect on `drainage` only.

**Rule.**

1. The text is cut at each comma, and blanks at both ends of each piece are taken off. Empty pieces are left out. The others are the names, in order.
2. Each name has to be in the table of the variable, letter for letter. It stands for the codes that the table gives.
3. The answer is all codes of the variable in growing order, each once, with 1 when at least one name stands for it, and else 0.

| `variable` | Names and codes |
|---|---|
| `topsoil`, `subsoil`, `water`, `drainage` | those of section 4; the names of `water` are `150`, `125`, `100`, `75`, `50`, `15`, `0` |
| `land` | Forest 6; Grassland 12; Flooded vegetation 6; Cropland 5, 8, 9, 10, 11; Shrub and scrub 12; Bare ground 7; Snow and ice none |
| `aspect` | the sectors of section 2: North 0, Northeast 1, East 2, Southeast 3, South 4, Southwest 5, West 6, Northwest 7 |

The names of the directions here are not spelled as in section 2.

**Refused:** 1. *Long*: the text is too long. 2. *Variable*: not one of these six. 3. *Empty*: no name. 4. *Name*: a name that is not in the table, with its place from 1 among the names, where empty pieces do not count. The first such name is given.

> **CHOICE, topsoil.** *Code*: Fine is 1 and Coarse is 3, against the raster ([#114](https://github.com/fplaunchpad/core-stack-backend/issues/114)). The rule uses the codes of section 4.
>
> **CHOICE, an unknown name** is refused. *Code*: passed over, so `coarse` or `Coarse,Medium` without a blank marks nothing, and all land is unsuitable for this variable.
>
> **CHOICE, land cover** has no class for flooded vegetation, so it means all forest. *Code*: the same.

*Code* gives the codes in the order of its table, for `aspect` as ranges in degrees with two for north, and for an unknown variable nothing. The labels are the same.

**Examples.**

1. `topsoil`, "Coarse": 1:1, 2:0, 3:0. "Coarse,Medium": 1:1, 2:1, 3:0.
2. `topsoil`, "coarse": *Name* 1. " , ": *Empty*. `slope`: *Variable*. ", ,Fine,x": *Name* 2. "Coarse" with a tab after it: *Name* 1. A text of 10,001 blanks: *Long*.
3. `land`, "Flooded vegetation": 6 has 1, and 5, 7, 8, 9, 10, 11, 12 have 0. "Snow and ice": all 0, and not refused.
4. `water`, "150, 0": 1 and 7 have 1.
5. `drainage`, "Well drained": code 2, 3 or 5, by `drains`.
6. `aspect`, "North, Southwest": 0 and 5 have 1.

## 8. What a reader of the figures has to look at

1. **The soil maps have pixels of about 330 m.** A watershed of Chintamani has 47 to 506 of them. One pixel is about 11 ha, more than most sites, so the figures of a site say what the map says of the area and not what is in the ground.
2. **The mean pH** is a mean of pH and not of acidity.
3. **A class of 40% can win** when the others have less. Neither the share of the winner nor a tie is given.
4. **A few pixels** give all eleven percentiles, also a single one. The count has to be shown beside them.
5. **The known share** can be small. The mean speaks only of the known part. Section 4 and all classes give no such share: 299 pixels without soil and one of pH 8.4 give 8.4.
6. **The smallest distance** is that of the best corner of a site and not of its middle.
7. **On nearly level land the direction is noise**: heights in whole metres give one of a few angles there.
8. **0 mm of available water** (code 7) and "no soil" (code 0) are two things.
9. **The direction of a site** is often that of a minority. In 20,000 squares of Chintamani of each size, the winner has less than a third of the sloping pixels in 43% of those of 5 by 5 pixels and in 84% of those of 12 by 12. In 14% and 5% two directions share the first place, and the lower number wins. The flat pixels do not take part: 99 flat ones and one that faces south give south. Where the ground clearly falls to one side, with a mean slope of the whole square above 5%, the answer is seldom more than one and a half directions away from it, in 0.2% and 0.8% of the squares. So the direction says something about a slope and little about uneven land. A site needs the share of the winner beside it.
10. **The aridity index** is given in the unit of its map. That of Chintamani has values from 2,516 to 3,713, which is 10,000 times the usual index.
11. **Another height map gives another direction.** With FABDEM in place of SRTM, 58% of 20,000 random squares of 5 by 5 pixels in Chintamani have another winner, and 20% one that is 90 degrees or more away. Where the ground falls by more than 5% it is 29% and 2%. So point 7 holds for much more than level land. For a site the direction should be asked of two maps, and given only where they agree.
12. **The soil of a tehsil can be one value.** In Chintamani the maps of texture, drainage and available water have a single value each, and pH has two. Then no figure of a watershed or a site tells anything about its own soil. Rain, temperature, aridity and evapotranspiration have pixels of about 83 ha.
13. **The name of the drainage class depends on `drains`.** Code 4, which all of Chintamani has, is "Imperfectly drained" with `from0` and "Moderately well drained" with the others. The answer does not say which was asked for.
