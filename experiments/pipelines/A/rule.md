# Pipeline A: water areas by season, and their report figures

The rule in words, for revision `d5cdc25d` of CoRE Stack. Draft of 27 December 2026. A decision that the team or KC has to confirm is marked **CHOICE**. Where two answers are plausible, it is an argument of the calculation. File names without a folder are in `computing/surface_water_bodies/` or `stats_generator/`.

The calculation goes from the yearly land cover inside each water body to four things: its area under water in each season, the area that was wet at least once, its size class, and the figures of the reports for each watershed.

## 1. Numbers and rounding

- Every input and result is a whole number. Areas are in square centimetres: 1 m² is 10,000, and 1 ha is 100,000,000.
- **-1 stands for a missing value**, in inputs and results. No real value is negative.
- **Share**: in ten-thousandths of a percent. 1,000,000 is 100%, and 10,000 is 1%. The reports print four decimals of a percent, so this is their last digit. A share can be above 1,000,000 only for water against cropped land.
- **Ratio** (only in 8d): in ten-thousandths. 10,000 is 1.
- `R(a, b)` is a / b rounded to the nearest whole number, a half up, for a ≥ 0 and b > 0: the largest whole number that is at most a / b + 1/2. So R(1, 2) = 1, R(3, 2) = 2 and R(1, 3) = 0.
- The formulas are meant in exact arithmetic. Some products do not fit in 63 bits.

**CHOICE, rounding.** The code uses floating point. It rounds the areas of a watershed to 0.01 ha, calculates the figures from these, and rounds them to four decimals. Here nothing is rounded to 0.01 ha, and each figure is rounded where the rule says `R`. In Chintamani the early rounding moves a share of water by up to 1.4 percentage points. A yearly share is rounded before the mean is taken, so a mean can differ from the exact one by at most one unit. Alternative: round only the mean.

## 2. Inputs

**Years.** `n` years in a row, 1 to 100, oldest first. Year `y` starts on 1 July and ends on 30 June.

**Watersheds asked for.** `W` of them, at least 1, numbered 1 to W. The number 0 stands for any place outside them.

**Water bodies.** `B` of them, 0 or more. Each has a list of the watersheds that it touches: 1 to 100 numbers from 0 to W. A number from 1 to W occurs at most once in a list. 0 may occur several times, once for each watershed that is not asked for. The order matters for single square centimetres only (step 6).

**Pixels.** Every pixel belongs to one body, and every body has at least one. A pixel has

| | Range |
|---|---|
| area on the ground, cm² | 10,000 to 2,000,000,000 |
| body | 1 to B |
| watershed that holds it | 0 to W. Unless it is 0, it is in the list of the body |
| class of land in each of the `n` years | any whole number |

Classes 1 to 13 are known. **2 is water in kharif only, 3 is water in kharif and rabi, 4 is water in kharif, rabi and zaid.** The other ten are not water. A number outside 1 to 13, such as 0, 255 or -1, means that the pixel has no data in that year. The areas of all pixels add up to at most 10^14 cm². The order of the pixels does not matter.

**Cropped land.** For each watershed and year four areas in cm²: one crop in kharif, one crop outside kharif, two crops, three crops. Each is -1, 0, or 10,000 to 10^14. These are the areas of land cover classes 8, 9, 10 and 11 in the watershed, given and not calculated here.

**Arguments.**

| | 0 | 1 | The code |
|---|---|---|---|
| `gaps` | a pixel without data is dry, if another pixel of the body has data in that year | one pixel without data makes the year missing for the body | neither, see step 2 |
| `split` | a body is divided equally among the watersheds in its list | each watershed gets the pixels that it holds | 0 |
| `base` | seasons are compared with the water of the same year | seasons are compared with the land that was wet at least once | 0 |
| `bare` | a watershed without a body has no figures | it has 0 cm² of water in every year | 0 |

## 3. The rule

**Step 1. Wet in a season.** A pixel is wet in kharif if its class is 2, 3 or 4, in rabi if it is 3 or 4, and in zaid if it is 4.

> **CHOICE.** Water of a later season counts in the earlier ones, as in the code (`swb1.py:197`). The classes do not tell whether a pixel of class 4 was really wet in kharif. The alternative, one season for each class, would give areas of land that dried up, not areas of water.

**Step 2. Areas of a body in a year.** The year is missing for the body

- with `gaps` = 0: if none of its pixels has data in that year;
- with `gaps` = 1: if at least one of its pixels has no data in that year.

If it is missing, all three areas are -1. Otherwise the area of a season is the sum of the areas of the pixels that are wet in it. *The water of the year* is the area of kharif, because every water class counts there.

> **CHOICE, `gaps`.** The Earth Engine code has no rule for this. There we expect a year without a map to stop the run (not run). The sheets write 0 for a year that the layer does not have (`utils.py:2663`), so a missing year looks dry. That is not offered here.
>
> **CHOICE, ground area.** The area of a pixel is its area on the ground. `swb1.py:235` takes 100 m² for each. The published layer has ground areas.

**Step 3. Extent.** The extent of a body is the sum of the areas of its pixels that were wet in kharif in at least one of the `n` years. All years count, the first and the last too, and also a year that step 2 calls missing: what was seen wet was wet. If no pixel has data in any year, the extent is -1. If there are data and never water, it is 0.

> **CHOICE.** `swb1.py:92` leaves out the last year. The published layers include it. The extent depends on the period: another year can make it larger, and then the shares of all years in step 4 become smaller.

**Step 4. Shares of the extent.** For each season and year: `R(1,000,000 × area, extent)`. It is -1 if the area is -1, or the extent is -1 or 0. These are `k`, `kr` and `krz` of the layer.

**Step 5. Size class.** By the extent of the whole body, before it is divided:

| Class | Extent, cm² | Extent, m² | Label in the layer |
|---|---|---|---|
| -1 | -1 | missing | |
| 0 | 0 to 4,999,999 | below 500 | 0-500 |
| 1 | 5,000,000 to 9,999,999 | from 500, below 1,000 | 500-1000 |
| 2 | 10,000,000 to 49,999,999 | from 1,000, below 5,000 | 1000-5000 |
| 3 | 50,000,000 or more | 5,000 or more | 5000 and above |

> **CHOICE.** The code compares with 499, 999 and 4,999 (`swb1.py:240`), so 499.5 m² gets the label 500-1000. With 100 m² for each pixel this cannot happen. With ground areas it can, but no body in two published layers is in such a gap. An extent of 0 gives class 0, as in the code. Alternative for that: no class.

**Step 6. A body in several watersheds.** Take any one total `T` of a body: the area of one season in one year, or the extent. Its list has `m` entries, numbered 0 to m - 1.

- If `T` is -1, every part is -1.
- With `split` = 0, entry `i` gets the largest whole number that is at most `(T + m - 1 - i) / m`. All entries get the same, except that the square centimetres left by the division go to the first entries, one each. The parts add up to `T`. An entry 0 is counted in `m`, and its part goes to the left-over (step 7).
- With `split` = 1, a watershed in the list gets the areas of those pixels in `T` that it holds. This may be 0. Pixels with watershed 0 go to the left-over. Whether a year is missing is decided for the whole body, not for a part.

> **CHOICE, `split`.** The code divides equally (`utils.py:2669`), whatever the overlap. It needs only the list, but a watershed that a body barely touches gets as much as the one that holds it. In Chintamani the mean kharif area differs by more than 10% between the two in 32 of 114 watersheds. The other choice needs the map of the watersheds.
>
> **CHOICE, order of the parts.** The code divides in floating point. Here the parts are whole and add up. Alternative: round each part down, and lose up to m - 1 cm².
>
> **CHOICE, the edge of the area.** The caller decides whether a body that crosses the edge is given with all of its pixels or only with those inside. The published layer cuts the shape and keeps the areas of the whole body. The Earth Engine code measures the part inside.

**Step 7. Areas of a watershed.** For each season and year, and for the extent, add the parts of all bodies that have the watershed in their list. The sum is -1 if one of these parts is -1. A watershed that is in no list gets -1 with `bare` = 0, and 0 with `bare` = 1. The *left-over* is the same sum over the parts that went to 0. It is 0 if there are none, whatever `bare` is.

> **CHOICE.** One body without data makes the year missing for the watershed. The code counts missing parts as 0, which lowers the area. Alternative: add those present, and say how many are missing.
>
> **CHOICE, `bare`.** The sheet has no row for a watershed without a body. Its shares are then null and its areas -9999. That is right if the layer may be incomplete. If the land cover was searched everywhere, no body means no water, and 0 is right.

**Step 8. Figures of a watershed.** Below, *area* is the area of the watershed in a season and year from step 7. *Mean* is `R(sum of the values, number of values)` over the years that count, and -1 if none counts.

**8a. Mean share of water, for each season.** The base of a year is the area of kharif in the same year if `base` = 0, and the extent of the watershed if `base` = 1. A year counts if the area is not -1 and the base is above 0. Its value is `R(1,000,000 × area, base)`. The figure is the mean.

> **CHOICE, `base`.** With 0, as in the code (`mws_indicators.py:149`), kharif is always 100%, and years without water do not count. With 1, the figure says how full the bodies are, and a dry year counts as 0.

**8b. Mean water against cropped land, for each season.** The cropped land of a year is

- kharif: one crop in kharif + two crops + three crops;
- rabi: one crop outside kharif + two crops + three crops;
- zaid: three crops.

It is missing if one of the areas in its line is -1. A year counts if the area of water is not -1, and the cropped land is neither missing nor 0. Its value is `R(1,000,000 × area, cropped land)`. The figure is the mean.

> **CHOICE.** The code adds those of the areas that are present (`mws_indicators.py:105`). The cropped land is then too small and the figure too high.
>
> **CHOICE.** The figure is a mean of yearly shares, as the description of the API says. All years weigh the same, so a year with little cropped land can dominate, mostly in zaid. Alternative: the water of all years over the cropped land of all years.

**8c. Mean area in kharif, and in rabi.** The mean of the areas in cm² over the years in which the area is not -1. Dry years count, as 0.

**8d. Rabi against kharif.** `R(10,000 × sum of the rabi areas, sum of the kharif areas)` over the years in which the areas are not -1. It is -1 if there is no such year, or if the sum for kharif is 0. The two seasons are always missing together, so the years are the same.

> **CHOICE.** The code divides the two rounded means (`mws_indicators.py:608`). Alternative: the mean of yearly ratios, which is 8a for rabi with `base` = 0.

## 4. The same from a published layer

A published layer has no pixels. It gives for each body an extent, a total area, and for each year an area `A` and three shares `K` (kharif, rabi, zaid) of the extent. This entry replaces steps 1 to 3. An input has either pixels for all bodies or layer values for all bodies. Areas are converted from hectares to whole cm² and shares from percent to our unit, each to the nearest whole number, a half up. A missing property is -1.

**Extent.** The first of these that exists:

1. the extent, if it is above 0;
2. `R(1,000,000 × A, K for kharif)` of the newest year in which both are above 0;
3. the total area, if it is above 0;
4. otherwise -1.

> **CHOICE.** The three versions in the code differ. The sheet treats an extent of 0 as missing, does not use the total area, and ends with 0 (`utils.py:2594`). The layer code keeps an extent of 0 and uses the total area (`area_utils.py:27`). On Earth Engine the area of the shape comes last (`area_utils.py:57`). Nothing in the code says what the total area is. In two published layers it equals the extent for every body. In item 2 the error grows as the share gets smaller.

**Areas.** If one of the three shares of a year is -1, or the extent is -1, the three areas of the year are -1. Otherwise the area of a season is `R(extent × K, 1,000,000)`. `A` is used only for the extent and for the check below.

Steps 4 to 8 follow, with `split` = 0, since nothing says which watershed holds which part. Step 4 then gives the shares calculated from these areas. `gaps` has no effect.

## 5. What is refused

If one of these holds, the whole input is refused, and there is no result.

- A number is outside the range in section 2, or `gaps`, `split`, `base` or `bare` is not 0 or 1.
- A table does not have one entry for each pixel and year, or for each watershed and year.
- A body has no pixel (unless it comes from a layer), an empty list, or a watershed twice in its list.
- A pixel lies in a watershed from 1 to W that is not in the list of its body.
- From a layer: an area or share is below -1, an area is above 10^14, a share is above 1,000,000, or the extents add up to more than 10^14.
- From a layer: in a year with three shares, rabi is above kharif, or zaid above rabi.
- From a layer: the extent is given and above 0, a year has `A` and its three shares, and the area of kharif differs from `A` by more than `1 + extent / 1,000,000` (exact division).
- From a layer: `split` is 1.

These are not refused: a pixel that was never wet, a body that was never wet, a body without any data, no bodies at all, and a class outside 1 to 13.

> **CHOICE.** The code refuses nothing. A null area ends the sheet with an error, a null share becomes 0, and a year that is not in the layer becomes 0.

## 6. Results

- For each body: three areas for each year, the extent, three shares of the extent for each year, the size class.
- For each watershed: three areas for each year, the extent, three mean shares of water (8a), three of water against cropped land (8b), two mean areas (8c), the ratio (8d).
- The left-over: three areas for each year, and the extent.

## 7. Examples

Every pixel has 1,000,000 cm² (100 m²), unless it is said otherwise. `(4, 3, 1)` is a pixel with these classes in years 1, 2 and 3. **Areas are in units of 1,000,000 cm² where the table says "Mcm²".** Triples are kharif, rabi, zaid. Unless said, the body lies in one watershed, and the arguments are 0.

**1. Five pixels, three years.** (4,3,1), (3,2,6), (2,2,6), (6,6,2), (4,6,6).

| Year | Areas, Mcm² | Shares of the extent |
|---|---|---|
| 1 | 4, 3, 2 | 800,000, 600,000, 400,000 |
| 2 | 3, 1, 0 | 600,000, 200,000, 0 |
| 3 | 1, 0, 0 | 200,000, 0, 0 |

The extent is 5,000,000: the fourth pixel was wet only in the last year. The size class is 1, exactly at the limit. If the last year were left out, the extent would be 4,000,000 and the class 0.

**2. Its figures.**

- 8a, `base` = 0. Rabi: 3/4, 1/3 and 0 are 750,000, 333,333 and 0, and the mean is 361,111. Kharif 1,000,000, zaid 166,667.
- 8a, `base` = 1. Kharif 533,333, rabi 266,667, zaid 133,333.
- 8c. Kharif `R(8,000,000, 3)` = 2,666,667 cm², rabi 1,333,333 cm².
- 8d. 4 against 8: 5,000.

**3. Against cropped land.** The body of example 1. One crop in kharif, one crop outside it, two crops, three crops, in Mcm²: year 1 is 20, 4, 30, 10. Year 2 is 40, -1, 0, 0. Year 3 is 10, 0, 0, 0.

- Kharif: 4/60, 3/40 and 1/10 are 66,667, 75,000 and 100,000. The mean is 80,556, so 8.0556%.
- Rabi: 3/44 is 68,182. Year 2 is missing, and in year 3 the cropped land is 0. The figure is 68,182.
- Zaid: 2/10 is 200,000. In years 2 and 3 the cropped land is 0. The figure is 200,000, so 20%.

**4. One pixel without data in a year.** (2,0), (4,6), (3,0), (6,2). The extent is 4,000,000 in both cases.

| | Year 1, Mcm² | Year 2, Mcm² | 8a for rabi | Mean kharif area | 8d |
|---|---|---|---|---|---|
| `gaps` = 0 | 3, 2, 1 | 1, 0, 0 | 333,334 | 2,000,000 | 5,000 |
| `gaps` = 1 | 3, 2, 1 | -1, -1, -1 | 666,667 | 3,000,000 | 6,667 |

333,334 is the mean of 666,667 and 0, which is a half, rounded up. The exact mean would give 333,333. This is the difference of one unit in section 1. With `gaps` = 1 the fourth pixel still counts in the extent.

**5. A whole year missing.** (4,0,2), (3,255,6). Year 2 is -1, -1, -1 with both values of `gaps`. Year 1 is 2, 2, 1 and year 3 is 1, 0, 0 Mcm². The extent is 2,000,000. Mean kharif area: 3,000,000 over two years, 1,500,000. If year 2 counted as dry, it would be 1,000,000.

**6. No water at all.** (6,8), (1,10). The areas are 0, the extent is 0, the shares of the extent are -1, and the class is 0. For the watershed: 8a is -1 for each season with both values of `base`, 8b is 0 if there is cropped land in some year, 8c is 0 and 0, 8d is -1.

**7. No data at all.** (0,0), (0,0). The areas, the extent, the shares and the class are -1, and so are all figures.

**8. No body in the watershed.** With `bare` = 0, everything is -1. With `bare` = 1, the areas and the extent are 0, and the figures are as in example 6.

**9. Water only in the last year.** (6,6,3), (6,6,3). The extent is 2,000,000. The shares of the extent are 0, 0, 0 twice, then 1,000,000, 1,000,000, 0. 8a for rabi is 1,000,000 with `base` = 0, since only one year has water. It is 333,333 with `base` = 1.

**10. A body over two watersheds.** Seven pixels, two years. Watershed 1 holds (4,2), (3,6), (2,6), (4,4), (2,2). Watershed 2 holds (2,3), (6,2). The body has 6, 3, 2 and 5, 2, 1 Mcm², and an extent of 7. Its list is 1, 2.

| cm² | Year 1 | Year 2 | Extent |
|---|---|---|---|
| `split` = 0, each of the two | 3,000,000, 1,500,000, 1,000,000 | 2,500,000, 1,000,000, 500,000 | 3,500,000 |
| `split` = 1, watershed 1 | 5,000,000, 3,000,000, 2,000,000 | 3,000,000, 1,000,000, 1,000,000 | 5,000,000 |
| `split` = 1, watershed 2 | 1,000,000, 0, 0 | 2,000,000, 1,000,000, 0 | 2,000,000 |

The size class of the body is 1 with both.

**11. The same body, and a watershed that is not asked for.** The list is 1, 2, 0. With `split` = 0 the extent of 7,000,000 becomes 2,333,334, 2,333,333 and 2,333,333. The zaid area of year 1, 2,000,000, becomes 666,667, 666,667 and 666,666. The last part goes to the left-over. With `split` = 1 nothing changes against example 10, and the left-over is 0.

**12. Limits of the size classes.** 4,999,999 cm² is class 0, 5,000,000 is 1, 9,999,999 is 1, 10,000,000 is 2, 49,999,999 is 2, 50,000,000 is 3. 4,995,000 (499.5 m²) is 0, where the code says 500-1000.

**13. Two bodies, one without data in a year.** Body 1 has 5,000,000 cm² of kharif water in year 1, and year 2 is missing. Body 2 has 1,000,000 in both. The watershed has 6,000,000 in year 1 and -1 in year 2. The mean area in kharif is 6,000,000.

**14. Recovering an extent.** A layer has no extent. The newest year has `A` = 0 and `K` = 0. The year before has `A` = 30,000,000 and `K` = 750,000 for kharif. The extent is `R(30,000,000,000,000, 750,000)` = 40,000,000. The newest year is passed over, since its share is 0. A share of 333,333 for rabi then gives 13,333,320 cm².

**15. Refused.** A pixel in watershed 3 whose body lists 1 and 2. A body with the list 2, 2. A layer with 40% in kharif and 50% in rabi. A layer with an extent of 40,000,000, 750,000 for kharif, and `A` = 30,000,042: the difference of 42 is above 1 + 40. With `A` = 30,000,041 it is accepted.
