# Pipeline 1: from hourly rain to the change of wells

The rule in words, for revision `d5cdc25d` of CoRE Stack. Draft of 28 December 2026. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible, it is an argument. The other pipeline of this group, the maps of 30 m, is in [rule_2.md](rule_2.md) and shares nothing with this one.

It takes hourly rain, daily runoff of pixels, evapotranspiration (ET) as a flux, and the yield of the aquifer. For each watershed it gives the rain and runoff of each day, rain, runoff, ET and change of storage of each year, the change of the water level in wells, and its sum over five years. It also says whether a stored archive of rain can be used. `local` is `computing/mws/generate_hydrology_local.py`, `gpu` is `computing/hydrology_gpu/`.

## 1. Numbers

- Every input and result is a whole number. **`M` = -1,000,000,000,000 means missing**, in inputs and results. A value that is `M` is *missing*, any other is *present*.
- `R(a, b)`, for b > 0, is a / b rounded to the nearest whole number, a half up, also for negative a: the largest whole number that is at most a / b + 1/2. R(1, 2) = 1, R(-1, 2) = 0, R(-5, 2) = -2.
- `plus` of a list is its sum, or `M` if one of its values is missing. The sum of no values is 0.
- Depths of water are in µm, thousandths of a mm.

## 2. Inputs

| Input | Unit | Range, or `M` where said |
|---|---|---|
| `day 0` and `D`, first day and number of days | date, count | 1 July of a year; D = all days of 1 to 40 hydrological years, each from 1 July to 30 June |
| `C`, number of rain cells | | 1 to 1,000,000 |
| `hours`: for each image its hour `h` and `C` rates | hour from 00:00 UTC of day 0; µm per hour | any whole number, no hour twice; 0 to 400,000 or `M` |
| `W`, number of watersheds | | 1 to 100,000 |
| pixels: watershed `id` and rain `cell` | | id 1 to W, 0 for none; cell 1 to C, 0 for a pixel beyond the rain |
| `runoff` for each day and pixel | µm | 0 to 10,000,000 or `M` |
| daily ET grids, one for each day that there is one | 10⁻¹² kg per m² and second | -200,000,000 to 200,000,000 or `M` |
| monthly ET grids, one for each month that there is one | the same, mean of the month | the same |
| for each watershed and each of the two ET grids: `centre` and `touched`, lists of cells | | each cell at most once, at most 1,000,000; every cell of `centre` is in `touched`; may be empty |
| `share` of the watershed in each cell of `touched` | millionths | 1 to 1,000,000, sum at most 1,000,000 |
| `covered`, the daily grid covers the watershed | yes or no | |
| `yield`, `known`: specific yield, share of the watershed for which it is known | billionths; ten-thousandths | 0 to 1,000,000,000 or `M`; 0 to 10,000 or `M` |

1 kg of water on 1 m² is 1 mm deep. All cells of an ET grid are in the same place in every grid of its kind. A cell is *touched* if it has any point in common with the watershed, and in `centre` if its centre is inside.

**Arguments.**

| | Range | Meaning | The code |
|---|---|---|---|
| `need` | 1 to 24 | hours that must be present for the rain of a day | no such rule. We propose 24 |
| `begin` | -23 to 23 | hour from 00:00 UTC at which a day begins | 0 |
| `strict` | 0, 1 | 1: an archive with a missing value is not usable | 0 |
| `gaps` | 0, 1 | rain of a pixel that is missing: 0 left out, 1 counted as 0 | 1 for rain, 0 for runoff |
| `low` | 0, 1 | negative monthly ET: 1 counts as 0, 0 is missing | 1 |
| `gap` | 0, 1 | a cell without ET on some days: 0 the sum of the others, 1 missing | 0 |
| `weight` | 0, 1 | touched cells: 0 all count the same, 1 by `share` | 0 |
| `each` | 0, 1 | daily ET is used: 0 only if every watershed is covered, 1 for each one that is | 0 |
| `part` | 0 to 10,000 | least `known` for a well depth | 5,000 |
| `n` | 1 to 20 | years of the net change | 5 |

## 3. The rule

**Step 1. Rain of a day.** The hours of day d are 24d + `begin` to 24d + `begin` + 23. For a cell, let s be the sum and c the number of present rates among the images of these hours. If c < `need`, the rain is `M`. Otherwise it is R(24 s, c). With all 24 hours this is s.

> **CHOICE, which hours.** By the time of the image. The code takes images 1 to 24 as the first day, whatever their times are, so a lost image moves all later rain (`gpu/downloads/rainfall.py:241`, issue 91). One missing hour of a cell makes the whole day missing there, and later 0.
>
> **CHOICE, `need`.** 24 is safe. With 20, a day with 23 hours is kept and scaled up.
>
> **CHOICE, `begin`.** The code cuts days at 00:00 UTC, 05:30 in India. The rain day of the India Meteorological Department ends at 03:00 UTC and has the name of the date on which it ends (from memory, to be confirmed). `begin` -21 gives that day its name, and 3 gives the same hours to the day before. It matters for the runoff of a day and little for a year.

**Step 2. Is a stored archive usable?** It has a list `have` of days, the rain of each day and cell, a mark that says whether its download was finished, and a grid: west and north edge, width `dx` and height `dy` of a cell (at least 1), `nx` columns and `ny` rows (at least 1), in ten-millionths of a degree. The run needs the days `want`, in order, and an area with west, south, east and north edge. The answer is the first that applies:

1. *days*: `have` is not `want`, day by day in the same order, or `want` is empty.
2. *dry*: it is not marked, and on some day no cell has present rain above 0.
3. *gap*: `strict` is 1 and some value is missing.
4. *area*: its grid does not reach the area on some side: west > area west, or north - ny × dy > area south, or west + nx × dx < area east, or north < area north. Equal edges are enough.
5. *usable*.

> **CHOICE, a dry day.** An interrupted download leaves days of 0. A true dry day in a small area looks the same and leads to a new download, which costs time only. The mark skips this test, and with it a missing day that was written as 0 (issue 91). With `strict` = 1 and missing values kept, no guess is needed.
>
> A grid with one column or row has its real width here. The code takes the width 0 for it (`gpu/rainfall_archive.py:86`).

This step is a result of its own. Steps 3 to 7 use step 1.

**Step 3. Rain and runoff of a watershed on a day.** For rain, a pixel has the value of its cell from step 1, and `M` if the cell is 0. For runoff it has its own value. Take the pixels with this `id`. With `gaps` = 1 and rain, put 0 for each missing value. For runoff a missing value is always left out. Let s be the sum and c the number of the present values. The mean is R(s, c), or `M` if c = 0. The order of the pixels, and any division of the map into tiles, changes nothing. Tiles are joined by adding the sums and the counts.

> **CHOICE, `gaps`.** 0 is right for a gap in the data. The code replaces it by 0 before the mean (`gpu/algorithms/tiled_timeseries.py:188`).
>
> Rain and runoff can be means over different pixels, as the runoff of land without soil or land cover is missing.

**Step 4. ET of a watershed in a period.** A period has the days from `first` up to, and without, `last`, with `first` < `last`.

- *Which grids.* Daily grids are allowed for a watershed if `each` = 1 and it is covered, or if `each` = 0 and all W watersheds are covered. If they are allowed, a day that has a daily grid is a *daily day*. All other days are *monthly days*.
- *Daily part*, if there is a daily day. Each of these days has the weight 1. A negative value is missing.
- *Monthly part*, if there is a monthly day. The weight of a month is the number of monthly days in it. If a month that is needed has no grid, the ET of the period is `M`. A negative value counts as 0 with `low` = 1, and is missing with `low` = 0.
- *Sum of a cell*, in each part. The sum of value × weight over its present values. It is missing if none is present, and with `gap` = 1 also if any is missing.
- *Zone*, in each part. If some cell of `centre` has a sum, take the cells of `centre` with a sum, each with factor 1. Otherwise, if some cell of `touched` has one, take the cells of `touched` with a sum, with factor 1, or with their `share` if `weight` = 1. Otherwise the part is `M`. Let S be the sum of sum × factor and w the sum of the factors. The part is R(86,400 × S, 10⁹ × w).
- *ET* is `plus` of the parts that there are.

`touched` is used only when no centre cell has a sum, whether there is no centre inside or all of them lack data. There is one rounding for each part, and none for a cell or a month.

> **CHOICE, `weight`.** ET cells of 0.1 degree have about 12,000 ha and a watershed about 1,000 ha. In Chintamani 103 of 114 have no centre. A cell that a watershed only grazes then counts as much as the one that holds nearly all of it. Published ET would move by up to 49 mm a year, and well depth by up to 2.45 m. The median is 0.19 m, with a median size of 5.46 m.
>
> **CHOICE, `each`.** The daily product starts near 21 degrees north. With 0, one watershed south of its edge moves all others of the same file to the monthly product. With 1, two neighbours can have different products.
>
> **CHOICE, `gap`.** With 0 a missing day counts as no ET (issue 397). With 1 the cell is left out, and others stand in for it.
>
> **CHOICE, `low`.** Dew can make ET negative, and the code sets it to 0 in monthly grids and to missing in daily ones. An earlier step may have filled it already (issue 158).

**Step 5. Year and balance.** For year i: P is `plus` of the daily rain and Q `plus` of the daily runoff of its days, E is the ET of the period from 1 July to the next 1 July. If one of the three is `M`, the change of storage is `M`. Otherwise it is P - Q - E. If P or Q is above 100,000,000, the input is refused.

> **CHOICE, a missing day** makes the year missing. The code counts a day that is not in the series as 0 (`local:785`).

**Step 6. Well depth of a year.** `M` if the change, `yield` or `known` is missing, if `yield` = 0, or if `known` < `part`. Otherwise R(10⁹ × change, `yield`), in µm. It is positive when water rises.

> **CHOICE, `part`.** Half, as in the local code. The Earth Engine code has no such rule and divides by the area of the whole watershed (issue 272).

**Step 7. Net change.** For each year i for which i + n - 1 is a year of the input: `plus` of the well depths of years i to i + n - 1. For 2017-18 and n = 5 the code calls it `Net2017_22`. With fewer than n years there is no figure. The depths are added as rounded.

**Refused.** The whole input, with no figures, if a count, date or value is outside its range, a list has the wrong length, or a day, month, hour or cell comes twice where that is not allowed. Missing data is never a reason to refuse.

## 4. Examples

All were worked out by [runs/examples_1.py](runs/examples_1.py). Arguments are `need` 24, `begin` 0, `strict` 0, `gaps` 0, `low` 1, `gap` 0, `weight` 0, `part` 5,000 and `n` 5, unless said. 3 mm a day is a flux of 34,722,222, called f.

1. *Rain.* 1,000 µm in each hour: 24,000. 0 in each hour: 0, which is not missing.
2. *A lost hour.* The same without hour 5: `M`. With `need` 20 or 23: 24,000.
3. *Begin.* 1,000 in the hours of day 0 and 5,000 in those of day 1, nothing later: 24,000 and 120,000. With `begin` 3: 36,000 and `M`.
4. *Archive.* Two days and six cells needed, area equal to the grid. Day 2 has only 0: *dry*, and *usable* if marked. Only day 1 is there, marked: *days*. Day 2 with rain in one cell and a gap in another: *usable*, with `strict` 1 *gap*. The same with an area one unit further west: *area*.
5. *Mean of a day.* Pixels with id 1, 1, 1, 2, 0, 3 and rain 10,000, `M`, 20,001, 0, 99, `M`. Watersheds 1 to 4: 15,001 (a half up), 0, `M`, `M`. With `gaps` 1: 10,000, 0, 0, `M`. Watershed 4 has no pixel.
6. *ET over a month's end.* One cell, 14 days from 1 July 2019, July = f: 42,000. From 29 July, with August = 2f: 3 days and 11 days, 75,000.
7. *Negative.* -5 in July, monthly: 0, and `M` with `low` 0. -5 on each day, daily: `M`.
8. *A cell without data* on 4 of 14 daily grids, else f: 30,000. With `gap` 1: `M`.
9. *Days without a grid.* 10 daily grids with f, 4 days without one, July = 2f: 54,000. Without a July grid: `M`.
10. *Zone.* Cells 0, 1, 2 with f, 2f, `M` in July. Centre 0, touched 0 and 1: 42,000. No centre, touched 0 and 1: 63,000. The same with `weight` 1 and shares of 900,000 and 100,000: 46,200. Centre 2, touched 0 and 2: 42,000. Centre and touched 2: `M`.
11. *Balance and well.* P 937,060, Q 112,350, E 732,776: change 91,934. Without Q: `M`. With yield 20,000,000 (2%) and all known: 4,596,700, that is 4.6 m. Change -91,934: -4,596,700. `known` 4,999: `M`, 5,000: 4,596,700. Yield 0: `M`. Change 0: 0.
12. *Net.* Depths 4,596,700, -2,326,450, -5,352,750, 7,507,500, 10,318,200, -10,526,750, `M`: 14,743,200, -380,250, `M`. There is no fourth figure.
13. *Rounding.* Change 1 with yield 666,666,667: 1. With 400,000,000 it is 2.5: 3, and for change -1: -2.

## 5. Points that were left open

Found by the author of the second program, and settled on 28 December 2026. They are part of the rule.

1. **A depth that is too large.** If the figure of step 6 is above 10,000,000,000 µm (10 km) or below -10,000,000,000, the well depth is `M`. So no depth and no sum of 20 depths can be equal to `M`. With change -1,000 and yield 1: `M`. With change 10,000 and yield 1,000: 10,000,000,000. With change 10,001 and yield 1,000: `M`.
2. **P or Q above 100,000,000** refuses the input whenever it is present, also if another of the three is missing.
3. **ET grids** of days or months outside the years of the input are allowed and not used. Each kind has 1 to 1,000,000 cells, also if it has no grid.
4. **`day 0`** is 1 July of a year from 1900 to 2100.
5. **An archive** has values from 0 to 10,000,000 µm, or `M`. Its grid and the area have whole numbers from -2,000,000,000 to 2,000,000,000, `dx` and `dy` are from 1 to 1,000,000,000, and `nx` and `ny` from 1 to 1,000,000, with nx × ny cells for each day. `have` and `want` have at most 20,000 days. An area with west above east or south above north is refused.
6. **A day that comes twice** in `have` and at the same places in `want` is accepted. Only the comparison day by day counts.
7. **Refused comes first.** An archive with a value out of range is refused, whatever step 2 would answer.
