# When the monsoon sets in, and how far the rain is from normal: the rule in words

For the drought layers of CoRE Stack at revision `d5cdc25d`. Draft of 28 December 2026. A decision that the team should confirm is marked **CHOICE**. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does. [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong.

| Section | Question | Entry |
|---|---|---|
| 2 | the monsoon region of a rain cell, and whether the cell is in India | 52 |
| 3 | the day on which the monsoon sets in, for a rain cell | 51 |
| 4 | the rain of four weeks against the normal, in percent | 53 |
| 5 | its class | 54 |
| 6 | the older onset, one date for a whole area | 50 |

Each section is a question of its own, with its own input and answer. Section 3 takes the answer of section 2, and section 5 that of section 4.

**What is new.** [native/onset](../../../native/onset/rule.md) proves the onset with the settings of the southern peninsula. Section 3 gives the same days there when no rain is missing, all cells are in India and there is a year before the season. New are the other six regions, a region without a test of the rain, cells outside India, missing rain, and a first year. [native/indices](../../../native/indices/rule.md) proves the rain and the normal of a week, and [native/drought](../../../native/drought/README.md) proves whether four weeks are scanty. New are the deviation from the daily rain, without rounding on the way, and the limit between normal and deficit.

## 1. Numbers

- Every input is a whole number, but for positions, which are exact fractions of a degree. Sums, products and quotients are exact. Rounding happens once, when a result is given out. All decisions are made on exact numbers.
- **Nearest** is the largest whole number that is at most v + 1/2. So a half goes up: 2.5 gives 3, and -2.5 gives -2. **Up** is the smallest whole number that is at least v.
- **Rain** is in whole micrometres a day, 0 to 2,000,000. **-1 is missing rain.**
- **A deviation** is given in hundredths of a percent. **-1,000,000 is a missing deviation**, as in the proved block. No other deviation is below -10,000.
- **The rain grid** has 20 cells to a degree. Row 0 is at 50° north and column 0 at 180° west. The centre of row r and column c is at 50 - (2r + 1)/40 degrees north and (2c + 1)/40 - 180 degrees east. A *part* of the grid is its first row and column, `row` and `col`, and its size, `down` and `across`. The cells of a part are listed row by row from the north, each row from the west.
- **Days for the onset.** 7 May is day 0 and 31 August is day 116, in every year. 22 May is day 15. The day of the year, counted from 1, is 127 + d, or 128 + d in a leap year. A leap year is divisible by 4, and not by 100 unless by 400.
- **Standard week** of day d: 19 + the whole part of d / 7. So 7 May to 13 May is week 19, and 27 August to 2 September is week 35.

**Refusals.** Each section has a list of reasons. They are looked at in the order of the list, and the first that holds is the answer. There are no figures then. Missing rain is never a reason, except in section 6.

## 2. The region of a rain cell

**Input.** A part of the rain grid. For each of its cells `land`, 1 or 0: whether the rain product has a value there. A list of areas, each an outline with a region code from 0 to 7. A list of outlines that make up the mainland of India.

An outline is a list of parts, and a part is a list of rings. A point is in a ring when a ray from it to the east crosses an odd number of edges. An edge counts when exactly one of its ends is strictly north of the ray, and it passes strictly east of the point. A point is in a part when it is in an odd number of its rings, and in the outline when it is in at least one part. So a centre on a west or south side is in, and one on an east or north side is out. This is the definition of [native/outline](../../../native/outline/README.md). A ring with fewer than 3 corners is not refused, and holds no point.

**Codes.** 1 central, 2 east, 3 northwest, 4 southern peninsula, 5 northeast, 6 Jammu and Kashmir, 7 Ladakh. An area with code 0 has no region, and is as if it were not in the list. In the code the areas are tehsils, and the code comes from the name of the state, without spaces around it and in capital letters:

| Code | States and territories |
|---|---|
| 1 | Chhattisgarh, Dadra and Nagar Haveli and Daman and Diu, Goa, Gujarat, Madhya Pradesh, Maharashtra, Odisha |
| 2 | Bihar, Jharkhand, West Bengal |
| 3 | Chandigarh, Delhi, Haryana, Himachal Pradesh, Punjab, Rajasthan, Uttar Pradesh, Uttarakhand |
| 4 | Andhra Pradesh, Karnataka, Kerala, Puducherry, Tamil Nadu, Telangana, Andaman and Nicobar, Lakshadweep |
| 5 | Arunachal Pradesh, Assam, Manipur, Meghalaya, Mizoram, Nagaland, Sikkim, Tripura |
| 6 | Jammu and Kashmir |
| 7 | Ladakh |

A name that is in no line has code 0. The rule takes the code as input, so the spelling of the file is left to whoever reads it.

**Rule.**

1. A cell whose centre is in one or more areas with a code from 1 to 7 has the code of the last of them in the list.
2. Any other cell takes the code of the nearest cell that has one by step 1, on land or not. The distance is counted in cells: the square of the rows between them plus the square of the columns. Among equals it is the one furthest north, and in one row the one furthest west.
3. A cell with `land` 0 then gets region 0.

**Whether a cell is in India:** `land` is 1 and its centre is in at least one outline of the mainland. This does not depend on the region.

**Answer.** For each cell its region, 0 to 7, and 1 or 0 for India.

**Refused:** 1. *Place*: `row` or `col` below 0, `down` or `across` not from 1 to 1,000, or the part beyond row 3,999 or column 7,199 (so `row` + `down` above 4,000 or `col` + `across` above 7,200). 2. *Land*: not one value of 0 or 1 for each cell. 3. *Code*: a code not from 0 to 7. 4. *Corner*: x not from -180 to 180 or y not from -90 to 90, in either list. 5. *No region*: step 1 gives no cell a code. An empty list of the mainland is not refused. No cell is in India then.

> **CHOICE, the nearest region.** *Code*: the same, but it does not say which among equals. A cell in Pakistan, Nepal or Bangladesh has a region too. Cells get narrower to the north, so the nearest in cells is not always the nearest on the ground.
>
> **CHOICE, disputed areas.** *Code*: two disputed names have the region of their state (Madhya Pradesh, West Bengal). All other disputed areas take the nearest region.
>
> **CHOICE, two areas on one cell.** *Code*: the last one.

**Examples**, on the part `row` 740, `col` 5,140, `down` 3, `across` 4. Its north-west corner is 77° E, 13° N.

1. Code 4 on the first cell, code 1 on the last, code 0 on the other three cells of row 0. All are land but the last cell. The mainland is the first three columns. Regions: 4 4 4 1 / 4 4 1 1 / 4 1 1 0. The third cell of row 0 is nearer to the first cell, with a square of 4 against 5. The last cell is not land. India: 1 1 1 0 in each row.
2. Code 4 on all cells, and after it code 1 on the first two columns: 1 1 4 4 in each row.
3. An area with its sides half a cell inside, from column 0.5 to 2.5 and row 0.5 to 2.5, all through centres: it holds columns 0 and 1 of rows 1 and 2.
4. Only an area with code 0: refused, *No region*.
5. Ties, all land. One row of three cells, code 4 on the first and code 1 on the third: 4 4 1, the west one wins. One column, code 1 in the north and code 4 in the south: 1 1 4. Two rows of two, code 4 on the north-east cell and code 1 on the south-west one: 4 4 / 1 4, the north one wins.

## 3. The onset for a rain cell

**Input.** A part of the rain grid with the regions and marks for India of section 2. The number of years `Y`, the first of them 1981. For each year and each of the 117 days the rain of each cell, and the rain at the 12 stations of Kerala, always in one order. The question is about one year, the *season*, and all cells. Years are counted from 1981 without a gap, and all years before the season are used. Years after it are not looked at, except for the refusals.

**The settings of a region.**

| Region | `limit`, µm a day | `speed`, quarter degrees a day | `margin`, days |
|---|---|---|---|
| 1 central | 2,500 | 3 | 3 |
| 2 east | 5,000 | 4 | 0 |
| 3 northwest | 1,000 | 3 | 3 |
| 4 southern peninsula | 500 | 2 | 5 |
| 5 northeast | 500 | 8 | 5 |
| 6 Jammu and Kashmir | 1,000 | 3 | 3 |
| 7 Ladakh | none | 3 | 0 |

The table is an argument. `limit` none means that there is no test of the rain.

**Step 1. The Kerala day `K` of a year.** A day is wet in Kerala when at least 6 of the 12 stations have 15,000 or more. A missing value does not count. `K` is the first day from day 15 on that is wet and whose day before is wet. So the first day of the pair may be day 14, 21 May. It is one day for all cells. A year without such a day by day 116 is refused.

**Step 2. The way north.** With the latitude `n` of the centre of the cell and v its `speed`: `T` = the larger of 0 and (n - 10) / (v / 4) days. For row r this is (1,599 - 2r) / (10 v), when that is above 0. It is not rounded here.

**Step 3. A wet day for a cell.** Take the cells in the box of 21 by 21 cells around it, 10 to each side, that lie in the part and are in India. The cell itself counts only if it is in India. There are m of them. The day is wet when m > 0 and the sum of their rain is at least `limit` times m. Missing rain counts as 0, and the cell still counts in m.

**Step 4. The search from an earliest day e**, a whole number:

| The first that holds | Day | Mark |
|---|---|---|
| there is no `limit` | the smaller of e and 116 | 2, no test |
| e is above 116 | 116 | 3, no rain |
| there is a wet day from day e on, to day 116, whose day before is wet | the first such day | 1, rain |
| otherwise | e | 3, no rain |

Only the second day of the pair has to be from day e on.

**Step 5. The usual lag `U` of the season.** For each year before the season the *lag* is the day of step 4 from e = up(`K` + `T`), less `K`, all with the `K` and the rain of that year. `U` is the median of these lags: with an odd number of years the middle one, with an even number the mean of the two in the middle, so it can end in a half. Without a year before the season it is 0.

**Step 6. The onset.** e = up(`K` + the largest of `T`, `U` - `margin` and 0), rounded once. The onset is the day of step 4 from e.

**Answer.** `K` once. For each cell with a region: e, the day, its standard week, and the mark. For a cell with region 0: nothing. e can be above 116.

**The onset of a watershed** is the median of the days of its pixels, by section 3 of [rule_2.md](rule_2.md). The lower of the two in the middle is taken there.

**What each input changes.** Only the marks for India say which cells are in a box. The region of a cell says which settings it has, and not whether its rain counts for its neighbours. `margin` has no effect in the first year. `limit` has no effect on e of the first year.

**Refused:** 1. *Years*: `Y` not from 1 to 120, or the season not one of them. 2. *Place*: as in section 2. 3. *Cells*: not one region from 0 to 7 and one mark 0 or 1 for each cell, or a mark 1 with region 0. 4. *Table*: not 7 lines, or a `limit` not from 1 to 1,000,000 or none, a `speed` not from 1 to 40, a `margin` not from 0 to 60. 5. *Days*: a year without 117 lists of rain, one number for each cell, or without 117 lists of 12 stations. 6. *Values*: rain not from -1 to 2,000,000. 7. *Kerala*: a year without a Kerala day, whichever of the `Y` years it is.

> **CHOICE, missing rain is 0.** *Code*: the same. We believe that the rain product has gaps only over the sea. A cell counts as in India only where it has a value on 1 January 1981.
>
> **CHOICE, only cells in India count.** *Code*: the same. Beyond the border there is rain data, and it is not used.
>
> **CHOICE, the mark when e is above 116.** *Code*: rain if 30 and 31 August are wet. Here no rain, as in [native/onset](../../../native/onset/rule.md), because no day from e on was looked at. The day is the same.
>
> **CHOICE, a year without a Kerala day.** *Code*: stops with an error, also for a season that does not need it.
>
> **CHOICE, a lag of a year without rain** counts as a lag. *Code*: the same. So a place that often has no pair by 31 August gets a usual lag near its way north.

**Examples.** One cell in row 740, 12.975° N, in the southern peninsula and in India. The stations are wet from day 14 on unless said.

1. *Kerala.* Wet from day 14 on: `K` = 15. Wet on days 13 and 14 only: refused, *Kerala*.
2. *The way north.* (1,599 - 1,480) / 20 = 5.95 days. So e = up(20.95) = 21, 28 May. With 500 µm on each day from day 30 on: day 31, week 23, mark 1.
3. *A pair across e.* 500 µm on days 20 and 21 only: day 21, week 22, mark 1.
4. *Just too dry.* 499 µm on all days: day 21, mark 3. With 500: mark 1.
5. *Ladakh*, row 320, 33.975° N: `T` = 959 / 30 = 31.97, e = 47. Day 47, week 25, mark 2, whatever the rain.
6. *Usual lag.* Three years with rain from day 40, 45 and 20 on. The lags of the first two are 26 and 31. `U` = 28.5. In the third e = up(15 + 28.5 - 5) = up(38.5) = 39. Day 39, week 24, mark 1.
7. *Very late.* The stations are wet on days 113 and 114 only, so `K` = 114 and e = 120. Day 116, week 35, mark 3, also with rain on all days. In region 7: e = 118, day 116, mark 2.
8. *Beside the sea.* Three cells in a row, all in region 4, with 1,000, missing and 9,000 µm on each day. The first two are in India. For the first cell m = 2 and the sum is 1,000: wet, mark 1. The third cell does not count.

## 4. The deviation of the rain

**Input.** A *window* of 28 days, four weeks of seven days. In the drought layers it is window w, for w from 19 to 40, and starts 7(w - 19) days after 7 May. It has the same dates in every year. One season and one or more past years. A list of rain cells with their `weight`, the number of pixels of the watershed in each. For each cell the 28 daily numbers of the season and of each past year. For a single rain cell the list has one line, and its weight has no effect.

*Which past years.* All from 1981 to the year before the season. This is the caller's choice, and the rule uses each year that it is given once.

**Rule** with `mean` = `totals`:

1. For each cell and each of the four weeks: the rain of the season is the sum of the seven days, missing when one day is missing. The normal is the mean, over all past years, of the same sum. It is missing when one day of one year is missing.
2. For each week: the rain of the watershed is the mean of the cells by weight. With `gaps` = `skip`, over the cells where it is not missing. It is missing when there are none. With `gaps` = `strict`, it is missing when one cell is. The normal goes by the same words on its own, so the two may be over different cells.
3. `A` is the sum of the rain of the four weeks, and `N` that of the four normals. Each is missing when one of its weeks is.
4. The deviation is q = 100 (`A` - `N`) / `N`. It is missing when `A` or `N` is missing or `N` = 0.

With `mean` = `ratios`: for each cell on its own q is worked out by steps 1, 3 and 4. The result is the mean by weight of the q that are not missing. It is missing when there are none, or with `strict` when one is.

**Answer.** The nearest whole number to 100 q, or -1,000,000 when q is missing. Section 5 takes the exact q.

**Refused:** 1. *Years*: not from 1 to 120 past years. 2. *Cells*: not from 1 to 100,000 cells, or a weight not from 1 to 1,000,000. 3. *Days*: for a cell not one list for the season and one for each past year, or a list without 28 numbers. 4. *Values*: rain not from -1 to 2,000,000.

> **CHOICE, `mean`.** *Code*, local: `totals`. *Code*, Earth Engine: `ratios`, on 29 days from the onset on. A cell with little normal rain counts as much there as one with a lot. We recommend `totals`.
>
> **CHOICE, `gaps`.** *Code*, local: `skip`. The proved weekly rain has `strict`. The two differ only for a watershed with some cells that have data and some that do not, as can be at the coast.
>
> With `skip` the rain of the season and the normal can be over different cells, when a cell has a gap in one and not in the other. Example 6 gives -50 percent, although the one cell with data had its normal rain. A cell in the sea is missing in all years, and then the two are over the same cells. For data with other gaps we recommend `strict`, or to leave such a cell out of both.
>
> **CHOICE, a normal of 0** gives no deviation, also when it rains. *Code*, local: the same.
>
> **CHOICE, missing.** *Code*, Earth Engine: a missing deviation becomes 0, which reads as normal rain ([#177](https://github.com/fplaunchpad/core-stack-backend/issues/177)). Here it stays missing.

## 5. The class of the deviation

| Class | `limits` = `manual` | `limits` = `older` |
|---|---|---|
| -1, not known | q is missing | q is missing |
| 0, normal | q ≥ -19 | q ≥ -19 |
| 1, deficit | -60 < q < -19 | -59 ≤ q < -19 |
| 2, scanty | q ≤ -60 | q < -59 |

It is decided on the exact q, and not on the rounded number. There is no class for too much rain: q = 150 is normal. With `manual`, class 2 is `scanty` of [native/drought](../../../native/drought/drought_spec.ml).

> **CHOICE, `limits`.** *Code*: `manual` in the local layers, `older` on Earth Engine ([#172](https://github.com/fplaunchpad/core-stack-backend/issues/172)). We recommend `manual`.
>
> **CHOICE, -19.** The older table has whole percent, normal to -19 and deficit from -20. The code and its guide put everything below -19 in deficit, so -19.5 is a deficit.

**Examples** for sections 4 and 5. Unless said there is one cell and one past year, and all the rain is on the first day.

1. Normal 100. Rain 81: -1,900, class 0. Rain 80: -2,000, class 1. Rain 41: -5,900, class 1 with both limits. Rain 40: -6,000, class 2 with both. Rain 0: -10,000, class 2. Rain 250: 15,000, class 0.
2. Normal 1,000 and rain 405: -5,950. Class 1 with `manual`, 2 with `older`.
3. *Rounded onto the limit.* Normal 1,999,997 and rain 799,999: the number is -6,000 and the class 1, as q is just above -60.
4. *A mean that is no whole number.* Three past years with 1, 0 and 1: `N` = 2/3. Rain 1: 5,000.
5. *Two cells* of weight 1 with normals 100 and 300 and rain 100 and 0. `totals`: `A` = 50, `N` = 200, so -7,500, class 2. `ratios`: the mean of 0 and -100, so -5,000, class 1.
6. *A gap.* As in 5, but the second cell has no value on the first day of the season. `skip`: the first week has the rain of one cell, 100, and `N` is still 200, so -5,000. `strict`: missing. `ratios` with `skip`: 0.
7. Normal 0 and rain 5: missing, class -1.

## 6. The older onset, for an area

One date for a whole tehsil, from the mean course of the rain in a large box around it. It is the rule of the Earth Engine layers.

**Step 1. The zone.** There are five boxes, in this order. A box is the area between its limits in degrees.

| | West | South | East | North | `percent` |
|---|---|---|---|---|---|
| 1 northern | 69.17606600131256 | 26.132493256032653 | 82.09598787631256 | 37.50688033728282 | 75 |
| 2 western | 67.68192537631256 | 18.36801791110178 | 76.00956209506256 | 26.148475498372616 | 75 |
| 3 central | 76.0413365622055 | 18.346936996159776 | 82.0398717184555 | 26.089074629747927 | 69 |
| 4 eastern | 82.15028471689531 | 18.390939094394867 | 99.33290190439531 | 30.784246603238188 | 65 |
| 5 southern | 72.28204341674216 | 7.596336766662568 | 84.43292232299216 | 18.348999397274717 | 50 |

The input is an outline, with *in the outline* as in section 2. For each box take the area of the points that are in both, in square degrees, exactly. `pick` = `first`: the first box with an area above 0. `pick` = `largest`: the box with the largest area, the first among equals. A border alone has no area. The answer is the number of the box, 1 to 5. The table is an argument, with 1 to 20 lines.

**Refused:** 1. *Corner*: out of range as in section 2. 2. *Table*: no line or more than 20, west not below east, south not below north, or `percent` not from 0 to 100. 3. *No zone*: no box has an area above 0.

> **CHOICE, `pick`.** *Code*: `first`. We recommend `largest` ([#166](https://github.com/fplaunchpad/core-stack-backend/issues/166)).
>
> **CHOICE, no zone.** *Code*: the northern zone. This is the case on the Andaman and Nicobar Islands, and in the narrow gaps between the boxes (fault 3).

**Step 2. The day.** Input: the years from 1981 to the season without a gap, and for each day of each year the rain of the whole zone, from 0 to 10^12 in any one unit. A year has 365 or 366 numbers. The days of a year are counted from 1. `percent` comes from step 1.

1. *Bins.* There are 52, numbered i = 0 to 51. With `bins` = `eight` bin i has the days 7i to 7i + 7, both included. There is no day 0, so bin 0 has 7 days and the others 8, and the last day of a bin is also the first of the next. With `bins` = `seven` it has the days 7i + 1 to 7i + 7. Day 365 and day 366 are in no bin.
2. `W_i` is the sum over the days of bin i, over all years. With `own` = 1 the season is one of the years, with `own` = 0 it is left out. A sum does here for the mean, as only the order matters.
3. *The limit* `L` is the percentile `percent` of the 52 numbers `W_i`. Put them in order, s_1 ≤ ... ≤ s_52. With `rank` = `line`: let h = `percent` · 51 / 100 and k its whole part. `L` = s_(k+1) + (h - k)(s_(k+2) - s_(k+1)), and s_52 when k = 51. It is not rounded. With `rank` = `step`: `L` = s_j with j = up(`percent` · 52 / 100), and at least 1.
4. *The bin of the onset* is the first i from 18 to 51 with `W_i` ≥ `L`. If there is none it is 18, and `passed` is 0. Otherwise `passed` is 1.
5. *The day.* Take the rain of the season on the six days 7i + 1 to 7i + 6: x_1 to x_6. Let j be the first from 1 to 5 with x_(j+1) > x_j. If there is one, `rose` is 1, and the onset is day 7i + j with `day` = `before`, and day 7i + j + 1 with `day` = `on`. If there is none, `rose` is 0 and the onset is day 7i + 1.

**Answer.** i, the day of the year, `passed` and `rose`. The date is the day of the year in the year of the season, so it is one day earlier in the calendar in a leap year for the same number.

**Refused:** 1. *Years*: not from 1 to 120, or only one with `own` 0. 2. *Percent*: not from 0 to 100. 3. *Days*: a year without 365 numbers, or 366 in a leap year. 4. *Values*: a number not from 0 to 10^12. So a missing day is refused here.

> **CHOICE, this rule at all.** The bin comes from all years together. So the onset stays in the same week in nearly every year ([#40](https://github.com/fplaunchpad/core-stack-backend/issues/40)). We recommend section 3.
>
> **CHOICE, `rank`.** We do not know which one Earth Engine takes. It matters only when the limit falls between two of the 52 numbers and changes which week is first.
>
> **CHOICE, `bins`, `day`, `own`.** *Code*: `eight`, `before`, 1. With these the onset is the day *before* the rain rises, and a rise on the seventh day is not seen (fault 3). We would take `seven`, `on` and 0.

**Examples.**

1. A box from 82 to 82.5° E and 26.5 to 26.9° N: zone 1 with `first`, 4 with `largest`. From 74 to 74.4° E and 25.8 to 26.15° N: 1 and 2. From 92 to 93° E and 11 to 12° N: refused, *No zone*.
2. *Percentiles* of 5, 3, 1, 2, 4, with 5 in place of 52. At 0, 50, 69 and 100 percent `line` gives 1, 3, 3.76 and 5, `step` gives 1, 3, 4 and 5.
3. Two years, 1981 and 1982, `percent` 75. In 1981 the rain is 1,100 on days 154 to 161, 1,000 on days 162 to 300, else 0. In 1982 it is 1 from day t to day 300, else 0. All give i = 22 and `passed` 1. For t = 155 the onset is day 155 and `rose` is 0, as it rained on all six days. For t = 158 it is day 157 and `rose` 1. For t = 161 it is day 155 and `rose` 0. With `day` = `on` and t = 158 it is day 158. With `bins` = `seven` and t = 158 nothing changes.
4. One year with 9 on days 1 to 49 and `percent` 95: no bin from 18 on reaches the limit. i = 18, day 127, `passed` 0, `rose` 0.
5. No rain at all: `L` = 0, so bin 18 reaches it. Day 127, `passed` 1, `rose` 0.

## 7. Points made explicit

The second program found these places open.

1. *The part of the grid* belongs to the question. The nearest region is looked for in the part only, and the box of section 3 is cut at its edge. Another part can give other answers for the same cell. The box needs 10 cells more on each side. For the nearest region no margin is certain to be enough.
2. *`ratios` with `strict`*: one cell with a normal of 0 has no q, and then the answer is missing.
3. *No bin reaches the limit* (section 6, step 5): the rise is looked for in bin 18 as in any other, so the day can be 127 to 132.
4. *`day` = `on` without a rise* gives day 7i + 1, as `before` does.
5. *Values without effect* are checked and refused all the same: corners of an area with code 0, and rain of the years after the season.
6. *Lists that do not fit*: in section 3 a number of years of rain or of stations that is not `Y` is refused as *Days*, and in section 4 a cell without `P` past years too.
7. *Rows beyond 90° south* are accepted: 4,000 rows from 50° north go further than the pole. No area lies there.
8. A number that is not whole is refused by the reason for that number. The exact q is given beside the class.
9. *The season in section 6* is the last of the years.
