# Rules

## 1. Numbers

- Every input is a whole number, but for positions, which are exact fractions of a degree. Sums, products and quotients are exact. Rounding happens once, when a result is given out. All decisions are made on exact numbers.
- **Nearest** is the largest whole number that is at most v + 1/2. So a half goes up: 2.5 gives 3, and -2.5 gives -2. **Up** is the smallest whole number that is at least v.
- **Rain** is in whole micrometres a day, 0 to 2,000,000. **-1 is missing rain.**
- **A deviation** is given in hundredths of a percent. **-1,000,000 is a missing deviation**, as in the proved block. No other deviation is below -10,000.
- **The rain grid** has 20 cells to a degree. Row 0 is at 50° north and column 0 at 180° west. The centre of row r and column c is at 50 - (2r + 1)/40 degrees north and (2c + 1)/40 - 180 degrees east. A *part* of the grid is its first row and column, `row` and `col`, and its size, `down` and `across`. The cells of a part are listed row by row from the north, each row from the west.
- **Days for the onset.** 7 May is day 0 and 31 August is day 116, in every year. 22 May is day 15. The day of the year, counted from 1, is 127 + d, or 128 + d in a leap year. A leap year is divisible by 4, and not by 100 unless by 400.
- **Standard week** of day d: 19 + the whole part of d / 7. So 7 May to 13 May is week 19, and 27 August to 2 September is week 35.

**Refusals.** Each section has a list of reasons. They are looked at in the order of the list, and the first that holds is the answer. There are no figures then. Missing rain is never a reason, except in section 6.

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

**Refused:** 1. *Years*: not from 1 to 120 past years. 2. *Cells*: not from 1 to 100,000 cells, or a weight not from 1 to 1,000,000. 3. *Days*: not 28 numbers for a cell and year. 4. *Values*: rain not from -1 to 2,000,000.


## 5. The class of the deviation

| Class | `limits` = `manual` | `limits` = `older` |
|---|---|---|
| -1, not known | q is missing | q is missing |
| 0, normal | q ≥ -19 | q ≥ -19 |
| 1, deficit | -60 < q < -19 | -59 ≤ q < -19 |
| 2, scanty | q ≤ -60 | q < -59 |

It is decided on the exact q, and not on the rounded number. There is no class for too much rain: q = 150 is normal. With `manual`, class 2 is `scanty` of [native/drought](../../../native/drought/drought_spec.ml).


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

**Step 2. The day.** Input: the years from 1981 to the season without a gap, and for each day of each year the rain of the whole zone, from 0 to 10^12 in any one unit. A year has 365 or 366 numbers. The days of a year are counted from 1. `percent` comes from step 1.

1. *Bins.* There are 52, numbered i = 0 to 51. With `bins` = `eight` bin i has the days 7i to 7i + 7, both included. There is no day 0, so bin 0 has 7 days and the others 8, and the last day of a bin is also the first of the next. With `bins` = `seven` it has the days 7i + 1 to 7i + 7. Day 365 and day 366 are in no bin.
2. `W_i` is the sum over the days of bin i, over all years. With `own` = 1 the season is one of the years, with `own` = 0 it is left out. A sum does here for the mean, as only the order matters.
3. *The limit* `L` is the percentile `percent` of the 52 numbers `W_i`. Put them in order, s_1 ≤ ... ≤ s_52. With `rank` = `line`: let h = `percent` · 51 / 100 and k its whole part. `L` = s_(k+1) + (h - k)(s_(k+2) - s_(k+1)), and s_52 when k = 51. It is not rounded. With `rank` = `step`: `L` = s_j with j = up(`percent` · 52 / 100), and at least 1.
4. *The bin of the onset* is the first i from 18 to 51 with `W_i` ≥ `L`. If there is none it is 18, and `passed` is 0. Otherwise `passed` is 1.
5. *The day.* Take the rain of the season on the six days 7i + 1 to 7i + 6: x_1 to x_6. Let j be the first from 1 to 5 with x_(j+1) > x_j. If there is one, `rose` is 1, and the onset is day 7i + j with `day` = `before`, and day 7i + j + 1 with `day` = `on`. If there is none, `rose` is 0 and the onset is day 7i + 1.

**Answer.** i, the day of the year, `passed` and `rose`. The date is the day of the year in the year of the season, so it is one day earlier in the calendar in a leap year for the same number.

**Refused:** 1. *Years*: not from 1 to 120, or only one with `own` 0. 2. *Percent*: not from 0 to 100. 3. *Days*: a year without 365 numbers, or 366 in a leap year. 4. *Values*: a number not from 0 to 10^12. So a missing day is refused here.


**Examples.**

1. A box from 82 to 82.5° E and 26.5 to 26.9° N: zone 1 with `first`, 4 with `largest`. From 74 to 74.4° E and 25.8 to 26.15° N: 1 and 2. From 92 to 93° E and 11 to 12° N: refused, *No zone*.
2. *Percentiles* of 5, 3, 1, 2, 4, with 5 in place of 52. At 0, 50, 69 and 100 percent `line` gives 1, 3, 3.76 and 5, `step` gives 1, 3, 4 and 5.
3. Two years, 1981 and 1982, `percent` 75. In 1981 the rain is 1,100 on days 154 to 161, 1,000 on days 162 to 300, else 0. In 1982 it is 1 from day t to day 300, else 0. All give i = 22 and `passed` 1. For t = 155 the onset is day 155 and `rose` is 0, as it rained on all six days. For t = 158 it is day 157 and `rose` 1. For t = 161 it is day 155 and `rose` 0. With `day` = `on` and t = 158 it is day 158. With `bins` = `seven` and t = 158 nothing changes.
4. One year with 9 on days 1 to 49 and `percent` 95: no bin from 18 on reaches the limit. i = 18, day 127, `passed` 0, `rose` 0.
5. No rain at all: `L` = 0, so bin 18 reaches it. Day 127, `passed` 1, `rose` 0.
