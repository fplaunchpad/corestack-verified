# The gaps in a series of dates: the rule in words

For three calculations of CoRE Stack at revision `800ff992`: 37 fills the months of evapotranspiration, plant growth and NDVI from the months beside them, 84 the 16-day values of NDVI and radar by a straight line, and 229 those of NDVI for plantations. Draft of 29 December 2026. The rule is complete by itself. [rule_1.md](rule_1.md) says how such a series is made from images.

A line with **CHOICE** is a decision that the team should confirm. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does. [faults_1.md](faults_1.md) says what looks wrong.

The definition comes from the code alone, which names no source. A straight line between the dates before and after is a usual way to fill a series.

## 1. Numbers

- Every input is a whole number. Sums, products and quotients are exact. Rounding happens once, when an answer is given out. **Nearest** is the largest whole number that is at most v + 1/2, so a half goes up: 2.5 gives 3 and -2.5 gives -2.
- **Missing** is written `M`. It is a sign and no number, and no number may stand for it, as each number can be a value.
- **Scale.** An answer is given as nearest(v · `a` / `b`), with whole numbers `a` and `b` from 1 to 100,000. This holds for every value that is given out, also one that stays.
- **Refusals.** A question that is refused gets one name and nothing else. A range holds for all of the input, also for a part that has no effect on the answer. A word that is no choice of an argument, or lists of different length, make no question of this rule.
- A **day** is a whole number, from 0 to 84,005: the days since 1 January 1970, which is day 0. Day 84,005 is 31 December 2199.

## 2. The rule

**Input.** 1 to 1,000 dates as days, each later than the one before it, with a value from -10^9 to 10^9 or missing. `method`: `mean` with `before` and `after`, or `line` with `reach`, all three from 0 to 400 days. For `line` also `single`: `copy` or `none`. The arguments of the other method are not given and not looked at. The scale.

A series can come with *marks* of quality. Then every date has one, a whole number from 0 to 10, also a date without a value, and there is an argument `least` from 0 to 10. Before anything else, a value with a mark below `least` becomes missing. The mark of a date without a value changes no answer, but has to be in its range. Without marks there is no `least`.

**Rule.** For each date t on its own. A value is *known* when it is there after the marks were looked at and before anything is filled. So a filled value never fills another.

1. A known value stays: way 0.
2. `mean`: take the known values of the dates u with t - `before` ≤ u < t + `after`. Their mean, each with the same weight: way 1. If there is none, missing, reason 4.
3. `line`: let t1 be the latest date with a known value and t - `reach` ≤ t1 < t, and t2 the earliest with a known value and t < t2 ≤ t + `reach`, with the values v1 and v2.
   - Both: v1 + (v2 - v1) · (t - t1) / (t2 - t1), way 1.
   - Only t1: v1, way 2. Only t2: v2, way 3. With `single` = `none` these two are missing, reason 5.
   - Neither: missing, reason 4.

**Answer.** For each date the value with its scale or `M`, the way or the reason, and a number: for `mean` the number of values used, for `line` the days t2 - t1 between the two values, or the days to the only one. It is 0 for way 0 and for `M`. A value has a way, 0 to 3, and `M` has a reason, 4 or 5. They stand in one place.

**Refused**, the first that holds: 1. *Size*, the number of dates. 2. *Date*: a day outside its range, or not later than the one before it. 3. *Value*. 4. *Mark*: a mark or `least` outside its range, when there are marks. 5. *Reach*: `before`, `after` or `reach`, those of the method. 6. *Scale*, `a` or `b`.

A series of months has the dates "first day of the month + 15 days". Two neighbours are then 28 to 31 days apart, and the next but one at least 59. With 45 and 45 the rule therefore takes the month before and the month after, and no other. In this form the filling is proved in [native/water_use](../../../native/water_use/README.md). New are only the dates.

> **CHOICE, `single`.** *Code*: `copy`. At the ends of a series a value is then carried over up to 120 days, and nothing says so. We recommend `copy` for a chart, with the way beside it, and `none` where a trend is worked out.
>
> **CHOICE, which marks are dropped.** *Code*: 10 for a value of the pixel's own, and for one estimated from MODIS 8 when MODIS is good, 5 when it is marginal, 2 when there is snow, a cloud or nothing. It drops those that equal 2, which is `least` = 3.
>
> **CHOICE, `reach` in days of the dates.** *Code*: 120. A date of a composite is its first day, and its images lie up to 15 days after it.

## 3. The three calculations

| No. | Calculation | Series | Method and arguments of the code |
|---|---|---|---|
| 37 | gaps of months | 14 months from June, or the 12 from July when a finished stack is filled once more; dates "first day + 15" | `mean`, 45 and 45, no marks |
| 84 | gaps of NDVI | dates every 16 days, or 14 days | `line`, 120, `copy`, marks with `least` 3 |
| 84 | gaps of radar | dates every 16 days, each of the two bands on its own | `line`, 120, `copy`, no marks |
| 229 | gaps of NDVI, plantations | dates every 16 days | as 84 for NDVI |

With 14 months the first and the last are only there to fill July and June. In a stack of 12 months, July has only August beside it, and June only May. The unit is that of the series. A value that comes from another calculation is first rounded to a whole number of a unit. That moves a filled value by at most half of this unit.

*Compared.* The four functions of 84 and 229 and the one of 37 were run on Earth Engine with made-up series: 72 dates with 49 gaps, and 12 months of which 2 were gaps. All answers agree with the rule ([facts_4.py](runs/1/facts_4.py), [facts_5.py](runs/1/facts_5.py)).

## 4. Examples

Each was worked out by hand from the words and then by a program. An answer is value, way or reason, number.

1. Seven months from June 2022 with 45 and 45: 5 `M` 8 `M` `M` `M` 4 gives 5, 7 (6.5), 8, 8, `M`, 4, 4. The second has way 1 and number 2, the fourth way 1 and number 1, the fifth reason 4.
2. *Ends of the reach.* 9 on day 0. A gap on day 45 gets 9, and on day 46 nothing. A gap on day 0 gets nothing from a 9 on day 45, and gets it from one on day 44.
3. `line`, `reach` 120, days 0 16 32 48 64, values `M` 100 `M` `M` 220: 100 (3, 16), 100 (0, 0), 140 (1, 48), 180 (1, 48), 220 (0, 0). Days 0 16 32 with `M` 100 `M`: the last is 100 (2, 16). With `none` the first and the last are missing, reason 5.
4. Days 0 120 240 360 481, values 10 `M` 20 `M` 90: 10, 15 (1, 240), 20, 20 (2, 120), 90. The 90 is 121 days from its gap. Days 0 121 with 10 `M`: missing, reason 4.
5. Days 0 1 4, first value 0, a gap, last value 1, 2, -2, -6: 0 (0.25), 1 (0.5), 0 (-0.5), -1 (-1.5).
6. Values 5 6 7 8 with the marks 10 8 5 2: with `least` 3 the 8 is dropped, with `least` 6 the 7 and the 8. A mark of 3 with `least` 3 stays.

7. One date without a value: missing, reason 4. Two dates 16 and 16: refused, *Date*. A known value -1 stays -1. It is a value and not a sign for missing.
8. `mean` with `a` = 100, days 0 30 60, values 1 `M` 2: 100, 150 (1, 2), 200.
9. *Marks.* One date without a value and the mark 11, `least` 3: *Mark*. With the mark 0: `M`, reason 4. One date with the value 5, the mark 2 and `least` 3: `M`, reason 4.
10. *Two faults.* Dates 16 and 16 with the mark 11: *Date*.
11. *The other method.* `line` with `reach` 401: *Reach*. `mean` has no `reach`, and none is looked at.
12. *Scale of a value that stays.* 5 with `a` = 1 and `b` = 2: 3 (0, 0).

## 5. What a reader of the figures has to look at

1. *A filled value looks like a measured one.* It can lie on a line over up to 240 days, or be the copy of a value that is 120 days old. The number beside the way says it. One map with the number of filled dates in a year is cheap.
2. *A trend counts filled values as measurements.* They repeat or continue what is around them, so a test of the trend can find more than there is. Leave out ways 1 to 3, or say how many there are.
3. *A gap has a reason.* In the monsoon it is clouds, and then a crop is sown and grows. A line from June to October can miss a short crop.
4. *One-sided values at the end of a series* change when the next year is added.
5. *A filled month* counts in a yearly sum like the others. Filled twice, a value comes from two or three months away ([#993](https://github.com/fplaunchpad/core-stack-backend/issues/993)).
6. *An estimate from MODIS* with mark 5 or 8 stays and is not a gap here. It has the detail of 250 m and not of 30 m.
