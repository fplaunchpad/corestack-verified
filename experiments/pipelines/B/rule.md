# Pipeline B: indicators of the reports, with trends

The rule in words, for revision `d5cdc25d` of CoRE Stack. Draft of 27 December 2026. A decision that the team or KC has to confirm is marked **CHOICE**. Where two answers are plausible, it is an argument of the calculation. `mws_indicators.py` and `utils.py` are in `stats_generator/`, `gen_mws_report.py` is in `dpr/`.

The calculation takes the yearly figures of one watershed and gives its indicators: means over the years, trends with a slope, the share of rain that falls in kharif, the shares of land with one, two and three crops, the drought figures, the range of the monsoon onset, and a summary of its NDVI. Watersheds do not affect each other.

## 1. Numbers and rounding

- Every input and result is a whole number.
- **`M` = -1,000,000,000,000 stands for a missing value**, in inputs and results. No real value is that small. Rain, storage and NDVI can be negative or 0, so neither -1 nor 0 can mean missing. A value that is `M` is *missing*, any other is *present*.
- `R(a, b)`, for b > 0, is a / b rounded to the nearest whole number, a half up, also for negative a: the largest whole number that is at most a / b + 1/2. So R(1, 2) = 1, R(7, 2) = 4, R(-7, 2) = -3 and R(1, 3) = 0.
- The formulas are meant in exact arithmetic.

**CHOICE, rounding.** The code rounds the yearly figures to two decimals when it writes the workbook (`utils.py:3174`), calculates from these, and rounds means to four decimals. Here the inputs keep three to six decimals, as in section 2, and each result is rounded once. In Chintamani the early rounding moves the mean of cropping intensity by up to 0.0031, its slope by up to 0.0059 a year, and a share of land by up to 0.001 percentage points. It also makes values equal that are not: in 40 of 114 watersheds, two years of cropping intensity. No trend changes there.

## 2. Inputs

`n` years in a row, 1 to 100, oldest first, numbered 1 to n. A year goes from 1 July to 30 June. A year that a layer does not have is given as missing. It is not left out, because the slope needs the distance between years.

| Input | Unit | Number | Range, or `M` |
|---|---|---|---|
| `rain`, rain of the year | thousandths of a mm | n | 0 to 100,000,000 |
| `kharif`, rain of July to October | thousandths of a mm | n | 0 to 100,000,000 |
| `runoff` | thousandths of a mm | n | 0 to 100,000,000 |
| `storage`, change of groundwater storage in the year | thousandths of a mm | n | -100,000,000 to 100,000,000 |
| `intensity`, crops per year | ten-thousandths | n | 0 to 30,000 |
| `one`, `two`, `three`, land with one, two and three crops | cm² | n each | 0 to 10^14 |
| `farmland`, land that had a crop in any of the years | cm² | 1 | 0 to 10^14 |
| `labels`, drought class of each week of the season | none 0, mild 1, moderate 2, severe 3 | n lists of 0 to 53 | any whole number |
| `spell`, longest dry spell of the season | weeks | n | 0 to 53 |
| `onset`, first day of the monsoon | month and day | n | see below |
| `ndvi`, one value every 14 days | millionths | `k`, 0 to 260 | -1,000,000 to 1,000,000 |
| `season`, year that each date of `ndvi` belongs to | year number | `k` | 1 to n, never falling |

An onset is `M`, or a month from 3 to 12 with a day that this month has in a year without 29 February. The year of a date of `ndvi` is the one that holds the first of its 14 days. `season` is never missing.

Published figures are converted to these units by rounding to the nearest, a half up. Nothing checks that `kharif` is at most `rain`, that crop areas are within `farmland`, or that the intensity agrees with the areas. Layers that were extended can break the second.

**Arguments.**

| | Range | Meaning | The code |
|---|---|---|---|
| `least` | 1 to 100 | years that must be present for a mean, a ratio or a drought figure | 1 |
| `drop` | 0 to 99 | last years left out of the trend of cropping intensity | 3, and 0 in the report |
| `crit` | 0 to 10^9 | square of the limit of the test, times 10^8 | 384,145,882, for 5% |
| `level` | 0 or 1 | trend of groundwater: 0 from the change of each year, 1 from the running total | 0 in effect, 1 is described |
| `weeks` | 1 to 53 | moderate and severe weeks that make a drought year | 5 |
| `sure` | 0 or 1 | 1: a drought category only if the missing years cannot change it | 0 |
| `peak` | 0 or 1 | 0: most severe weeks plus most moderate weeks, 1: the worst single year | 0 |
| `by` | 0 or 1 | trend of NDVI: 0 from every date, 1 from yearly means | 0 |
| `dates` | 1 to 27 | dates that must be present for a yearly mean of NDVI | no such rule. 20 is our proposal |

## 3. The three tools

Each takes a list of numbers, some of which may be missing. The place of a value in the list is its time, one step apart from the next.

### 3a. Mean

`mean(x, least)`: let c be the number of present values and s their sum. If c = 0 or c < least, the result is `M`. Otherwise it is `R(s, c)`.

> **CHOICE, missing years.** A missing year counts neither in the sum nor in the divisor. The code differs from one indicator to the next. For rain and runoff it leaves the year out of the sum and keeps it in the divisor (`mws_indicators.py:315`, `857`), so the mean is too low. For cropping it takes 0 (`mws_indicators.py:343`). For storage it does what is said here (`mws_indicators.py:1654`).
>
> **CHOICE, `least`.** One year is enough in the code. Means of two watersheds can then be of different years. Alternative: the same years for all.

### 3b. Trend

This is the test of Mann and Kendall, with the correction for ties and for continuity, as `original_test` of the library pymannkendall 1.4.3 calculates it, but decided in whole numbers.

Let `v1 ... vc` be the present values in order, without the missing ones.

- **S** = the number of pairs i < j with vj > vi, less the number of pairs i < j with vj < vi. Equal values count 0.
- **V** = c(c - 1)(2c + 5) - the sum of t(t - 1)(2t + 5) over the groups of equal values, where t is the size of the group. A value that occurs once adds 0. V / 18 is the variance of S when the order is by chance.

The result is

- `M`, if c < 5;
- 0, *no trend*, if S = 0;
- 0, *no trend*, if 18 × (|S| - 1)² × 10^8 ≤ `crit` × V;
- 1, *increasing*, if none of these holds and S > 0;
- -1, *decreasing*, if none of these holds and S < 0.

**Why this is the test of the library.** The library takes z = (S - 1) / √(V/18) for S > 0, z = (S + 1) / √(V/18) for S < 0, and calls it a trend if |z| > 1.959963984540054, the point of the normal distribution for 5% on both sides. Both sides are at least 0, so they can be squared: 18(|S| - 1)² / V > 3.8414588206941... No root and no division is left. Equality is no trend. If all values are equal, V is 0, S is 0, and there is no trend.

**What the rounding of `crit` can change.** The exact square lies between 384,145,882 and 384,145,883 hundred-millionths. The answers differ only if 18(|S| - 1)² × 10^8 / V falls between the two. We searched all S, and all V that ties could give and some that they cannot. For up to 195 values there is no such case. With 209 values, as for NDVI today, two are left, |S| = 1,799 with V = 15,148,014 and |S| = 1,931 with V = 17,453,838. We did not check whether any series can have them. None of the 228 published ones changes its answer. With up to 10 values even 1.96² = 3.8416 gives the same answer for every S and every pattern of ties.

**The approximation, for short series.** The normal distribution stands in for the exact one. Kendall's book is cited for its use from 10 values, if there are few ties, and Gilbert's for tables up to 40 (from memory, we did not open either). Here there are 8 or 9 years. We counted the exact distribution over all orders:

| Values, no ties | Largest S | S needed by this rule | Exact chance of it | S needed at 5% by the exact distribution | Chance one step below |
|---|---|---|---|---|---|
| 4 | 6 | none | | none | |
| 5 | 10 | 10 | 1.7% | 10 | 8.3% |
| 6 | 15 | 13 | 1.7% | 13 | 5.6% |
| 7 | 21 | 15 | 3.0% | 15 | 6.9% |
| 8 | 28 | 18 | 3.1% | 18 | 6.1% |
| 9 | 36 | 20 | 4.5% | 20 | 7.5% |
| 10 | 45 | 23 | 4.7% | 23 | 7.3% |

Up to 14 values without ties, the two always agree. With ties and 3 to 10 values, the rule never finds a trend that the exact distribution rejects. It misses one for 1, 1, 1, 3 and 6 combinations of ties and S, for 6, 7, 8, 9 and 10 values. An example is 8 values in groups of 4, 3 and 1 with S = 15, where the exact chance is 5.0%. So the approximation does no harm here. The weakness is that 8 years show only strong trends: at most 5 of the 28 pairs may go the other way.

> **CHOICE, the test.** The exact distribution could replace the normal one for up to 10 values. It gives the same answers, except in the cases above.
>
> **CHOICE, `crit`.** The code uses the default of the library, 5%. For 10%, `crit` is 270,554,345.
>
> **CHOICE, few values.** With up to four values this test can never find a trend, whatever the values are. The code says "no trend", also for a watershed without data in the case of NDVI (`utils.py:858`). Here the result is missing.
>
> **CHOICE, gaps.** The test uses only the order, so a missing year is skipped. For cropping, the code takes it as 0, which can make or hide a trend.

### 3c. Slope

This is Sen's slope. For each two present values at places p < q of the list, take the quotient (xq - xp) / (q - p). Places count the missing values too. Let m be the number of these quotients. If m = 0, which is so for fewer than two present values, the slope is `M`. Otherwise sort them. For odd m the median is the middle one, and for even m half the sum of the two in the middle. The slope is the median times 100, rounded once by `R`. So it is in **hundredths of the unit of the list, per step**.

> **CHOICE, distance.** The slope is per year that passed. The code counts missing years as 0 for cropping, or closes the gap for NDVI and water (`utils.py:857`, `mws_indicators.py:655`), so a rise over two years counts as a rise in one.

Trend and slope are separate results. A trend can come with a slope of 0 when many values are equal (example 6), and a slope other than 0 is usual without a trend.

## 4. The indicators

**Step 1. Means.** `rain_mean` = mean(rain, least), `runoff_mean` = mean(runoff, least), `storage_mean` = mean(storage, least) and `intensity_mean` = mean(intensity, least).

**Step 2. Trends of yearly figures.**

- `rain_trend` = trend of `rain`.
- `intensity_trend` and `intensity_slope`: trend and slope of the first n - `drop` years of `intensity`. If `drop` ≥ n, both are `M`.
- `ground_trend`: with `level` = 0, the trend of `storage`. With `level` = 1, the trend of the running total. The total of year i is the sum of `storage` of years 1 to i. It is missing if one of these is missing, so after a gap all later totals are missing.

> **CHOICE, `drop`.** The code leaves out the last three years, with no reason given, and the report leaves out none (issue 16). In Chintamani they disagree in 2 of 114 watersheds.
>
> **CHOICE, `level`.** The test runs on `G`, which is described as the total since 2017. In the published layer it equals the change of each year (issue 42). Then the test asks whether the change grows, and not whether the water rises. With 0 a storage that falls by the same amount each year has no trend. But the values of a running total depend on each other, and the test assumes that they do not. It then finds trends too often. In Chintamani 0 gives no trend in all 114, and 1 gives 45 decreasing and 1 increasing.

**Step 3. Kharif share of rain.** Take the years in which both `kharif` and `rain` are present. If there are fewer than `least`, or the sum of `rain` over them is 0, `kharif_share` is `M`. Otherwise it is `R(10,000 × sum of kharif, sum of rain)`, in ten-thousandths. It can be above 10,000.

> **CHOICE, years.** The code divides the mean over the years of one sheet by the mean over the years of another (`mws_indicators.py:456`). They need not be the same years.
>
> **CHOICE, kind of mean.** Rain of all years over rain of all years, as in the code but for its double rounding. Alternative: the mean of yearly shares, in which a dry year weighs as much as a wet one.
>
> **CHOICE, months.** Rain comes in periods of 14 days. The code puts a period in the season of its first day (issue 70). Here `kharif` is given.

**Step 4. Shares of land by number of crops.** For each of `one`, `two` and `three`: let c be the number of its present years and s their sum. If c < `least`, or `farmland` is `M` or 0, the share is `M`. Otherwise it is `R(1,000,000 × s, c × farmland)`, in ten-thousandths of a percent. The three figures can come from different years.

> **CHOICE, no farmland.** Without farmland there is nothing to take a share of. The code gives 0.
>
> **CHOICE, the whole.** The whole is the land that had a crop in any year, as the description of the API says. With each further year it can grow, and then the shares of all years fall. Alternative: the land with a crop in the same year.

**Step 5. Drought.** A year is *known* if its list of labels has at least one entry and all are 0, 1, 2 or 3. For a known year let m be the number of entries that are 2 and s the number that are 3. If fewer than `least` years are known, `drought_category` and `drought_weeks` are `M`. Otherwise:

- A known year is a drought year if m + s ≥ `weeks`. Let d be the number of drought years and u the number of years that are not known. `drought_category` is the smaller of 2 and d. But if `sure` = 1, and the smaller of 2 and d + u is not the same, it is `M`.
- `drought_weeks`: with `peak` = 0, the largest m plus the largest s, each over all known years. With `peak` = 1, the largest m + s of one known year.

> **CHOICE, a year without labels.** The code counts no weeks of drought (issue 39), so the year is a good one. Here it is not known.
>
> **CHOICE, a week without a class** makes the year unknown. Alternative: count the other weeks, if they decide.
>
> **CHOICE, `weeks`.** 5 or more in most places, more than 5 in others, which is `weeks` = 6 (issue 218).
>
> **CHOICE, `peak`.** The API describes the sum of the two largest numbers. If they are from two years, it is a number of weeks that no year had. That happens in 12 of 114 watersheds in Chintamani, by up to 5 weeks.

**Step 6. Dry spells.** Let c be the number of present years of `spell` and s their sum. If c < `least`, both figures are `M`. Otherwise `spell_mean` = `R(10,000 × s, c)`, in ten-thousandths of a week, and `spell_max` is the largest present value. A year without a dry spell is 0 and counts.

**Step 7. Monsoon onset.** The day number of an onset is its place in a year without 29 February: 1 January is 1, 31 May is 151, 1 July is 182 and 31 December is 365. If fewer than `least` years have an onset, the three results are `M`. Otherwise `onset_range` is the largest day number less the smallest, and `onset_first` and `onset_last` are the earliest and the latest onset, written as 100 × month + day.

> **CHOICE, leap years.** The code takes the day number with 29 February, so an onset in 2020 or 2024 is one day late (issue 593).
>
> **CHOICE, one year.** A single onset gives a range of 0, as in the code. Set `least` to 2 to avoid it.
>
> **CHOICE, the dates.** The report compares dates with their year, so it prints the onset of the first and the last year (issue 403). Here only month and day count.

**Step 8. NDVI.** `ndvi_mean` is mean(ndvi, 1), over all dates.

- With `by` = 0, `ndvi_trend` and `ndvi_slope` are trend and slope of `ndvi`. The slope is per 14 days.
- With `by` = 1, first make a list of n yearly values: for each year, mean(x, `dates`), where x is the values of `ndvi` with this `season`. Trend and slope are those of this list. The slope is per year.

> **CHOICE, `by`.** The code tests all 209 dates. Values two weeks apart are much alike, and the test assumes that they are independent. So it calls small shifts a trend. For crops in Chintamani, 0 gives 110 increasing and 4 without a trend, and 1 gives 17 increasing and 97 without. Yearly means have the opposite weakness: 8 values show only strong trends. Alternative: a test on all dates that corrects for their dependence. Two that we ran do not agree with each other ([faults.md](faults.md), item 1).

Steps do not affect each other: a missing result in one leaves the others as they are.

## 5. What is refused

If one of these holds, the whole input is refused, and there is no result for this watershed.

- `n` or `k`, an argument, or a value is outside its range in section 2. The numbers inside `labels` have no range.
- A yearly list does not have n entries, or `ndvi` and `season` do not have the same length.
- An onset is not a day as described in section 2, or `season` falls from one date to the next.

Missing values are never a reason to refuse. A watershed in which everything is missing has `M` in every result.

> **CHOICE.** The code never refuses. On an error it gives -9999 for the indicator, or for all that follow in the same block.

## 6. Results

| Result | Unit |
|---|---|
| `rain_mean`, `runoff_mean`, `storage_mean` | thousandths of a mm a year |
| `rain_trend`, `intensity_trend`, `ground_trend`, `ndvi_trend` | -1, 0, 1 |
| `intensity_mean` | ten-thousandths |
| `intensity_slope` | millionths a year |
| `kharif_share` | ten-thousandths |
| `one_share`, `two_share`, `three_share` | ten-thousandths of a percent |
| `drought_category` | 0, 1, 2 |
| `drought_weeks`, `spell_max` | weeks |
| `spell_mean` | ten-thousandths of a week |
| `onset_range` | days |
| `onset_first`, `onset_last` | 100 × month + day |
| `ndvi_mean` | millionths |
| `ndvi_slope` | hundred-millionths per 14 days, or per year with `by` = 1 |

Each can also be `M`.

## 7. Examples

Unless stated, `least` = 1 and `crit` = 384,145,882.

1. **Mean with a gap.** 800,000, `M`, 1,000,000, 900,001: the sum is 2,700,001 over 3, which gives 900,000. With `least` = 4 it is `M`. The code would divide by 4 and give 675,000.
2. **Mean, limits.** `M`, `M` gives `M`, and so does an empty list. The values 0, 0 give 0. The values 3, 4 give 4, and -3, -4 give -3: a half goes up.
3. **Trend at the limit, 8 years.** 1, 2, 3, 8, 4, 5, 6, 7: four pairs fall and 24 rise, S = 20, V = 8 × 7 × 21 = 1,176. 18 × 19² × 10^8 = 649,800,000,000 is more than 384,145,882 × 1,176 = 451,755,557,232, so it is increasing. The slope is 83. For S = 18 the left side is 520,200,000,000, still increasing. For S = 16, as in 1, 2, 8, 3, 4, 5, 7, 6, it is 405,000,000,000: no trend, slope 75.
4. **Few values.** 1, 2, 3, 4 has only four values: trend `M`, slope 100. 1, 2, 3, 4, 5: S = 10, V = 300, and 145,800,000,000 > 115,243,764,600, so increasing. With gaps, `M`, 1, 2, `M`, 3, 4, 5, the trend is the same. The slope is not 100: the ten quotients are 1/2, 2/3, 2/3, 3/4, 3/4, 4/5, 1, 1, 1, 1, the middle two are 3/4 and 4/5, and the slope is R(77.5) = 78.
5. **Ties.** 1, 1, 2, 3, 4: S = 9, V = 300 - 2 × 1 × 9 = 282, and 115,200,000,000 > 108,329,138,724, so increasing. Without the correction for ties, the right side would be 115,243,764,600, and there would be no trend.
6. **Trend with slope 0.** 1, 1, 1, 1, 1, 1, 1, 2, 3: S = 15, V = 1,656 - 7 × 6 × 19 = 858, and 352,800,000,000 > 329,597,166,756, so increasing. 21 of the 36 quotients are 0, so the slope is 0.
7. **All equal.** Eight times 5: S = 0, V = 0, no trend, slope 0. **Falling.** 8, 7, ..., 1: S = -28, decreasing, slope -100.
8. **Slope.** 10, `M`, 14, 10: the quotients are 2, 0, -4, the slope is 0. 10, 0, `M`, 4: they are -10, -2, 2, so the slope is -200. 0, 1, 1: they are 1, 1/2, 0, so 50. A single value: `M`.
9. **Groundwater.** `storage` is -10 in each of 8 years. With `level` = 0 there is no trend, with 1 it is decreasing. `storage` 10, -30, `M`, 5 has the running total 10, -20, `M`, `M`.
10. **Kharif share.** `kharif` 600, 500, `M` and `rain` 1,000, 1,000, 1,000: 10,000 × 1,100 / 2,000 = 5,500. `kharif` 600 and `rain` 0: `M`. `kharif` 0, 0 and `rain` 5, 5: 0. `kharif` 1, 2 and `rain` 3, `M`: 3,333.
11. **Crops.** `one` = 20, `M`, 10 and `farmland` = 40: 1,000,000 × 30 / 80 = 375,000, which is 37.5%. With `farmland` = 0: `M`. With `one` = 0, 0: 0. With `one` = 50 in a single year: 1,250,000, more than the whole, and not refused.
12. **Drought.** Five years with m, s = 0, 0; 4, 0; 5, 0; 0, 4; and a year without labels. `weeks` = 5: one drought year, category 1. With `weeks` = 6: 0. With `weeks` = 5 and `sure` = 1: `M`, as the unknown year could be the second one. `drought_weeks` is 5 + 4 = 9 with `peak` = 0, and 5 with `peak` = 1. With `least` = 5 both are `M`, since four years are known.
13. **Drought, certain.** m, s = 5, 0; 3, 2; and a year without labels, `sure` = 1: category 2, which no further year can change. A year with labels 1, 2, -1 is not known.
14. **Onset.** 24 June, 28 June, `M`, 31 May: the day numbers are 175, 179, 151. The range is 28, the first 531, the last 628. A single onset on 1 June: 0, 601, 601. With `least` = 2: `M`, `M`, `M`.
15. **A real one, `3_3360`, 2017 to 2024 for water and to 2025 for the rest.**
    - `rain` 937,060; 438,507; 591,844; 1,056,299; 1,306,497; 600,252; 627,215; 817,446: mean 796,890, S = 6, no trend.
    - `storage` 91,934; -46,529; -107,055; 150,150; 206,364; -210,535; 14,685; -32,943: mean 8,259. S = -2, and S = 2 for the running total: no trend in either.
    - `intensity` 11,859; 9,800; 9,082; 16,776; 16,410; 14,832; 9,876; 17,010; 13,697: mean 13,260. With `drop` = 0 the slope is 21,488, with `drop` = 3 it is 113,775, no trend in either.
    - Moderate and severe weeks 0, 4, 0, 0, 0, 0, 4, 4, 4: category 0.
    - NDVI of crops: mean 338,938. With `by` = 0 increasing, slope 39,916 per 14 days. With `by` = 1 and `dates` = 20 no trend, slope 867,125 a year.

## Points that were left open

The second program was written from the words alone, and its author listed where they left room. These readings are part of the rule. They were settled on 27 December 2026, before any proof of this pipeline.

1. An onset in a file is 100 × month + day.
2. A year without rain is left out of what needs rain, also if its kharif rain is given.
3. A watershed that is only in one kind of layer is kept, with all else missing. In Chintamani there are 120 for this reason: six have no NDVI, and six only NDVI.
4. `least` above `n` is allowed and gives missing results.
5. An argument that is `M` is outside its range and refused.
6. If two things are wrong with an input, the reason is the one that comes first in the order of the checks. Only that the input is refused is part of the rule.
