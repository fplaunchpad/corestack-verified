# One pixel over a list of images: the rule in words

For 12 calculations of CoRE Stack at revision `800ff992`. Draft of 29 December 2026. Each takes one pixel and a list of satellite or weather images, and gives a figure for each window of dates. Five questions cover all 12, and section 7 says which calculation asks which one, with which arguments. The three calculations that fill gaps are in [rule_2.md](rule_2.md). This file is complete without it.

A line with **CHOICE** is a decision that the team should confirm. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does. [faults_1.md](faults_1.md) says what Earth Engine does, with a run for each fact, and what looks wrong in CoRE Stack. It is not needed to follow the rule.

The definitions come from the code, which names no source. Heavy rain is close to the index R95p of climate science, as we remember it. The images are the input. Whether they are right is not asked.

## 1. Numbers

- Every input is a whole number. Sums, products and quotients are exact. Rounding happens once, when an answer is given out.
- **Nearest** is the largest whole number that is at most v + 1/2. So a half goes up: 2.5 gives 3 and -2.5 gives -2.
- **Down** is the largest whole number that is at most v.
- **Missing** is written `M`. It is a sign and no number, and no number may stand for it: 0, -1 and -10^12 are all values that an input or an answer can have.
- A **reason** stands beside each answer of sections 3 to 5. It is 0 when the answer is worked out from values, and else 1, 2 or 3, which says why not. In the second case the answer is `M`, or in section 3 also 0 where an argument asks for it. The answers of section 6 have no reason.
- **Scale.** An answer is given as nearest(v · `a` / `b`), with whole numbers `a` and `b` from 1 to 100,000. So `a` = 1,000 gives thousandths of the unit of the input. The scale is not used for an answer with a reason other than 0.
- A **day** is a whole number: the days since 1 January 1970, which is day 0. Days are from 0 to 84,005, which is 31 December 2199. The calendar is the Gregorian one: a year has 366 days when it can be divided by 4 and not by 100, or by 400.
- A **time** is a whole number of milliseconds since the beginning of day 0 in UTC, from 0 to 10^13. A day has 86,400,000 of them.

**The list of images** of a question is that of the *area*, not of the pixel. Each image has a time and a value, and the value is missing where the image does not reach the pixel or was masked there. In sections 2 to 4 the list can be in any order, which changes no answer, and two images may have the same time or day. Each of them counts. Section 5 asks for an order.

**Refusals.** A question that is refused gets one name and nothing else: the first that holds, in the order of its section. *Size* is a list or a number of things outside its range, *Scale* is `a` or `b`, *Value* a value. A range holds for all of the input, also for a part that has no effect on the answer. The one exception is `p`, which is given for `percentile` only and not looked at for other figures. A word that is no choice of an argument makes no question of this rule.

## 2. Windows

A window is a pair of days, `from` and `to`, with `from` ≤ `to`. An image of time t is in it when

`from` · 86,400,000 - `zone` · 60,000 ≤ t < `to` · 86,400,000 - `zone` · 60,000.

So the first moment of `from` belongs to it and the first moment of `to` does not. A window with `from` = `to` holds nothing. `zone` is a whole number of minutes from -720 to 840 by which the local clock is ahead of UTC.

**The images of a window** is a question too: 0 to 100,000 images, one window as `one`, and `zone`. The answer is the images in it. **Refused:** 1. *Window*. 2. *Zone*. 3. *Size*. 4. *Time*, a time outside its range.

There are four ways to give windows. All give a list, in the order of time.

- `one`: `from` and `to` as they are.
- `months`: a year y, a month m and a number n. The k-th window, for k from 0 to n - 1, is from the first day of month m + k to the first day of month m + k + 1. Month 13 is January of the next year, and so on.
- `year`: a year y. One window, from 1 July of y to 1 July of y + 1.
- `steps`: a first day A, an end day B ≥ A, a step S and a length L. For k = 0, 1, 2, ... as long as A + kS ≤ B, the window begins at A + kS. Where it ends is said by `end`:
  - `cut`: at A + kS + L, or at B if that is earlier;
  - `whole`: at A + kS + L;
  - `fit`: at A + kS + L, and windows for which this is later than B are left out.

**Refused:** 1. *Window*: `from`, `to`, A or B outside the range of a day; `to` before `from`, or B before A; m not from 1 to 12; y not from 1970 to 2199; S or L not from 1 to 366; or any window of the list ends after day 84,005, however many there are. So the last month is November 2199, and the last `year` 2198. 2. *Zone*. 3. *Size*: n, or the number of windows that begin at or before B, not from 1 to 1,000. With `fit` those that are left out count for *Size*, but their ends do not count for *Window*. An empty list is no refusal.

> **CHOICE, `end`.** *Code*: `cut`, because the images are limited to those before B first. When a step lands on B, the last window is always empty. That happens with a step of 14 days and B 364 days after A, and the value of this date then comes from the filling of gaps ([fault 1](faults_1.md)). We recommend `whole`.
>
> **CHOICE, `zone`.** *Code*: 0. India is 330. It matters for hourly weather. A day of CHIRPS or MODIS has its time at midnight UTC, and with 330 it stays in the same month and year.
>
> **CHOICE, S below L.** *Code*: 14 and 16 days for the NDVI series of a watershed, else 16 and 16. With 14 and 16 an image of the first two days of a window counts in the one before it too.

## 3. A figure of a window

**Input.** The images of one window, 0 to 10,000, with values from -10^9 to 10^9. `what`: `sum`, `count`, `mean`, `largest` or `percentile` with a whole number `p` from 0 to 100. The *median* is the percentile 50. `limit2`: twice the limit, from -2 · 10^9 to 2 · 10^9, or `no limit`. `no_image`, `no_value` and `none_kept`, each `none` or `zero`. The scale.

**Rule.**

1. *Images* is the number of images, *known* the number of those with a value.
2. A value v is *kept* when it is known and, if there is a limit, 2v > `limit2`. So a value at the limit is not kept. *Kept* is their number k.
3. If there is no image, the reason is 1. Else, if none is known, it is 2. Else, if none is kept, it is 3. With a reason the answer is missing if the argument for this reason (`no_image` for 1, `no_value` for 2, `none_kept` for 3) is `none`, and 0 if it is `zero`. The reason is given in both cases.
4. Otherwise the figure is
   - `sum`: the sum of the kept values;
   - `count`: k;
   - `mean`: their sum over k;
   - `largest`: the largest of them;
   - `percentile`: put them in order from small to large, equal ones side by side, and number them from 1 to k. Let q = down(k · p / 100). If k · p can be divided by 100, it is the mean of the values with the numbers q and q + 1, but for p = 0 the first value and for p = 100 the last. If not, it is the value with the number q + 1.

**Answer.** The figure with its scale, the reason, and *images*, *known* and *kept*.

A percentile is a whole number or a half. With `a` = 2 it is given exactly, and is then the `limit2` of another question.

**Refused:** 1. *Size*. 2. *Value*, and a `limit2` outside its range. 3. *Percent*: p, for `percentile` only. 4. *Scale*.

**A figure above another.** The same question, but in the place of `limit2` it has the answer of another question of this section, given with `a` = 2 and `b` = 1: a number or `M`, and its reason. If it is a number, it is `limit2`, and its reason is not looked at. If it is `M`, the answer is `M` with the reason of the other, whatever `no_image`, `no_value` and `none_kept` say, and *images*, *known* and *kept* are `M`. The refusals are the same and come first.

> **CHOICE, the percentile.** *Code*: the reducers of Earth Engine. Its median and percentile follow this rule exactly up to 64 values and are approximate from 65 on. Of the three entries that use them, 166 has more than 64 in its window: 816 to 2,440 rainy days at three real pixels, where its limit was off by 0.02 to 0.17 mm. 81 and 227 can hardly have so many in 16 days; at three pixels there were 1 to 8, and none in the last window of a year, which is one day long. The exact figure is the rule. The usual percentile of numpy is another one: for 1 to 20 it gives 19.05 and not 19.5.
>
> **CHOICE, `no_value` and `none_kept`.** *Code*: as in section 7, not the same everywhere. We recommend `none` for `no_value`: a year without data is not a year without fire. For `none_kept` we recommend `zero` for a sum and a count, and `none` for a mean. The mean heavy rain of a year without a heavy day is not 0 mm.
>
> **CHOICE, two images of one day** count twice. *Code*: the same. Neighbouring tiles and orbits overlap, so a median can rest on one look at the ground that comes twice.
>
> **CHOICE, a mean of decibels.** The radar values are logarithms. *Code*: takes their mean as they are. This is lower than the logarithm of the mean echo. The other is not offered here. As far as we can see, the classifier behind it was made with such means.

## 4. The most frequent class of a window

**Input.** Images, 0 to 100,000, whose values are classes from 0 to 255. One window as `one`, and `zone`. `tie`: `low`, `late` or `none`.

**Rule.**

1. Take the images in the window by section 2. If there is none, the class is missing with reason 1. If none has a class, it is missing with reason 2.
2. Each image with a class is one vote for it. The *leaders* are the classes with the most votes.
3. One leader: it is the class. Several, by `tie`: `low`, the lowest of them; `late`, among the images that voted for a leader the one with the latest time says the class, and the lowest class if several leaders have this time; `none`, missing with reason 3.

**Answer.** The class, the reason, the votes of a leader, the number of images with a class, and the number of leaders. With reason 1 or 2 the last three are 0. With reason 3 they are those of the tie.

**Refused:** 1. *Window*. 2. *Zone*. 3. *Size*. 4. *Time*. 5. *Class*, a class outside its range. The last two also for an image outside the window.

> **CHOICE, `tie`.** *Code*: `low`, as Earth Engine does it. The classes of Dynamic World are 0 water, 1 trees, 2 grass, 3 flooded vegetation, 4 crops, 5 shrubs, 6 buildings, 7 bare and 8 snow. So `low` prefers water to all others, and water has no runoff in the code. In 156 fortnights of six real pixels 6 were tied, each between two images, and one of them became water in this way. We recommend `late`.

## 5. A month from images that cover several days

MODIS gives evapotranspiration as a total over 8 days. The last image of a year covers 5 or 6 days, up to 31 December.

**Input.** One window, as `one` or as `months` with n = 1. `zone` is 0. Images, 0 to 1,000, each with its first day d, its value v, from -10^6 to 10^6 or missing, for all of its days together, and its span s from 1 to 8 days. They are in the order of time and do not overlap: d + s is at most the d of the next one. The last day of an image may lie after day 84,005. `by`: `start` or `days`. `what`: `total`, or `mean` for a mean day. `least`, from 1 to 366. The scale.

**Rule.**

1. With `by` = `start` an image belongs to the window when `from` ≤ d < `to`, and then counts with c = s days. With `days` it belongs when c, the number of days from d to d + s - 1 that are at least `from` and before `to`, is above 0.
2. No image that belongs: missing, reason 1. None of them with a value: missing, reason 2. Leave out those without a value. Let n be the number of the others and C the sum of their c. With `days`, C below `least` is missing, reason 3. With `start`, `least` is not used.
3. `total`: the sum of v · c / s. With `start` this is the sum of v.
   `mean`: with `days`, this total over C. With `start`, the sum of v over 8n, whatever the spans are.

**Answer.** The figure with its scale, the reason, n and C. With reason 1 or 2, n and C are 0. With reason 3 they are those of step 2.

**Refused:** 1. *Window*. 2. *Size*. 3. *Image*: a span or a first day outside its range, or two that overlap or are not in order. 4. *Value*. 5. *Least*, also with `start`. 6. *Scale*.

> **CHOICE, `by`.** *Code*: `start` for both uses. For the same weather on every day this makes the evaporation (PET) of an April a third higher in leap years, so for SPEI the month looks drier, ([#1008](https://github.com/fplaunchpad/core-stack-backend/issues/1008)), and every December too low ([#55](https://github.com/fplaunchpad/core-stack-backend/issues/55)). We recommend `days`, with `least` = the days of the month for a total and 1 for a mean.

## 6. The value of one image

Three small steps make the values that the other sections use. Each takes the numbers of one image.

**Difference** of a near and a red value p and q, each from -10^9 to 10^9 or missing. Missing if one of them is missing or below 0. If p + q = 0, missing with `both` = `none` and 0 with `zero`. Else nearest(10^6 · (p - q) / (p + q)), the NDVI in millionths. *Code*: `zero`, as Earth Engine does it. We recommend `none`.

**Speed** of the wind from its parts u and v, each from -500,000,000 to 500,000,000 millionths of m/s, or missing. Missing if one is missing. Else the smallest whole number r ≥ 0 with r² ≥ u² + v². It is rounded up so that r is above a whole limit exactly when the true speed is.

**Valid**: v when it is there and `lo` ≤ v ≤ `hi`, else missing. All three are from -10^9 to 10^9.

**Refused:** *Value*: p, q, u, v, `lo` or `hi` outside its range, or `lo` above `hi`.

> **CHOICE, the unit.** *Code*: works with 32 or 64 bits. Rounding each value to a whole number of a unit moves a mean, a percentile or a largest value by at most half of the unit, and the speed by less than two units (parts of 0.5 and 0.5 become 1 and 1, and the answer 2, where the speed is 0.71). But a value closer to a limit than that can change sides, so the unit has to be fine: a thousandth of a mm for rain, a millionth of a m/s for wind.

## 6b. From the stored numbers of the images to the figures

Two questions begin with the images themselves, so that nothing has to carry a number from the value of an image to a figure, or from the limit of 166 to the figures of 167. They are sections 2, 3, 5 and 6 put together. The filling of gaps in [rule_2.md](rule_2.md) is a question of its own: its series is an input, and the numbers have to be carried there. The stored numbers are whole numbers. Those of 85, 162, 166, 167 and 170 are decimals, and bringing them to whole numbers of a unit comes before the question. It can move a value across a limit: 1.04 mm is above 1 mm, and in tenths of a millimetre it is 10, which is not above 10. New are only the order of refusals and, in the second, the mean of a cell.

**`figures from images`.** *Input.* Windows, in one of the four ways of section 2, and `zone`. 0 to 100,000 images in any order, each a time and one or two stored numbers, each of which can be missing. `step`, what is done to each image first: `nothing`, `difference` with `both`, `speed`, or `valid` with `lo` and `hi`. `difference` and `speed` take two stored numbers, the others one. `what`, `p`, `no_image`, `no_value`, `none_kept` and the scale, as in section 3. The limit: `no limit`, `limit2`, or `other`. `other` is a figure of another window of the same images: its own `from` and `to`, its own `what`, which is `mean`, `largest` or `percentile` with its own p, and its own `limit2` or `no limit`.

*Rule.* 1. The windows are those of section 2. 2. The value of each image is that of section 6 for its stored numbers, and with `nothing` the stored number. 3. With `other`, the figure of that window is worked out by section 3 from the values of its images, with `none` for `no_image`, `no_value` and `none_kept`, and with `a` = 2 and `b` = 1. 4. For each window the figure of section 3 is worked out from the values of its images. With `other` it is a figure above the answer of 3. That answer is twice the limit as a whole number, which is exact for `largest` and `percentile`. A `mean` is rounded to half a unit there: with the values 1, 2, 2, 2 the limit is 2 and not 1.75, so no value is above it. `zone` holds for the window of `other` too.

*Answer.* The windows, each as `from` and `to`. With `other` the five numbers of its answer: figure (twice the limit), reason, *images*, *known* and *kept*. Then for each window the five of section 3.

*Refused:* 1. *Window*: as in section 2 for the windows, or `from` and `to` of `other` that are no window. 2. *Zone*. 3. *Size*: the number of windows as in section 2, more than 100,000 images, or more than 10,000 of them in one of the windows, that of `other` included. 4. *Time*. 5. *Value*: a stored number, `lo` or `hi` as in section 6 (with `nothing` from -10^9 to 10^9), or a `limit2`. 6. *Percent*: a p of a `percentile`. 7. *Scale*. An image outside all windows is looked at too.

**`months from images`.** *Input.* Windows, in one of the four ways of section 2. `zone` is 0. 1 to 1,000 pixels of one cell, each with a weight from 1 to 10^12. 0 to 1,000 images as in section 5, each with its first day, its span, and a stored number or `M` for each pixel. `step`: `nothing`, or `valid` with `lo` and `hi`. `by`, `what`, `least` and the scale, as in section 5. A second scale for the cell.

*Rule.* 1. The value of a pixel in an image is that of section 6. 2. For each window and each pixel the answer is that of section 5, a figure and its reason, n and C. 3. The pixels with a figure are the *known* ones. K is the sum of their weights, 0 when there is none. 4. The figure of the cell is nearest(Q · `a` / (K · `b`)) with the second scale, where Q is the sum of weight times figure over the known pixels. These figures are the exact ones, before the rounding and before the first scale; what step 2 gives out is rounded for the reader only. If no pixel is known it is missing, reason 1. Else its reason is 0.

*Answer.* The windows. Then for each window: figure of the cell, reason, number of known pixels, K, and then the four numbers of section 5 for each pixel.

*Refused:* 1. *Window*. 2. *Size*: the number of windows, of images or of pixels. 3. *Image*. 4. *Value*: a stored number outside -10^6 to 10^6, or `lo` or `hi` as in section 6. 5. *Least*. 6. *Scale*, both. 7. *Weight*.

With one pixel, and with the two scales alike, the figure of the cell is that of the pixel, whatever its weight. A missing cell has reason 1, also when the pixel has 2 or 3. So 36 is this question with one pixel, but for the move to 30 m (see below), and 163 with the PET pixels of a cell of the rain, weighted with the part of each that lies in it.

*How it is asked.* `figures`: 35, 81, 85, 162, 166 and 168 with `nothing`, 227 with `difference`, 170 with `speed`. 85 is asked once for each band. The `sum`, `count` and `mean` of 167 are asked for with `year` and `other`: 1 July 2000 to 1 July 2025, `percentile` 95, `limit2` 2 mm, for a limit of 1 mm. The `largest` of 167, 168 and 170 has no limit, so it is a question of its own with `no limit` and without `other`. `months`: 36 with `valid`, and 163 with `nothing`.

## 7. The 12 calculations

| No. | Calculation | Windows | Figure | Arguments of the code | Unit |
|---|---|---|---|---|---|
| 8 | dominant land cover | `one`: 14 days, or 364 for a year; in the GPU code from the first to the last day asked for, without the last | section 4 | `tie` `low` | class |
| 35 | mean of a month | `months` from June, 14 | section 3, `mean` | `none` in all three | that of the image |
| 36 | PET of a month | the same | section 6, `valid` from 0 to 32,700; then section 5, `mean` | `by` `start` | tenths of a mm a day |
| 81 | NDVI at regular dates | `steps`, 16 and 16, or 14 and 16; `cut` | section 3, `percentile` 50 | `none` in all three | NDVI |
| 85 | radar at regular dates | `steps`, 16 and 16, `cut` | section 3, `mean`, for each of the two bands | `no_image` `zero`, `no_value` `none` | dB |
| 162 | rain of a month | `months` from January, to June of the year after the last | section 3, `sum` | `none` in all three | mm |
| 163 | PET of a month for SPEI | the same | section 5, `total` | `by` `start`, scale 1/10 | mm |
| 166 | limit of heavy rain | `one`: 1 July 2000 to 1 July 2025 | section 3, `percentile` 95, limit 1 mm | `none` | mm |
| 167 | heavy rain of a year | `year` | section 3: `sum`, `count`, `mean` above the limit of 166, and `largest` without a limit | `zero` in all | mm, days |
| 168 | fires of a year | `year` | section 3: `sum`, `count`, `mean` above 300, and `largest` without a limit | `zero` in all; scale 1/10 but for the count | MW, days |
| 170 | strong wind of a year | `year` | section 6, `speed`; section 3: `count` and `mean` above 10 m/s, and `largest` without a limit | `none_kept` `zero` for the count; all others `none` | m/s, hours |
| 227 | NDVI at regular dates, plantations | `steps`, 16 and 16, `cut` | section 6, `difference`; then as 81 | `both` `zero` | NDVI |

*Where the code fails.* When the list for the area has no image at all, Earth Engine gives an image without bands, and the code stops for 8, 162, 163, 166, 167, 168 and 170. Here the reason is 1, and `no_image` says what is given. In 35, 36, 81 and 227 an image without values is added first, so the answer is missing. In 85 it is 0, and this only where the first image of the whole period has a value.

*Not in the rule.* For 36 the code brings each image to pixels of 30 m, by a straight line between the four centres around, before it takes the mean over the images. The order matters where a value is missing: let one image have 10 and `M` at two pixels, and the next one 20 and 40. Halfway between the pixels, the mean over the images first gives (15 + 40) / 2 = 27.5. Image by image the second gives 30, and the first is missing or 10, so the figure is 30 or 20. We have not run which of the two Earth Engine gives. For 163 the code then takes the mean of the PET pixels in each larger cell of the rain. That is a mean in an area and not over dates. For 35 it makes the images first: NDVI of Landsat, or ET from a random forest. For 81 and 227 it brings Landsat 8 and Sentinel-2 to the values of Landsat 7 first.

**Where a figure rests on others.** The sum, count and mean of 167 are figures above that of 166. *Code*: 0 where 166 is missing. In all other places an answer `M` that is the input of another question is a missing value there. A number is a whole number in the unit it was given in.

## 8. Examples

Each was worked out by hand from the words and then by a program. Images, known and kept stand in brackets.

**Windows.** Day 0 is 1 January 1970, and 1 July 2022 is day 19,174.

1. February 2024 has 29 days, February 2100 has 28. Month 14 of 2022 begins on 1 February 2023.
2. `steps`, A = 1 July 2022, B = 30 June 2023, which is A + 364, S = 14, L = 16. `cut`: 27 windows, the last from B to B, which is empty, the one before from A + 350 to A + 364. `whole`: 27, the last from B to B + 16. `fit`: 25, the last from A + 336 to A + 352.
3. The same with S = 16. `cut`: 23, the last from A + 352 to A + 364. `whole`: 23, the last to A + 368. `fit`: 22, the last to A + 352.
4. A = B = 10, S = L = 16. `cut`: one window, from 10 to 10. `fit`: none. With B = 26, `fit` gives one, from 10 to 26.
5. `months` from June 2022, 2: 1 June to 1 July, and 1 July to 1 August. `year` 2022 has 365 days and 2023 has 366.
6. Images at the times 0, D - 1, D, 2D - 1 and 2D, with D = 86,400,000, and the window from day 1 to day 2. `zone` 0: the third and the fourth. 330: the second and the third. -300: the fourth and the fifth.

**Figures.** Values 4, `M`, 1, 10, 2 with `a` = 2.

7. Sum 34, mean 9 (8.5), count 8, largest 20, median 6. Percentile 25: 3, the mean of 1 and 2. 95: 20. 0: 2. 100: 20. The mean with `a` = 100 is 425, reason 0 (5, 4, 4).
8. The 95th percentile of 1 to k with `a` = 2, for k = 19, 20, 21, 39, 40: 38, 39, 40, 76, 77.
9. *Limit.* Values 1000, 1001, `M`, 1002. Count with `limit2` 1999, 2000, 2001, 2002, 2003: 3, 2, 2, 1, 1.
10. Values 1000 and 999, `limit2` 2000, sum: with `none_kept` = `zero` 0, reason 3 (2, 2, 0). With `none` missing, reason 3.
11. Sum with `no_image` = `zero` and the others `none`. No image: 0, reason 1. One image without a value: missing, reason 2. One image of value 0: 0, reason 0.
12. *Halves.* Means: of 1 and 2, 2. Of -1 and -2, -1. Of -1, -1, -2, -1. Of 0, 0, 1, 0.
13. *Fire.* 301, 300, 299, `M`, 5000 with `limit2` 600 and scale 1/10: sum 530, mean 265, largest 500. Count with scale 1: 2, reason 0 (5, 4, 2).
14. *A limit from a percentile.* The median of 23,232 and 23,233 with `a` = 2 is 46,465. As `limit2` it keeps two of 23,232, 23,233 and 23,234.

**Classes**, oldest first, each at another time of the window.

15. 4 0: `low` 0, `late` 0, `none` missing, reason 3, with votes 1, known 2, leaders 2. 0 4: 0, 4, missing.
16. 4 1 4 1 7: `low` 1, `late` 1, votes 2, known 5, leaders 2. 1 4 1 4 7: `late` 4. The 7 is later and is no leader.
17. 4 4 0: 4, votes 2, known 3, leaders 1.
18. No image: missing, reason 1. `M` `M`: missing, reason 2. `M` 6: 6, votes 1, known 1.
19. 4 and 1 at the same time: `late` gives 1.

**Months.** Images from 1 January of each year every 8 days, with 4 for each day of an image. So a full one has 32, the last of 2022 has 5 days and 20, and the last of 2024 has 6 days and 24.

20. April, `total`. `start`: 96 in 2023 and 128 in 2024. `days` with `least` 30: 120 in both.
21. December, `mean`, `a` = 1000. `start`: 3625 in 2022, n = 4, C = 29, and 3750 in 2024. `days`: 4000 in 2022, n = 5, C = 31.
22. The window from day 100 to 131, and images (d, v, s): (97, 80, 8), (105, `M`, 8), (113, 16, 8), (121, 24, 8), (129, 40, 5). `start`, `total`: 80, n = 3, C = 21. `mean` with `a` = 100: 333. `days`, `total`: 50 + 16 + 24 + 16 = 106, n = 4, C = 23. This holds for `least` 23, and with 24 it is missing, reason 3. `mean` with `a` = 100: 461.
23. The same window. No image: reason 1. (92, 5, 8) with `days` ends on day 99: reason 1. (93, 8, 8): 1, with n = 1 and C = 1. (100, `M`, 8): reason 2. (131, 5, 8) with `start`: reason 1.

**One image.**

24. Difference of 3 and 1: 500,000. 1 and 3: -500,000. 5 and 0: 1,000,000. 2 and 1: 333,333. 1 and 2: -333,333. 0 and 0: missing, or 0 with `zero`. 5 and -1: missing.
25. Speed of 6,000,000 and 8,000,000: 10,000,000, which is not above 10 m/s. With 8,000,001: 10,000,001, which is. -3 and 4: 5. 1 and 1: 2. 0 and 0: 0.
26. Valid from 0 to 32,700: -1 and 32,701 are missing, 0 and 32,700 stay.

**Edges.** Day 83,975 is 1 December 2199.

27. *Reason beside a number.* The first case of 11: the answer is 0 and has the reason 1. The last: 0 with the reason 0.
28. *Order.* Section 5, window from day 0 to 16, `start`, `total`, (d, v, s): (0, 1, 8), (8, 1, 8) give 2, n = 2, C = 16. In the other order: *Image*.
29. *The end of 2199.* `months` 2199, m = 11, n = 1: one window, to day 83,975. m = 12: *Window*. `year` 2198: accepted. 2199: *Window*. `months` 2199, m = 1, n = 1,001: *Window*. 2022, n = 0: *Size*.
30. *Left out by `fit`.* A = 0, B = 1,000, S = 1, L = 366: 1,001 windows begin, *Size*. A = B = 84,005, L = 1: with `fit` the empty list, with `whole` *Window*.
31. *A figure above another.* Value 5, `count`. In place of the limit `M` with reason 2: `M`, reason 2 (`M`, `M`, `M`). With `no limit` as `limit2`: 1, reason 0 (1, 1, 1). In place of the limit 10 with reason 0: `none_kept` decides, reason 3 (1, 1, 0). 9: 1.
32. *Arguments of other cases.* `sum` with p = 101: accepted. `percentile` with it: *Percent*. `start` with `least` 367: *Least*.
33. *Outside the window.* Section 4, window from day 0 to 1, an image of day 5 with the class 256: *Class*. A time of 10^13 + 1: *Time*. 10^13: accepted.
34. *Two faults.* `from` = -1 and `zone` = 841: *Window*.
35. *An image over the end.* Window from day 84,000 to 84,005, image (84,004, 8, 8), `days`, `total`: 1, n = 1, C = 1.
36. *A missing answer as input.* The difference of 5 and -1 is `M` without a reason. As the only value of a mean it gives `M`, reason 2 (1, 0, 0).

**From stored numbers** (section 6b). Days from 1 January 1970, `months` January and February 1970, windows 0 to 31 and 31 to 59, times at midnight.

37. Values 1000, 3000, 2000, `M` on days 1 to 4, and 5000, 2500 on days 33, 34. `other`: days 0 to 59, percentile 50, `limit2` 2000. Its answer is 5500, reason 0 (6, 5, 4). Sum: 3000, reason 0 (4, 3, 1), and 5000, reason 0 (2, 2, 1).
38. The same as `count` with `other` from day 60 to 61: `M`, reason 1 (0, 0, 0). Both windows: `M`, reason 1 (`M`, `M`, `M`), also when all three choices are `zero`.
39. `difference`, window day 0 to 16, percentile 50, images (3, 1), (2, 1), (5, -1) in it and (1, 2) on day 20: 416,667, reason 0 (3, 2, 2).
40. `speed`, day 0 to 1, `count` with `limit2` 20,000,000, images (6,000,000, 8,000,000), (6,000,000, 8,000,001), (`M`, 1): 1, reason 0 (3, 2, 1).
41. `months`, `valid` 0 to 32,700, `start`, `mean`, images of 8 days from days 0, 8, 16, 24, 32 with 32, 40, 32,766, 24, 16: 4, reason 0, n = 3, C = 24, and 2, reason 0, n = 1, C = 8.
42. January, `valid` 0 to 32,700, `days`, `least` 1, `total`, three pixels with weights 3, 1, 1, second scale 1/10, images on days 0 and 8 with 100, 200, `M` and 110, 32,761, `M`: pixels 210 (n 2, C 16), 200 (1, 8), `M` reason 2. Cell: 21 (207.5 / 10), reason 0, 2 known, K = 4.
43. `zone` 841 and `other` from day 5 to 4: *Window*.
44. *Rounded once.* January, `total`, two pixels of weight 1 with one image of 4 and 5, both scales 1/10: pixels 0 and 1, and the cell 0, as (4 + 5) / 2 / 10 is 0.45. The mean of 0 and 1 would give 1.

## 9. What a reader of the figures has to look at

These composites hide how much stands behind them. The rule gives the counts at no cost. The maps of CoRE Stack do not keep them. The numbers below count windows and days at single pixels, in the year from July 2022, and are no estimate for India. [facts_6.py](runs/1/facts_6.py) and [facts_7.py](runs/1/facts_7.py) print them.

| Figure | What it hides | What should stand beside it |
|---|---|---|
| NDVI of 16 days, 81 and 227 | a median of one image is that image. Of 81 windows of the HLS images at three places 17 had no clear image and 12 had one. The code takes the median of 1 to 8 values there, as it does not mask clouds. In 3 of the 17, each the last window of a year, of one day, there is no image at all ([#301](https://github.com/fplaunchpad/core-stack-backend/issues/301)) | *known*; 0 and 1 are the ones to know |
| Land cover of a fortnight, 8 | of 156 fortnights at six places 52 had no class, and 31 rested on one image | votes and *known* |
| Means of a month, 35 | an August from one clear day stands for the whole month, and clear days are not like the others | *known* |
| PET of a month, 36 and 163 | which days are in it changes from year to year | C, the days covered |
| Radar, 85 | 0 dB for no image looks like a very strong echo ([#178](https://github.com/fplaunchpad/core-stack-backend/issues/178)) | *images* |
| Rain, 162, 166 and 167 | the limit of 166 is another one at each pixel: 23 mm at two places and 43 mm at the third. "Heavy" means rare for the place: about one rainy day in 20, everywhere | the limit, and the number of rainy days |
| Fires, 168 | 0 days with fire is also given for days under clouds, and for days without an image. There is no image from 11 to 22 October 2022, when rice straw is burnt in Punjab. The years from July 2008, 2015 and 2022 lack 2, 9 and 12 days. At the three places 33 to 86 days of the year were cloudy | the days on which the ground was seen: the band `FireMask` says it |
| Wind, 170 | cells of 11 km and one value for each hour, so gusts and hills are not in it. A year without a strong hour has no mean, and that is right | *known*, of 8,760 or 8,784 hours |

1. *The largest value grows with the number of looks.* With more clear days, a year with the same fires can have a higher one.
2. *Different windows for one date.* With steps of 14 and windows of 16 days, two neighbours share images. That makes the series smoother than the land is.
3. *The end of the period.* With `cut` the last windows rest on fewer days than the others.
4. *A tie is not seen.* The number of leaders says it. With two images that differ, the lowest number of a class decides.
