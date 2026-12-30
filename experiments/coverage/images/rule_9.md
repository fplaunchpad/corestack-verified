# Whole chains from the images to the figure, part 1: the rule in words

For six calculations of CoRE Stack at revision `800ff992` whose steps are proved, but where a script or the caller carries numbers from one step to the next: 155, 80 (NDMI), 81, 227, 175 and 36, and for the NDVI half of 35. The evapotranspiration half of 35, and 93, 57 and 87, are in [rule_10.md](rule_10.md). Draft of 30 December 2026.

This file adds few steps. Where a step has a section in rule 1 to 8, the section is named and holds as it stands there, and this file says which number goes into it. A line with **CHOICE** is a decision that the team should confirm. *Code* marks what CoRE Stack does, with file and line. [faults_9.md](faults_9.md) says what was run.

## 0. What one question takes and gives

The order is from cheap to dear.

| Entry | One question takes | New here | The full figure? |
|---|---|---|---|
| 155 | the finished NDVI of each pixel and date (entry 84), a class map for each year, the weights of the pixels | which map belongs to a date | yes |
| 80, NDMI | bands 5 and 6 and two quality numbers of each image of the window | the index of two means | yes. NDVI and NDWI of one image are done already |
| 81, 227 | two bands and the quality of each image, with its sensor | the exact index goes to the median | yes |
| 35, NDVI half | the same | the same, with a mean | yes for this half |
| 175 | the same | the median of numbers that are no fractions | yes |
| 36 | the stored numbers of the four MODIS cells around the pixel, and its place between them | the line between four cells for each image, before the mean | in part: the caller works out the place |

**What stays an input.** Weights of pixels (155), and the place of a pixel between four cells (36), come from the geometry of grids and outlines. Which stored pixel an output pixel takes its number from is Earth Engine's work in all six. For 36 this is the weakest point: the place needs a cosine, and the caller has to work it out. The place between the cells of the weather is one of the reasons why entry 34 counts in part, so 36 does too.

## 1. Numbers

- Every input is a whole number, `M`, or where it is said a **decimal** (N, e), which stands for N / 2^e, with N from -10^16 to 10^16 and e from 0 to 149. A stored decimal of 32 bits is such a number exactly, so nothing is rounded when it is written down.
- Sums, products and quotients are exact fractions. **No number is rounded between two steps.** An answer is rounded once: nearest(v · `a` / `b`), where nearest(v) is the largest whole number that is at most v + 1/2. So a half goes up. `a` and `b` are from 1 to 10^9, unless a section says less.
- **Missing** is written `M`. It is a sign and no number.
- Days, times, windows and `zone` are those of rule 1, sections 1 and 2.
- **Refusals.** A question that is refused gets one name and nothing else, the first that holds in the order of its section. A range holds for all of the input, also for a part that has no effect on the answer. *Window* stands for all refusals of rule 1, section 2, in the order there and with the names there (*Window*, *Zone*, *Size*). Lists of different length, or a word that is no choice of an argument, make no question.

> **CHOICE, rounding between the steps.** *Code*: none in these entries, but floating point of 32 or 64 bits. Here exact. It matters in the last digit: with made-up images and each step rounded to millionths, the answer in millionths changed for 119 of 1,000 medians, 119 means, 104 kernel medians and 718 indices of means ([rounding.py](runs/9/rounding.py)).

## 2. The value of one image

Used by sections 4 to 6 here, and by 93 in rule 10.

**Input.** 1 to 8 *sensors*. Each has 0 to 4 masks, from 0 to 65,535; two lists of 0 to 3 lines, for p and for q, as in rule 5, section 3; and `limits`, `none` or `lo`, `hi`, `under` as there, one for both bands. 0 to 10,000 *images* in any order. Each has a time, the number of its sensor, counted from 1, one quality number for each mask of that sensor, from 0 to 65,535 or `M`, and the stored p and q, each a whole number from -10^16 to 10^16, a decimal, or `M`. `below` and `zero`, as in rule 5, section 4.

**Rule.**

1. The image is *clear* by rule 5, section 2, with `allowed` = 0 for each mask: no quality number is `M`, and none has a bit of its mask. In an image that is not clear, p and q are both `M`.
2. Else p and q are the values of rule 5, section 3, as exact fractions. A band outside the limits is `M`, and the other band stays.
3. The *index* of the image is that of rule 5, section 4, `difference`, before its rounding: `M` if p or q is `M`; `M` if one is below 0, with `below` = `none`; if p + q = 0, `M` or 0 by `zero`; else (p - q) / (p + q).

**Refused**, in this order: *Size*: sensors, images, masks or lines. *Sensor*: a mask, a line, a limit, `lo` > `hi`, or an image that names no sensor. *Time*. *Quality*. *Value*, also e outside 0 to 149 when N is `M`. An image with another number of quality numbers than its sensor has masks makes no question; when it names no sensor, this is *Sensor*. In sections 4 to 6 the refusals of the windows come first, so more than 1,000 windows are *Size* before the sensors are looked at.

**The arguments of the code.**

| Entry | Sensors: masks, lines, limits | Other |
|---|---|---|
| 227, and 81 in `cropping_frequency.py` | Landsat 7: 16, no line. Landsat 8: 16, `oli` `back`. Sentinel-2: 3072 for `QA60`, `msi` `back` | p near infrared, q red. `none`, `zero` |
| 81, `hls_interpolated_ndvi.py` | L30 with bands 5 and 4, S30 with B8 and B4: no mask, no line | `none`, `zero` |
| 35, NDVI | Landsat 8: 63 for `QA_PIXEL`, 2072 for `QA_RADSAT`; `reflect`; limits 0 to 1 | `none`, `none` |
| 80, NDMI | Landsat 8: 31 for `QA_PIXEL`, 65535 for `QA_RADSAT`; no line | p band 5, q band 6. `none`, `zero` |
| 175 | Landsat 5 and 7: 24, `reflect`. Landsat 8 and 9: 24, `reflect`, then `oli` `forth` | `none`, `zero` |

`oli`, `msi` and `reflect` are the lines of rule 5, section 3, and the CHOICEs there on bits, direction and unit hold here too. We recommend `unit4` before `msi`, and `back` for 175.

## 3. The class map of a date (155)

**Input.** That of "A series with class maps" in rule 3, section 3b, with these changes. Each map has a *year*, all different, from 1970 to 2199, in the place of its number. Each image has a *day*, and names no map. The first day A, and `length` from 1 to 366 days. A value is the finished NDVI of a pixel at a date. We recommend billionths.

**Rule.**

1. The *window* of an image of day d is the smallest whole number j ≥ 0 with d ≤ A + `length` · (j + 1). So the last day of a window belongs to it, and not to the next.
2. Its map is that of the year in which the day A + `length` · j lies.
3. All else is rule 3, section 3b.

**Answer.** That of rule 3, section 3b, and for each image the year of its map.

**Refused.** *Size*, *Weight*, *Class*, *Limits*, *Value*, *Least*, *Scale*, *Unit*, as there. Then *Date*: A or a day outside 0 to 84,005, a day before A, `length`, or a year of a map, also one that two maps have. Then *Map*: an image whose year has no map. In rule 3 *Map* comes before *Unit*; here it is last, as it needs the dates. The years are all different and from 1970 to 2199, so more than 230 maps are always refused, by *Date* up to 1,000 and by *Size* above.

*Code.* `computing/misc/ndvi_time_series.py:72-73` for A = 1 July, `:278-282` and `:368` for windows of 364 days that share a day, `:387-392` for the map, `:225-236` for the shared day, whose first value stays, if it has one. Without one, as for a class that the first map does not have there, the code takes the value of the next window, which goes by the map of the next year: `toDictionary` drops a missing value before the two are put together (read, and the dropping seen in rule 3). Here such a day is `M`, reason 2. The project's own function was run with stand-ins for Earth Engine from 2017 to 2026: 235 of 235 dates get the map that this rule gives ([check_code.py](runs/9/check_code.py)).

*Where it comes from.* The code alone.

> **CHOICE, 364 days.** *Code*: a window is a day or two shorter than a year, so windows begin earlier each year: on 21 June in 2025. With dates 14 days apart no date up to 2026 gets the map of a wrong crop year. We recommend the crop year of the date itself.
>
> **CHOICE, a year without a map** is refused here. *Code*: Earth Engine stops with an error, as far as we read it.

## 4. The index of two means (80, NDMI)

**Input.** Windows by rule 1, section 2, and `zone`. Section 2. The scale.

**Rule**, for each window:

1. n is the number of its images. P is the mean of p over the images in which p is not `M`, and Q that of q. Their numbers are n_p and n_q, and need not be the same.
2. The first that holds:

   | Reason | When | Answer |
   |---|---|---|
   | 1 | n = 0 | `M` |
   | 2 | n_p = 0 or n_q = 0 | `M` |
   | 3 | `below` = `none`, and P < 0 or Q < 0 | `M` |
   | 4 | P + Q = 0 | `M`, or 0 with `zero` |
   | 0 | else | nearest((P - Q) / (P + Q) · a / b) |

A band below 0 in one image takes part in the mean. Only the means are looked at.

**Answer.** For each window the figure, the reason, n, n_p and n_q. **Refused:** *Window*, those of section 2, *Scale*.

*Code.* `water_rejuventation.py:244-245`, called from the same file (`:384-401`, `:545-564`) and from `zoi4.py:75-80`. The mask is in `gee_computing/utils.py:130-134`. `zone` is 0. The windows differ, but only the second can come out: the callers in the first file go through a function that uses an undefined `proj_id` and always fails, and nothing calls them ([#893](https://github.com/fplaunchpad/core-stack-backend/issues/893)). They are 1 July to 30 October in the first file (`:319-322`), and 1 July to 30 June in `zoi4.py:60-61`. The last day is not in either. Give them as `one`.

> **CHOICE, the window.** *Code*: a year from 1 July. Four months were meant in the file that does not run. We have no reason to prefer one.

> **CHOICE, index of the means or mean of the indices.** *Code*: index of the means, so a bright image counts more. With (2, 1) and (1, 1) it gives 0.2, and the mean of the indices 0.166667. For a year of one pixel we recommend the median of the indices, which is section 5.

## 5. Median and mean of an index (81, 227, 35 NDVI, 175)

**Input.** That of section 4, and `what`: `median`, `mean` or `kernel`.

**Rule**, for each window. n is the number of its images and k that of the images with an index that is not `M`.

1. n = 0: `M`, reason 1. Else k = 0: `M`, reason 2.
2. `median`: put the k indices in order. The middle one, or the mean of the two in the middle when k is even. This is the percentile 50 of rule 1, section 3. `mean`: their sum over k. The answer is nearest(v · a / b), reason 0.
3. `kernel`: for each index D take D². Put these in order, and let s ≤ t be the two in the middle, or s = t the middle one when k is odd. Then v = (tanh(s) + tanh(t)) / 2, and the answer is nearest(v · a / b), reason 0. tanh grows, so this is the median of the values tanh(D²).

**Answer.** For each window the figure, the reason, n and k. **Refused:** *Window*, those of section 2, *Scale*.

**How `kernel` is decided.** With t = 0 the answer is 0. Else the answer is the largest whole number h with v ≥ (2h - 1) · b / (2a), and this is never an equality:

- One number, or s = t: tanh of a fraction other than 0 is no fraction (rule 5, section 4).
- s = 0 < t: the same for t.
- 0 < s < t: with X = e^(2s) and Y = e^(2t), tanh(s) = 1 - 2 / (X + 1). If tanh(s) + tanh(t) were the fraction 2 - r, then r · (XY + X + Y + 1) = 2 · (X + Y + 2). The powers 0, 2s, 2t and 2s + 2t are four different fractions, so their exponentials have no such relation but the one with all factors 0 (Lindemann and Weierstrass). XY has the factor r, so r = 0, and then 2 · (X + Y + 2) = 0, which is false.

So bounds that are close enough always decide. A program with bounds of a fixed width may give `M` with reason 5, but **only when v · a / b lies within 10^-30 of a half**. Ordinary numbers can do that: with one index 0 and the other far from 0, as for (3, 3) and (11, -9) with `use`, v is just below 1/2.

**The arguments of the code.** 227 and 81: `median`, windows `steps` with S = L = 16 and `cut`; in `hls_interpolated_ndvi.py` S from the caller, 14 for the series of a watershed. 35: `mean`, `months`, 14 from June. 175: `kernel`, `year`. All with `zone` 0.

*Code.* `harmonized_ndvi.py:34-171`, `cropping_frequency.py:49-252`, `hls_interpolated_ndvi.py:10-40` and `:226-263`, `gpp.py:288-336`, `rainfall_resistance_resilience.py:155-221`. The median there is taken over all sensors together. Earth Engine's median is exact up to 64 values and approximate above (rule 1, section 3), which a year of four Landsats can pass where orbits overlap.

> **CHOICE, an image counts once.** *Code*: the same place seen in two overlapping images of one day counts twice.

## 6. A month between four cells (36)

**Input.** Windows by rule 1, section 2. `zone` is 0. The *place* of the pixel: `right` and `up`, from 0 to 10^9, in billionths of the distance between two centres of cells, counted from the lower left of the four centres. 0 to 1,000 images as in rule 1, section 5, but each with four stored numbers from -10^6 to 10^6 or `M`: lower left, lower right, upper left, upper right. `lo`, `hi`, `short`, `by`, `what`, `least` and the scale.

**Rule.**

1. A stored number that is not from `lo` to `hi` is `M`: `valid` in rule 1, section 6.
2. With u = `right` / 10^9 and w = `up` / 10^9 the weights are (1 - u)(1 - w), u(1 - w), (1 - u)w and uw. The value of the image at the pixel is that of rule 8, section 3, step 3, with these weights and `short`. It is an exact fraction or `M`.
3. These values are the v of rule 1, section 5. All its steps, reasons and answers hold.

**The order matters.** First the line, then the mean over the images. When all four cells are there in every image, both orders give the same. When one is missing in one image, they do not: see example 11.

**Refused**, in this order: *Window*. *Size*. *Place*. *Image*. *Value*: a stored number, `lo` or `hi` as in rule 1, section 6. *Least*. *Scale*.

**The arguments of the code.** `lo` 0, `hi` 32,700, `start`, `mean`, `leave`. The source is in tenths of a mm for 8 days, so `a` = 100, `b` = 1 gives thousandths of a mm per day.

*Code.* `et_downscale/pet.py:61-100`: the limits, the division by 8, then `resample("bilinear")` for each image, then the mean. The factor 0.1 is in line 33. That `leave` is what Earth Engine does was seen on the cells of GLDAS (rule 8), and was not run on MODIS.

*The place.* **The caller has to work out**, for the centre of the output pixel at longitude λ and latitude φ in degrees, the two numbers C = (180 + λ · cos φ) · 240 - 1/2 and L = (90 - φ) · 240 - 1/2: the whole parts of C and L, rounded down, are the left column and the upper row of the four cells, `right` is the rest of C, and `up` is 1 less the rest of L. Both are then taken in billionths, nearest. This is the grid of MODIS with cells of 1/240 of a degree, from memory and not checked on Earth Engine. When all four cells are there, a place that is wrong by one billionth moves the value of an image by at most 7 · 10^-5 stored units, as two valid cells differ by at most 32,700. When one is missing and `short` = `leave`, there is no such bound close to that cell, as the weights of the others are small there and are divided by their sum. With the lower left missing, 0 at the lower right and 32,700 at the upper left, the place (0, 1) in billionths gives 32,700 and (1, 1) gives 16,350. So beside a gap the figure can hang on the last digit of the place. `short` = `none` has no such jump between two numbers.

> **CHOICE, `by`.** As in rule 1, section 5: we recommend `days`.
>
> **CHOICE, a straight line at all.** It makes no new knowledge of 30 m, only a smooth picture. *Code*: does it. The mean over a watershed changes little.

## 7. Examples

Worked out by hand, but for the values of tanh, and checked by [examples.py](runs/9/examples.py) with [rule.py](runs/9/rule.py): 128 examples with those of rule 10, 0 different. Not verified. The author of a second program should not open rule.py. Unless said, there is one window with all images, one sensor without mask, line and limits, `below` and `zero` are `none`, and the scale is 1,000,000 / 1. An image is written (p, q), an answer as figure, reason, counts.

**Median and mean (section 5)**

| | Images | Answer |
|---|---|---|
| 1 | (3, 1), (2, 1) | 416667, 0, 2, 2. With `a` = 1: 5/12 gives **0**. Rounded for each image first, 1/2 and 1/3 are 1 and 0, and their mean 1/2 gives 1 |
| 2 | (3, 1), (3, 1), (1, 1), `mean`, `a` = 1 | 1/3 gives **0**, 0, 3, 3. Rounded first: 1, 1, 0, and 2/3 gives 1 |
| 3 | (3, 1), (`M`, 1), (-1, 3), (0, 0), (2, 1) | 416667, 0, 5, 2. With `zero` = `zero`: the middle of 0, 1/3, 1/2, so 333333, 0, 5, 3 |
| | mask 16, qualities 0, 16, `M`, 8 for (3, 1), (2, 1), (2, 1), (1, 1) | 250000, 0, 4, 2. A cloud with bit 3 stays |
| | no image. (`M`, 1) and (1, -1) | `M`, 1, 0, 0. `M`, 2, 2, 0 |
| | `steps` from day 0 to 32, 16, 16, `cut`; (3, 1) on day 0, (2, 1) on day 16, (1, 1) on day 32 | 500000, 0, 1, 1; 333333, 0, 1, 1; `M`, 1, 0, 0. The last window is empty |
| 4 | Landsat 8, `oli` `back`: p = (10066330, 25), q = (13421773, 27), the decimals nearest to 0.3 and 0.1 | **469513**. As whole millionths it is 469512 |
| | Sentinel-2, 3000 and 500, `msi` `back` | 721290 with `unit4` first, 726493 as the code |
| 5 | `mean` with the masks 63 and 2072, `reflect`, limits 0 to 1. p = 20000. q = 9000 with qualities 64, 0; q = 7272 with 64, 0; q = 9000 with 72, 0, with 64, 8 and with 64, 4 | 761006, 0, 5, 2. 7272 gives -0.00002, below the limit. Bit 2 of `QA_RADSAT` is not in 2072 |

**Index of the means (section 4)**

| | Images | Answer |
|---|---|---|
| 6 | (2, 1), (1, 1) | 200000, 0, 2, 2, 2. With `a` = 10: **2**. With the mean 3/2 rounded to 2 first: 10/3 gives 3 |
| 7 | (`M`, 1), (3, 1) | 500000, 0, 2, 1, 2 |
| | (-1, 1), (3, 1) | 0, 0, 2, 2, 2: the means are 1 and 1 |
| | (3, -1). (0, 0). (0, 0) with `zero` | `M`, 3, 1, 1, 1. `M`, 4, 1, 1, 1. 0, 4, 1, 1, 1 |
| | none. (`M`, 1) | `M`, 1, 0, 0, 0. `M`, 2, 1, 0, 1 |
| | masks 31 and 65535: (3, 1) with 32, 0; (9, 1) with 16, 0; (9, 1) with 0, 1 | 500000, 0, 3, 1, 1 |

**Kernel (section 5)**

| | Images | Answer |
|---|---|---|
| 8 | (3, 1) | tanh(1/4): 244919, 0, 1, 1 |
| | (1, 0), (2, 1), `a` = 10 | tanh(1) = 0.76159 and tanh(1/9) = 0.11066, mean 0.43612: **4**. Rounded for each image first: 8 and 1, and 4.5 gives 5 |
| 9 | (1, 4), (2, 1), (3, 1) | D is -3/5, 1/3, 1/2, and D² is 9/25, 1/9, 1/4. The middle is 1/4: **244919**. The kernel of the median of D is tanh(1/9) = 110656 |
| | (1, 1), (2, 2). (`M`, 1). None | 0, 0, 2, 2. `M`, 2, 1, 0. `M`, 1, 0, 0 |
| | 20000 and 9000 with mask 24, `reflect`, `oli` `forth` | 547469, 0, 1, 1 |

**Four cells (section 6).** Window from day 0 to 31, `leave`, `start`, `mean`, scale 1. Answer: figure, reason, n, C.

| | Input | Answer |
|---|---|---|
| 10 | place 250000000, 500000000. Day 0, span 8: 80, 160, 80, 160 | weights 3/8, 1/8, 3/8, 1/8, so 100, over 8 is 12.5: 13, 0, 1, 8 |
| | upper right `M`, or 32701 | (30 + 20 + 30) / (7/8) = 640/7, over 8: 11, 0, 1, 8. With `none`: `M`, 2, 0, 0 |
| | place 0, 0, `none`: 80, `M`, `M`, `M` | 10, 0, 1, 8. The others have weight 0 |
| | all `M`. Day 31 | `M`, 2, 0, 0. `M`, 1, 0, 0 |
| 11 | place 500000000, 0. Day 0: 10, `M`, 10, `M`. Day 8: 20, 40, 20, 40. `a` = 8 | 10 and 30, mean **20**, 0, 2, 16. With `none` 30, 0, 1, 8. The mean of each cell first gives 15 and 40, and 27.5 gives 28 |
| 12 | 12 in all cells on day 0, 11 on day 8 | 23/16 gives **1**, 0, 2, 16. Rounded for each image first: 1.5 and 1.375 are 2 and 1, and 1.5 gives 2 |
| 13 | as 10, but on day 27, `days`, `total` | 100 · 4/8: 50, 0, 1, 4. `mean`: 13, 0, 1, 4. With `least` 5: `M`, 3, 1, 4 |

**Class map of a date (section 3).** A is day 17,348, 1 July 2017, `length` 364, one group with the crops 8 to 11, weights 3 and 1. Map 2017: 8, 8. Map 2018: 6, 8. Answer: year; mean, reason, k, K.

| | Input | Answer |
|---|---|---|
| 17 | 10, 20 on the days A, A + 364, A + 365, A + 728 | 2017 for the first two: 12.5 gives 13, 0, 2, 4. 2018 for the others: 20, 0, 1, 1 |
| | day A + 729. Day A - 1 | refused, *Map*. Refused, *Date* |
| 18 | day A: `M`, 20. `M`, `M` | 20, 0, 1, 1. `M`, 3, 0, 0 |
| | map 2017: `M`, 6 | `M`, 2, 0, 0 |
| | `M`, 20 with `least` 250,001 | `M`, 4, 1, 1. One quarter is known |
| 19 | weights 1, 1, values 5, 4, `b` = 10 | 0.45 gives **0**. With NDVI rounded for each pixel first: 1 and 0, and 1/2 gives 1 |

**Refusals with two faults.** `from` 1, `to` 0 and a line with m = 0: *Window*. A line with m = 0 and a time -1: *Sensor*. A time -1 and a decimal with e = 150: *Time*. Quality 65,536 and e = 150: *Quality*. e = 150 in an image outside all windows, with `a` = 0: *Value*. `up` = 10^9 + 1 and a span of 9: *Place*. A stored 10^7 and two images that overlap: *Image*. A stored 10^7 and `least` 0: *Value*.

## 8. What a reader of the figures has to look at

- **A figure from one image looks like one from ten.** Give k beside each median and mean.
- **Clouds stay in** 81 and 227 as the code is ([#63](https://github.com/fplaunchpad/core-stack-backend/issues/63), [#301](https://github.com/fplaunchpad/core-stack-backend/issues/301), [#915](https://github.com/fplaunchpad/core-stack-backend/issues/915)). An exact chain does not repair that.
- **175 has no sign.** Water with -0.6 counts above plants with 0.5, as in example 9.
- **155 for a date between two years**, about 1 July, is of the old year's map, and its NDVI is filled and not seen ([#1029](https://github.com/fplaunchpad/core-stack-backend/issues/1029)).
- **155 follows the class map.** A field that is a crop in one year and not in the next enters and leaves the mean, so a step in the series at 1 July can be a change of pixels.
- **36 between a cell with and one without a number** takes the number that is there. At the edge of a lake or a town it is the evaporation of the fields beside it.
