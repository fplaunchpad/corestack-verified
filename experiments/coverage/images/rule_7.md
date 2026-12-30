# Scores of a season against past years: the rule in words

For 2 calculations of CoRE Stack at revision `800ff992`: 57 is the standardised precipitation index (SPI), and 62 the vegetation condition index (VCI). Draft of 29 December 2026. Both compare a window of about four weeks with the same weeks of other years. The fits of 82, 152, 198 and 228 are in [rule_6.md](rule_6.md). This file is complete without it.

A line with **CHOICE** is a decision that the team should confirm. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does, and has two forms: the *local* one, which the list of all layers runs (`layer_generation_in_order.py:395`), and that of *Earth Engine*, which a request without `compute` gets (`local_compute_helper.py:1602`). [faults_6.md](faults_6.md) has the runs behind the facts, and is not needed to follow the rule.

## 0. What one question takes and gives

| Entry | One question takes | It gives | The full figure of the catalogue? |
|---|---|---|---|
| 57 | the daily rain of one cell, or of the cells of an area with their weights, for the season and the past years | the SPI, and why there is none | yes for a cell, in both forms. For an area section 2 gives the SPI of the rain of the area, and section 2b the mean of the SPI of the cells, as the code does. The differences to the code stand below the table of section 2 |
| 62 | the bands and the quality number of each image, for each cropland pixel | the VCI of the area, and how many pixels stand behind it | yes for Earth Engine. In the local form each index and each pixel is rounded, and here only the answer |

What is proved already:

| Entry | Finished program | What is missing |
|---|---|---|
| 57 | [native/indices](../../../native/indices/README.md) with [native/gamma](../../../native/gamma/README.md): from daily rain to the word whether the SPI is below -1.5 | the number itself, and the score without a gamma distribution |
| 62, local | the same program: from the indices and a clear mark of each image to the VCI, rounded down | the bands and the quality number. `index_of` and `is_clear` are proved there, but the index is rounded to 1/10,000 between them and the VCI |
| 62, Earth Engine | none | all: means of the images, other bands, ranges of 0 |

**For the number of 57** the pieces are there, and two things are missing. native/gamma has bounds of the gamma distribution with a certificate, and Lean says that they are right. They are given in billionths, and here they have to be about a thousand times finer. Inside it works with 60 digits. And for the normal distribution only N(-1.5) has bounds in Lean ([Spi.lean](../../../native/indices/lean/Spi.lean)). With hundredths, about 950 values are needed, or half of them, as N(-e) = 1 - N(e).

## 1. Numbers

- Every input is a whole number or `M`. Sums, products and quotients are exact fractions. An answer is rounded once, when it is given out (but for section 2b, where each cell is rounded too).
- **Nearest**(v) is the largest whole number that is at most v + 1/2, so a half goes up. **Down**(v) is the largest whole number that is at most v.
- **Missing** is written `M`. It is a sign and no number: any whole number can be an input, and an SPI can be any whole number.
- **Scale.** An answer is nearest(v · a / b), with `a` and `b` from 1 to 10^9.
- A **day** is a whole number: the days since 1 January 1970, which is day 0. A **window** (d, e) has the days d, d + 1, ..., e - 1. Here d and e are from 0 to 84,005 and e - d is from 1 to 366. Windows are given in any order, may overlap, and may be the same.

**Refusals.** A question that is refused gets one name and nothing else, the first that holds in the order of its section. A range holds for all of the input, also for a part that has no effect on the answer, and whatever else is missing or empty. Lists that should have one length and have not, or a word that is no choice of an argument, make no question.

## 2. Rain of a window against past years (57)

**Input.**

- 1 to 1,000 cells, each with a weight from 1 to 10^9. For one cell the weight has no effect.
- 0 to 84,005 days of rain. Each has a day from 0 to 84,004, later than that of the one before, and for each cell the rain from 0 to 10^7 or `M`. The code has mm, and here it is in thousandths of a mm.
- `now`, a window, and `past`, a list of 1 to 200 windows.
- `method`: `gamma` or `deviation`. `least`, from 2 to 200. `spread`: `n` or `n-1`. `flat`: `none` or `zero`. The scale, with `a` ≤ 1,000 · `b`.

**The total of a window** is the sum over its days and all cells of weight · rain. It is `M` when one of its days is not in the list or has a cell with `M`.

**Rule.** Let x be the total of `now`, n the number of past windows and p₁ ... pₙ their totals. *Wet* are the past totals above 0, and w is their number. The first that holds gives the reason, with the answer `M`:

| Reason | |
|---|---|
| 1 | x is `M` |
| 2 | one of the past totals is `M` |
| 3 | w < `least` for `gamma`, n < `least` for `deviation` |
| 4 | all wet totals are equal for `gamma`, all past totals are equal for `deviation` with `flat` = `none` |
| 5 | the bounds do not decide, for `gamma` only |

Else the answer is nearest(z · a / b) with reason 0. For `deviation` with `flat` = `zero`, z is 0 when all past totals are equal, whatever x is. `flat` has no effect on `gamma`. In all other cases z is:

**`deviation`.** z = (x - m) / √V, with m = Σp / n and V = Σ(p - m)² / n, or over n - 1 with `spread` = `n-1`.

*Decided without a root.* The answer is the largest whole number k with z ≥ e, where e = (2k - 1) · b / (2a), which is never 0. With D = x - m this holds for e > 0 exactly when D ≥ 0 and D² ≥ e² · V, and for e < 0 exactly when D ≥ 0 or D² ≤ e² · V.

**`gamma`.** ln is the natural logarithm.

1. The share of dry years is q = (n - w) / n, and m is the mean of the wet totals.
2. g = ln m - (the sum of ln over the wet totals) / w. It is above 0, as not all are equal. The *shape* is α = (1 + √(1 + 4g/3)) / (4g).
3. G is the gamma distribution with this shape and the mean m. For x > 0, G = (1 / Γ(α)) · ∫ t^(α - 1) e^(-t) dt from 0 to α · x / m, and Γ(α) is the same integral from 0 to infinity. For x = 0, G = 0.
4. H = q + (1 - q) · G. Then H below 0.000001 is put to 0.000001, and H above 0.999999 to 0.999999.
5. z is the number with N(z) = H, where N(z) = (1 / √(2π)) · ∫ e^(-t²/2) dt from minus infinity to z. N grows, so there is exactly one.

*Decided by bounds.* The answer is the largest whole number k with N(e) ≤ H for e = (2k - 1) · b / (2a). So z is not worked out. Four functions that are no fractions stand behind it: the logarithm, the root in α, the gamma distribution and the normal distribution. A program works with bounds for them, and these can leave a case open. Then it gives `M` with reason 5. **It may do so only when**

- some k has |N(e) - H| ≤ 10^-12, or
- x > 0, and α is below 1 or above 10,000.

In every other case it has to give k. For x = 0, H is the fraction q or a cut one, and the second line is not used.

*How narrow this is.* Between the cuts the answer goes from -4.75 to 4.75. In hundredths, two neighbouring e have values N(e) that are at least 5 · 10^-8 apart, at the ends. In 2,848 made-up windows H came to within 3.4 · 10^-10 of one, and no nearer ([check_spi.py](runs/6/check_spi.py)). The shapes at six real places were 2.5 to 15. We do not know whether a tie can happen: whether N(e) can be a fraction for a fraction e other than 0.

**Answer.** k or `M`, the reason, the number of past totals that are there, and w, the number of those that are above 0. Both numbers are also given with reasons 1 and 2.

**Refused**, in this order: *Size*: cells, days or past windows. *Window*. *Day*: out of range, or not later than the one before. *Rain*. *Weight*. *Least*. *Scale*. `least`, and `a` ≤ 1,000 · `b`, hold for both methods.

**The arguments of the code.**

| | Local | Earth Engine |
|---|---|---|
| window | weeks w to w + 3 of the calendar of standard weeks, 28 days, for w = 19 to 40. A watershed gets those that begin in the week of its onset or later | begins on the day of the onset, or 7, 14, ... days later, to 31 October. 29 days: the same numbers of days in the year, so one date earlier in leap years after February |
| past years | 1981 to the year before the season | the same |
| `method`, `least`, scale | `gamma`, 3, 100 | `deviation` with `n`; no least number, so a single past year gives 0 there, where `least` begins at 2 here; not rounded |
| `flat` | such a cell is meant to have no SPI. The code tests whether a floating-point number is above 0, and with equal wet totals rounding can leave a tiny number above 0. In a run with 20,000 made-up totals, each the same in every year, 2.5% of them got a score with 5 years and 47% with 43 years. A season with a tenth more rain then gets 4.75, the highest score there is | `zero`: the division by a spread of 0 gives 0 (`generate_layers.py:700`) |
| cells | each cell alone, rounded to hundredths, then the mean over the watershed (`mws.py:213`). The weight of a cell is the number of pixels of the watershed in it. Cells without an SPI are left out | each cell alone, then the mean, with the part of the cell that lies in the area as its weight. Cells without a value are left out. **A cell is one of the grid of longitude and latitude** with a step of 5,566 m, as for the greenness in section 3, since the score is made of means and sums over images. It need not be a cell of the rain data |
| `now` | the total | **the mean of a day** ([#25](https://github.com/fplaunchpad/core-stack-backend/issues/25)). The rule does not have this |

*Two differences to Earth Engine*, for a cell and for an area. The code compares the mean of a day with totals, see `now`. And it adds up the days that are there, where a total here is `M` when one is missing. This rule copies neither.

*Where it comes from.* `gamma_fit` says "Thom's maximum-likelihood approximation, as in standard SPI". As we know them, these are Thom (1958) for the shape and McKee, Doesken and Kleist (1993) for the index. The cut and the least number of 3 are only in the code. The deviation is not the SPI of these papers. It is the same only when rain is normally distributed.

> **CHOICE, `method`.** *Code*: both, see the table. We recommend `gamma`. The two were up to 1.28 apart at real cells.
>
> **CHOICE, an area.** *Code*: the mean of the SPI of the cells. A mean of indices is not the index of any rain. We recommend this section, where the rain is added first. Section 2b has the mean. For one cell the two are the same.
>
> **CHOICE, `flat`.** *Code*: Earth Engine `zero`, and this 0 enters the mean of the area. Local `none`. We recommend `none`: where all past years had one total, any other rain is without example, and 0 says that it is the usual one.
>
> **CHOICE, `least`.** *Code*: 3 wet years. We recommend 20 at least; 30 years are often asked for.
>
> **CHOICE, a missing past year.** *Code*: local as here. Earth Engine adds up the days that are there. Two past years that were never recorded should not be in the list.

## 2b. The mean of the scores of the cells (57)

Section 2 adds up the rain of an area and gives it one score. Here each cell gets its own score, and the answer is the mean of these. It is for `deviation` only.

**Input.** That of section 2 without `method`, and two arguments more: `short`, `leave` or `none`, and `fine`, from 1 to 10^12. The scale has `a` ≤ 1,000 · `b` as there.

**Rule.**

1. *Each cell alone.* The score of a cell is the answer of section 2 to the question with this cell only, the weight 1, `deviation`, the same windows, days, `least`, `spread` and `flat`, and the scale `fine` / 1. It is a whole number t, and stands for t / `fine`. The limits of the scale are not asked for here, neither that of `a` alone nor `a` ≤ 1,000 · `b`. A cell for which section 2 gives a reason other than 0 has no score.
2. K is the sum of the weights of the cells with a score, and S the sum of weight · t over them.
3. The first that holds:
   - K = 0: the answer is `M` with reason 1;
   - `short` = `none`, and some cell has no score: `M` with reason 2;
   - else nearest(S / (`fine` · K) · a / b), with reason 0.

**Answer.** The mean or `M`, the reason, K, and the weight of the *flat* cells. A cell is flat when its x and all its past totals are there, there are at least `least` of them, and they are all equal. With `flat` = `none` these cells have no score, and with `zero` they have the score 0 and are in K. Both weights are given with each reason. K says how much of the area speaks.

*Why the cells are rounded.* Each score is a root, and the exact mean is a sum of up to 1,000 roots. We know no simple rule for how many digits of such a sum are needed to round it. So each cell is rounded to 1 / `fine` first, and all after that is exact. A cell is then at most 1 / (2 · `fine`) away from its exact score, and so is their mean. With `fine` = 10^12 the answer can differ from the rounded exact mean only when the exact mean, in units of the answer, lies within 5 · 10^-13 · a / b of a half. Before the scale that is 5 · 10^-13.

**Refused.** As in section 2 and in the same order: *Size*, *Window*, *Day*, *Rain*, *Weight*, *Least*, *Scale*. `fine` out of its range is *Scale* too. A `short` that is no choice makes no question.

*Why no weight is 0 here.* In section 3 the weight is that of the cropland, and an area can have none. Here the weight is the part of the cell that lies in the area. The code has no mask for the rain, and each area lies in some cell. So a list whose weights are all 0 is a mistake, and a weight of 0 is refused as *Weight*, in section 2 as well.

**The arguments of the code.** Earth Engine: `spread` `n`, `flat` = `zero`, `short` = `leave`, not rounded, for which `fine` = 10^12 stands. The two differences of section 2 hold here too. The local form is `gamma`, and so not in this section. It takes `leave` and hundredths, and a half goes to the even number there.

> **CHOICE, `short`.** *Code*: `leave`, both forms. Then an area can get the score of one cell of many, and nothing tells the reader. We recommend `leave` with K next to the answer, and `none` where K is not shown.
>
> **CHOICE, `fine`.** *Code*: local 100, Earth Engine not rounded. We recommend 10^12.

## 3. Greenness of a window against past years (62)

**Input.**

- 0 to 5,000 images. Each has its first day, from 0 to 84,004, later than that of the one before, and is taken to cover 8 days.
- 1 to 1,000 pixels of the area, each with a weight from 0 to 10^9: how much of the cropland of the area it holds. A pixel without cropland has the weight 0 or is left out. **An area without cropland is asked with the weight 0 for all its pixels**, at least one. A pixel with the weight 0 changes no answer, but its numbers have to be in their ranges. Pixels times images is at most 1,000,000. For each pixel and image: red, near infrared and a third band, each from -32,768 to 32,767 or `M`, and a quality number from 0 to 65,535 or `M`.
- 1 to 200 windows. **The last one is the season**, and the others are its past years. The season is part of its own range.
- `inside`: a whole number from 1 to 8, or `start`. `third`: `shortwave` or `green`. `lo` ≤ `hi`, from -32,768 to 32,767. `zero`: `none` or `zero`. `clouds`: `last`, `never` or `all`. `figure`: `largest` or `mean`. `past clouds`: `count` or `leave`. `least`, from 1 to 200. `flat`: `none` or `zero`. `one`: `other` or `none`. `gone`: `leave`, `zero` or `always`. `round`: `down` or `nearest`. The scale.

**Rule.** Steps 1 to 5 are for one pixel.

1. *Images of a window* (d, e). An image with the first day f belongs to it when at least `inside` of the days f to f + 7 are days of the window. With `start` it belongs when f is one.
2. *Two indices* of an image. The value of bands u and v is missing when one of them is `M`, below `lo` or above `hi`. If u + v = 0 it is missing with `zero` = `none`, and 0 with `zero`. Else it is (u - v) / (u + v). The first index has u near infrared and v red. The second has u near infrared and v the third band for `shortwave`, and u the third band and v near infrared for `green`.
3. *Clear.* Write the quality number in binary digits, where digit k counts 2^k. An image is clear when the digits 2 and 10 are 0 and the digits 0 and 1 are both 0 or both 1. `M` is not clear. No other digit is looked at.
4. *Value of a window*, for each index alone. Take the images of the window that have a value for this index. The value of the window is the largest of the values taken, or their mean, by `figure`:
   - with `clouds` = `all`, of all of them. The window is not *cloudy*;
   - else, if some of them are clear, of the clear ones. The window is not cloudy;
   - else, with `last`, of all of them, and the window is *cloudy*;
   - else, with `never`, it is missing.
   
   Without an image that has a value the window is missing, and it is not cloudy.
5. *Condition*, first for each index alone. The *range* is made of the values of all windows, the season too, that are there. With `past clouds` = `leave`, those of cloudy windows are left out, also that of the season. The condition is missing when the season has no value, or when the range has fewer than `least` values. If all values of the range are equal, it is missing with `flat` = `none`, and 0 with `zero`. Else it is (season - smallest) / (largest - smallest), with 0 in place of a number below 0 and 1 in place of one above 1. That can only happen when the season is not in the range.
   
   The condition of the *pixel* is the smaller of the two. If one is missing, it is the other with `one` = `other`, and missing with `none`. If both are, it is missing.
6. *Area.* S is the sum of weight · condition over the pixels with a condition, and K the sum of their weights. K is 0 when no pixel with a weight above 0 has a condition, and so also when all weights are 0. If K = 0, the answer is `M` with reason 1 for `gone` = `leave` and `zero`, and 0 with reason 0 for `always`. Else v = 100 · S / K with `leave`, and 100 · S / (the sum of all weights) with `zero` and `always`. The answer is down(v · a / b) or nearest(v · a / b), by `round`, with reason 0.

**Answer.** The VCI, the reason, K, and the weight of those pixels with a condition whose season was cloudy for at least one index, also for one without a condition. When K = 0 the last one is 0 too. So with `always` a VCI of 0 for want of any value shows by K = 0. K and the reason are the same for an area without cropland and for one whose pixels have no value. The weights of the question tell them apart. With `a` = 100 the VCI is in hundredths of a percent, from 0 to 10,000.

**Refused**, in this order: *Size*: images, pixels, windows, or pixels times images. No pixel at all is *Size* too, as a list that is empty can be a lost one. *Window*: a window, or `inside`. *Day*: out of range, or not later than the one before. *Band*: a band, `lo` or `hi`, or `lo` > `hi`. *Quality*. *Weight*: below 0 or above 10^9. *Least*. *Scale*.

**The arguments of the code.** MOD09A1 has bands 1 red, 2 near infrared, 4 green and 6 shortwave infrared, and `StateQA`. The years are 2000 to the season.

| | Local | Earth Engine |
|---|---|---|
| windows | those of section 2, 28 days | those of section 2, 29 days |
| `inside` | 4 | `start` |
| `third` | `shortwave` | `green` ([#33](https://github.com/fplaunchpad/core-stack-backend/issues/33)) |
| `lo`, `hi` | all but -28,672 ([#212](https://github.com/fplaunchpad/core-stack-backend/issues/212)) | 0, 32,767 |
| `zero`, `flat` | `none`, `none` | `zero`, `zero` |
| `clouds`, `past clouds` | `last`, `count` | `all` |
| `figure`, `least` | `largest`, 1 | `mean`, 1 |
| `one`, `gone` | `other`, `leave` | `none`, `always` |
| rounding | an index to 1/10,000, and cut to -3.2767 and 3.2767, which only bands below 0 can reach. A pixel to a whole percent. A half goes to the even number | none |
| cloudy | the mark of the NDVI alone. That of the NDWI is thrown away (`vegetation.py:142`) | no mark |
| an image | is left out for all pixels when one of its four files is missing | |
| weights | 1 | the part of the pixel that lies in the area, 0 where the mask of the cropland is 0. **A pixel is one of the grid of longitude and latitude** (EPSG:4326) with a step of 500 m, and not one of MODIS |
| no cropland | | 0 divided by 0 is 0: `always` with all weights 0 |
| no image in the season | | the code stops: a band is asked from an image without bands (`generate_layers.py:857`). `always` gives 0 here |

The last image of a year covers 5 or 6 days. No window of the season reaches it.

*The grid on Earth Engine.* A mean over images does not keep the grid of the images. It has the grid of longitude and latitude, and `reduceRegions` with the scale 500 takes its pixels there ([grid.py](runs/7/grid.py)). The pixels of MODIS are 463 m wide. So a pixel of MODIS can be counted twice or never. For the figure of the code the pixels of a question are those of that grid, each with the bands of the pixel of MODIS that is taken for it.

*Where it comes from.* The local code names section 3.2.2 of the *Manual for Drought Management*, updated to December 2020, for the formula and for the lower of the two indices. As we know it, the VCI is from Kogan. Cloud rule, range and rounding are from the code.

> **CHOICE, `round`.** VCI is called severe below 40%. Rounded `down`, a number is below 40.00 exactly when the true one is. We recommend `down`, as in native/indices.
>
> **CHOICE, `past clouds`.** *Code*: `count` ([#219](https://github.com/fplaunchpad/core-stack-backend/issues/219)). We recommend `leave`, with `least` = 10. Then some places get no VCI, and section 5 says where.
>
> **CHOICE, `flat`.** *Code*: local `none`. Earth Engine divides 0 by 0 and gets 0, the worst condition. We recommend `none`. With `zero` and `leave` a greener season can get the worst figure: one past year of 0.2 without clouds and a season of 0.6 under clouds leave a range of one value, and the VCI is 0.
>
> **CHOICE, `gone`.** *Code*: on Earth Engine a pixel without a value counts as 0% ([fault 2](faults_6.md)), and an area without any value gets 0, the worst figure (`generate_layers.py:884`). An area without cropland gets the same 0. That is `always`. We recommend `leave`: `M` when no pixel has a value, and for an area without cropland, where there is no crop that could be bad.
>
> **CHOICE, `lo` and `hi`.** We recommend 0 and 16,000. The second is the end of the range that the maker of the images gives.
>
> **CHOICE, the season in its own range.** *Code*: both forms. A season outside all past years then gets exactly 0 or 100, and how far outside is lost.

## 4. Examples

Each was worked out by hand from the words and then by a program, [examples.py](runs/6/examples.py), but for those of `flat` in 3, of `always` in 15 and 27 to 41, which are in [native/image_scores/examples.py](../../../native/image_scores/examples.py). For the gamma distribution and N the program gave the numbers, and scipy the same.

**Rain.** One cell with weight 1, each window one day long, `least` 3, `a` = 100. An answer is score, reason, past totals, wet ones.

1. `deviation`, past 2 4 4 4 5 5 7 9: m = 5, V = 4. x = 9: 200 0 8 8. 5: 0. 2: -150. x = 9 with `n-1`: V = 32/7, 187.
2. *Halves.* The same with `a` = 1. x = 4: z = -1/2, 0. 6: 1/2, 1. 3 and 7: -1 and 1. 2: -3/2, -1. 8: 3/2, 2.
3. `deviation`: x = 5, past 3 3 3: `M` 4 3 3. x = 3, past 0 0 3: z = √2, 141 0 3 1. x = 5, past 3 4: `M` 3 2 2. With `flat` = `zero`, x = 5 and x = 3 with past 3 3 3: 0 0 3 3. Past 3 3: `M` 3 2 2.
4. *No rain in the window*, `gamma`. Past 0 10 20 30: H = 1/4, -67 0 4 3. Past 0 0 0 10 20 30: H = 1/2, 0 0 6 3. Past 10 20 30: H = 0, cut, -475 0 3 3. And x = 10^7 with 10 20 30: 475.
5. `gamma`, past 10 20 30: g = 0.0959, α = 5.376. x = 5, 10, 20, 30, 60: -246, -129, 14, 115, 324. All numbers times 100: the same. With one dry year more: -66, -46, 43, 132, 332.
6. *Reason 3 before 4.* x = 5, past 0 0 0 10 20: `M` 3 5 2. Past 0 10 10 10: `M` 4 4 3, also for x = 0. x = 0, past 0 10 10: `M` 3 3 2.
7. *Missing.* x `M`, past `M` 10 20: `M` 1 2 2. x = 5: `M` 2 2 2. x = 5, past 10 20 30 `M`: `M` 2 3 3.
8. *Two cells*, weights 1 and 3. Rain (1, 2) now and (4, 0), (1, 1), (2, 4) before: totals 7 and 4, 4, 14. `deviation`, `a` = 1,000: -1/3 over √(200/9), -71 0 3 3. (1, `M`) now: `M` 1 3 3.
9. No day of rain at all, one past window: `M` 1 0 0. A past window of two days of which one is not in the list: `M` 2 0 0.

**Greenness.** One pixel with weight 1, windows of 8 days one after another with one clear image each. `inside` 4, `shortwave`, 0 and 16,000, `none`, `last`, `largest`, `count`, `least` 2, `none`, `other`, `leave`, `down`, `a` = 100. The third band is that of red unless said, so both indices are the same. An index of 0.2 has red 2 and near infrared 3, 0.4 has 3 and 7, 0.6 has 1 and 4. An answer is VCI, reason, K, cloudy weight.

10. 0.2 0.6 0.4: 1/2, 5000 0 1 0. 0.2 0.4 0.6: 10000. 0.6 0.4 0.2: 0 0 1 0.
11. *The smaller one.* Third band 2, 0, 3 in the first series of 10: the second index is 0.2, 1, 0.4, and its condition 1/4. 2500.
12. Third band `M` everywhere: 5000, and with `one` = `none` `M` 1 0 0.
13. *Flat.* 0.4 0.4 0.4: `M` 1 0 0, with `flat` = `zero` 0 0 1 0. The season alone, 0.4, with `flat` = `zero`: `M` 1 0 0, and with `least` 1 as well 0 0 1 0.
14. 0.2 0.6 `M`: `M` 1 0 0. 0.2 `M` 0.4: 10000. The same with `least` 3: `M` 1 0 0.
15. *Area.* Pixel A is the first of 10, with 1/2. Pixel B is 0 0.6 0.2, with 1/3. Pixel C has no value. A and B: 41.66...%, 4166 0 2 0, with `nearest` 4167. Weights 3 and 1: 4583 0 4 0. A and C with the weights 1 and 3: 5000 0 1 0, with `gone` = `zero` 1250. A and C with `always`: 1250 0 1 0. Two times C with `leave` or `zero`: `M` 1 0 0, and with `always` 0 0 0 0. One pixel and no image with `always`: 0 0 0 0.
16. *A cloudy past year.* 0.2 0.6 0.4 where the 0.6 has the quality 1: 5000. `leave`: the range is 0.2 to 0.4, 10000. `never`: 10000.
17. *A cloudy season.* 0.2 0.4 0.6 where the 0.6 has the quality 1: 10000 0 1 1. `leave`: 2 is cut to 1, 10000 0 1 1. `never`: `M` 1 0 0. `all`: 10000 0 1 0.
18. The season has two images, 0.2 clear and 0.6 with the quality 4, after 0.2 and 0.6: 0. `all`: 10000. `all` and `mean`: 5000.
19. *Clear.* 0, 3 and 8 are. 1, 2, 4, 1,024, 65,535 and `M` are not.
20. *Days inside.* A season from day 24 to 32. Its image begins on day 20 or 28: it has 4 days inside and counts. 19 or 29: 3 days, `M` 1 0 0. With `start`, 24 and 31 count, and 20 and 32 do not.
21. *Limits.* 0.2, then x, then 0.4. x with red and third band -1 and near infrared 3: missing, 10000. With 4,000 and 16,000, an index of 0.6: 5000. With 4,001 and 16,001: missing, 10000. With 0 and 0: missing, 10000. 0.4, (0, 0), 0.2 with `zero` = `zero`: the range is 0 to 0.4, 5000.
22. *Green.* `green` turns the second index round. The first series of 10: 1/2 and 1/2, 5000. 0.2 0.6 0.6: 1 and 0, 0 0 1 0.
37. *An area without cropland.* A and B of 15, both with the weight 0: `M` 1 0 0 with `leave` and `zero`, 0 0 0 0 with `always`. The same for A alone with the weight 0, and for one pixel with the weight 0 and no image.
38. *Some pixels without cropland.* A with the weight 0 and B with 5: 3333 0 5 0 with each `gone`. A with the weight 0 and C with 3: `M` 1 0 0 with `leave` and `zero`, 0 0 0 0 with `always`. A with 1, and beside it the cloudy season of 17 with the weight 0: 5000 0 1 0, and with the weights 0 and 1 10000 0 1 1.

**The mean of the scores of the cells.** Each cell has a past of eight years. The past of A is 2 4 4 4 5 5 7 9, so m = 5 and √V = 2. B has the same past unless said. `least` 3, `n`, `flat` = `none`, `short` = `leave`, `fine` = 1,000, `a` = 100. Weights 3 for A and 1 for B. An answer is the mean, the reason, K, the weight of the flat cells.

27. *Weights that differ.* Now A 9 and B 3: scores 2 and -1, (6 - 1) / 4 = 1.25, 125 0 4 0. Weights 1 and 3: (2 - 3) / 4, -25 0 4 0.
28. *Not the score of the rain.* Weights 1 and 1. The past of B is two times that of A, so m = 10 and √V = 4. Now 9 and 14: scores 2 and 1, 150 0 2 0. Section 2 has the total 23 against 15 with √V = 6, 4/3, 133.
29. *A half in the last rounding.* Weights 1 and 1, `a` = 1. Now 9 and 7: 3/2, 2 0 2 0. Now 1 and 3: -3/2, -1 0 2 0.
30. *A cell without a score.* B has `M` in one past year. Now A 9: 200 0 3 0, and with `short` = `none` `M` 2 3 0. The same when B has `M` now.
31. *No cell with a score.* A and B have `M` in one past year each: `M` 1 0 0, with both values of `short`. The same with no day of rain, and with `least` 9.
32. *A flat cell.* The past of B is eight times 5. Now 9 and 9: B has no score, 200 0 3 1, and with `none` `M` 2 3 1. With `flat` = `zero` B has 0: 6 / 4, 150 0 4 1, with both values of `short`. The same for B 5 now.
33. *Flat, but not counted so.* B as in 32 with `M` now, or with `least` 9: its weight is not in the last number. 200 0 3 0 with the `M`, `M` 1 0 0 with the 9.
34. *All flat.* A and B both have eight times 5: `M` 1 0 4 with `none`, and 0 0 4 4 with `flat` = `zero`.
35. *`fine`.* A alone with the past 0 0 3 and 3 now: z = √2. `fine` 10: t = 14, 140 0 3 0. `fine` 1: 100 0 3 0. `fine` 10^12 with `a` = 1,000: 1414 0 3 0. A alone as in 27 and 8 now: 3/2 with `fine` 1 is 2, 200 0 3 0. 2 now: -3/2 is -1, -100 0 3 0.
36. *One cell.* With `fine` = `a` and `b` = 1 the mean is the score of section 2 for this cell: A with 9, 5 and 2 now gives 200, 0 and -150, as in 1. *Refused*: `fine` 0 or 10^12 + 1 *Scale*, also with no day of rain. With a weight of 0 as well: *Weight*.
39. *Rounded after the scale, not before.* A and B with the past 0 2, so m = 1 and √V = 1, weights 1 and 1, `least` 2, `fine` 1, `a` = 2. Now 2 and 1: scores 1 and 0, mean 1/2, times 2 is 1: 1 0 2 0. A mean that is rounded first gives 2.
40. *`n-1` in a cell.* A alone with the weight 1, 9 now, `fine` 100, `n-1`: 187 0 1 0, as in 1.
41. *Dry in all past years.* One cell with the weight 1, past 0 0, 0 now, `least` 2: it is flat. `M` 1 0 1 with `flat` = `none`, and 0 0 1 1 with `zero`.

**Refusals.**

23. *Rain.* No cell: *Size*. One cell and no past window, or 201: *Size*, also with no day of rain. `now` with e = d, or with 367 days: *Window*. A past window to day 84,006, with no day of rain: *Window*.
24. *Rain, one part beside another.* The same day twice: *Day*. 10^7 + 1 on a day outside all windows: *Rain*. (`M`, -1) with the weights 1 and 0: *Rain*. No day of rain: weight 0 *Weight*, `least` 1 *Least*, `a` = 1,001 with `b` = 1 *Scale*, the last also for `deviation`.
25. *Greenness.* No pixel: *Size*. One pixel and no image: accepted, `M` 1 0 0. No window: *Size*. 1,000 pixels with 1,001 images, all `M`: *Size*. No image and `inside` 9, or a window from 5 to 5: *Window*.
26. *Greenness, one part beside another.* Two images of day 8, all `M`: *Day*. An image outside the window with three bands or two missing: 32,768 in the third *Band*, quality 65,536 *Quality*, quality -1 with `clouds` = `all` *Quality*. 32,768 and quality 65,536: *Band*. No image: `lo` 1 and `hi` 0 *Band*, weight -1 *Weight*, `least` 0 *Least*, `b` = 0 *Scale*.

## 5. What a reader of the figures has to look at

[real.py](runs/6/real.py) prints these numbers. They count windows and seasons at one pixel or one cell of each of six places in India, and are no estimate for India.

1. *Both scores compare a place with itself.* An SPI of -1.5 in the dry west and in the Western Ghats are not the same lack of water. A VCI of 30 in a poor field and in a good one are not the same crop.
2. *The SPI knows only the rain of the window.* It says nothing of the weeks before, of water in the ground or of a canal.
3. *A few years are far away.* From 1981 to 2023 there are 43 past totals, and for a normal distribution one year in 44 is below -2. So how far below -2 a season is comes from the shape of the curve, and hardly from years that were seen.
4. *The choice of the method shows at the dry end.* For 3 to 30 July and the seasons 2001 to 2024, below -1.5:

   | | dry west | Chintamani | Western Ghats | Bundelkhand | Bastar | Punjab |
   |---|---|---|---|---|---|---|
   | `gamma` | 2002, 2006 | 2009 | 2002 | 2002 | 2002, 2011, 2015, 2019 | 2002, 2004 |
   | `deviation` | 2002 | none | 2002 | 2002 | the same | 2002, 2004 |
   | largest distance | 1.04 | 0.62 | 0.70 | 1.28 | 0.31 | 0.87 |

   Against the last 20 years only, the gamma score moved by up to 0.52, and one of these eleven seasons, 2006, was not below -1.5.
5. *VCI rests on two extreme years.* One wrong lowest or highest value moves all later seasons.
6. *Many windows have no clear image.* Three windows a year from 25 June, 9 July and 23 July, seasons 2010 to 2024, are 45 at each place. Without a clear image were 1 in the dry west, 5 in Punjab, 23 at Chintamani, 26 in Bundelkhand, 31 in Bastar and 38 in the Western Ghats. The score is then one of clouds. The cloudy weight says so.
7. *The choices decide more than the crop.* With the rounded percent, and levels below 40, below 60 and above, each change below was made alone to the local form with 0 and 16,000. The level changed in this many of 270 windows: `mean` 88, `green` 97, `clouds` = `all` 58, `past clouds` = `leave` 74. With all arguments of Earth Engine it was 125.
8. *The range grows.* A season is compared with the years up to itself. With all years to 2024 in the range, 148 of 270 windows had another VCI, and 31 another level. So the VCI of 2012 and that of 2024 are not measured alike.
9. *Half of the range is not half of the crop.* A VCI of 50 is the middle between two years, and says nothing of a yield.
10. *A low VCI before sowing is a bare field.* In June it can say that the rain was late, or only that this crop is sown later than that of other years.
