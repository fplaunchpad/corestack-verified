# Fits by least squares: the rule in words

For 4 calculations of CoRE Stack at revision `800ff992`: 82 and 228 fill a series of NDVI from the greenness of MODIS, 152 finds how far from a check dam the ground is wetter, and 198 says how well a map of expected forest loss agrees with the loss. Draft of 29 December 2026. The two scores of a season, 57 and 62, are in [rule_7.md](rule_7.md). This file is complete without it.

A line with **CHOICE** is a decision that the team should confirm. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does. [faults_6.md](faults_6.md) says what Earth Engine does, with a run for each fact, and what looks wrong. It is not needed to follow the rule.

## 0. What one question takes and gives

| Entry | One question takes | It gives | The full figure of the catalogue? |
|---|---|---|---|
| 82, 228 | for one pixel the times and the two bands of all images, and the times, values and quality of MODIS | the filled NDVI and its mark at each date | yes, from the bands. Clouds and the lines between sensors come before, by sections 2 and 3 of [rule_5.md](rule_5.md), and the value of MODIS is that of its cell over the pixel. Nothing has to be rounded on the way, as section 3 says under *common unit* |
| 152 | the mean NDMI of each ring | the distance and the impact flag | yes, as the catalogue begins with the rings. They come rounded out of [native/image_areas](../../../native/image_areas/README.md). Section 4 says what that can do |
| 198 | the expected and the actual loss of each cell | the seven figures of the plot | yes. The two areas of a cell are exact sums, entry 197 in [native/judged](../../../native/judged/README.md) |

None of the four is proved in part. The medians in step 2 of section 3 are those of entries 81 and 227, and are here without a rounding between them and the fit.

**No line here has the date as x.** In 82 and 228 the line goes from MODIS to NDVI, in 152 along the rings, and in 198 over cells. Who wants a line along the dates can ask section 5 with the time as x.

## 1. Numbers

- Every input is a whole number or `M`. Sums, products and quotients are exact fractions. An answer is rounded once, when it is given out.
- **Nearest**(v) is the largest whole number that is at most v + 1/2. A half goes up: 2.5 gives 3 and -2.5 gives -2.
- **Missing** is written `M`. It is a sign and no number: any whole number can be an input or an answer.
- **Scale.** An answer is nearest(v · a / b), with `a` and `b` from 1 to 10^9.
- **Median** of k ≥ 1 numbers: put them in order, equal ones side by side. It is the one in the middle, or for an even k the mean of the two in the middle.
- A **day** is a whole number: the days since 1 January 1970, which is day 0. A **time** is in milliseconds since the beginning of day 0 in UTC. A day has 86,400,000 of them. An image is *in* the days from d to e when d · 86,400,000 ≤ time < e · 86,400,000. So the first moment of d belongs to it and that of e does not.

**Refusals.** A question that is refused gets one name and nothing else, the first that holds in the order of its section. A range holds for all of the input, also for a part that has no effect on the answer, and whatever else is missing or empty. A word that is no choice of an argument makes no question.

## 2. The line by least squares

**Given** pairs (x, y) of fractions, n of them. A pair that comes twice counts twice.

- E = n · Σx² - (Σx)².
- When E = 0 there is **no line**. That is so for no pair, for one pair, and when all x are equal. E is never below 0.
- Else the *slope* is (n · Σxy - Σx · Σy) / E, and the *offset* (Σy - slope · Σx) / n.

This is the one line with the least sum of (y - slope · x - offset)². When all y are equal, and E is not 0, the slope is 0 and the offset is y.

**Unit.** The slope is in units of y for one unit of x. If x is a day it is per day, if x is a year it is per year, and if x is the place in a list it is per step.

**Fit.** With F = n · Σy² - (Σy)² and C = n · Σxy - Σx · Σy, the *square* is C² / (E · F), and there is none when E = 0 or F = 0. It is the square of Pearson's correlation and lies from 0 to 1.

## 3. A series filled from another one (82, 228)

**Input.**

- The dates: days `A` ≤ `B` from 0 to 84,005, a step `S` and a length `L` from 1 to 366 days, and `end`: `whole` or `cut`.
- 0 to 10,000 images. Each has a time from 0 to 10^13, and two bands p (near infrared) and q (red) in one unit, each from -10^40 to 10^40 or `M`. Another image can have another unit, as only p and q of one image are compared.
- 0 to 10,000 images of MODIS. Each has a time in the same range, a value from -10^9 to 10^9 or `M`, and a quality from 0 to 3 or `M`: 0 good, 1 marginal, 2 snow or ice, 3 cloud.
- `before` and `after`, 0 to 366 days. `quality`: `median` or `worst`. `fit to`, from 0 to 3. `least`, from 2 to 400. `zero`: `none` or `zero`. The scale.

Both lists can be in any order, which changes no answer, and two images can have one time.

**Rule.**

1. *Dates.* They are d = A, A + S, A + 2S, ... as long as d ≤ B, from 1 to 400 of them.
2. *Own value* of a date. Take the images in the days from d to d + L, or with `cut` from d to the earlier of d + L and B. The value of an image is missing when p or q is `M` or below 0. If p + q = 0 it is missing with `zero` = `none`, and 0 with `zero`. Else it is (p - q) / (p + q). The own value is the median of the values that are there, or missing when there is none.
3. *Value of MODIS* at a date. Take its images in the days from d - `before` to d + `after`. The value is the median of the values that are there, or missing. The quality is the median, or with `worst` the largest, of the qualities that are there, and 3 when there is none. Values and qualities are taken each on their own: an image can give one of them and not the other.
4. *Line.* The pairs are (value of MODIS, own value) of all dates where both are there and the quality is at most `fit to`. With fewer than `least` pairs there is no line, *because* 1. With enough pairs and no line by section 2, *because* 2. Else *because* is 0.
5. *Answer of a date*, the first that holds:

| Way | When | Value | Mark |
|---|---|---|---|
| 0 | there is an own value | the own value | 10 |
| 2 | no value of MODIS | `M` | `M` |
| 3 | no line | `M` | `M` |
| 1 | else | slope · value of MODIS + offset | by the quality g: 8 if g = 0, 5 if g = 1, 2 if g ≥ 2, and 10 if g lies between 0 and 1 or between 1 and 2 |

A filled value is not cut to the range from -1 to 1. It never takes part in the line.

**Answer.** For each date the value with its scale, the way, the mark, and the number of values behind the own value, which is 0 for the ways 1 to 3. For the series: the number of pairs, *because*, the sign of the slope (-1, 0 or 1), and the square of section 2 in nearest millionths. Without a line the last two are `M`. The square is also `M` when all own values of the pairs are equal.

**Refused**, in this order: *Dates*: `A`, `B`, `S`, `L`, `before` or `after` outside its range, or `B` < `A`. *Size*: more than 400 dates, or one of the two lists. *Time*. *Value*: a band or a value of MODIS. *Quality*: a quality, or `fit to`. *Least*. *Scale*.

**The arguments of the code.** `S` = 16 (82 in `cropping_frequency.py`, and 228) or `S` from the caller (82 in `hls_interpolated_ndvi.py`, 14 for the NDVI series of a watershed), `L` = 16, `cut`, as the images end before `B`. `before` = `after` = 8, `median`, `fit to` 3, `least` 2, `zero`. MODIS is `MOD13Q1` as stored, so its unit has no effect on the answer. The mark is 10 times the number of the code. With marks under 3 left out, the answer is the input of [rule_2.md](rule_2.md).

*Common unit.* Without a line between sensors p and q are the two stored numbers. With one, a band is (100,000 v - c) / m, with the reflectance v and m, c from the table of rule 5. The two bands have another m, so p is that of the near infrared times both m, and q that of the red. Both have to be whole:

| Stored | p, and q with the two bands exchanged | Size |
|---|---|---|
| Sentinel-2, whole x, with `unit4` | (10 x - c) of the near infrared times m of the red | below 10^11 for each x up to 65,535 |
| the same as the code does, without `unit4` | (100,000 x - c) of the near infrared times m of the red | below 10^15 |
| Decimals of 32 bits, N / 2^e, as Landsat | (100,000 · N · 2^(E - e) - c · 2^E) of the near infrared times m of the red, where E is the larger e of the two bands. Without a line N · 2^(E - e) | below 10^40 when each decimal is below 8 in size, and is 0 or at least 2^-70 |
| Decimals of 64 bits, as the HLS series, each the double nearest to a whole number of ten thousandths | the value times 10,000, as the whole number that it is meant to be. No line is used there | about 10^4 |

So the caller has to write a stored decimal as N and e, which has no rounding, and has to make these products with whole numbers of any size: they can be too large for 64 bits. In millionths of the reflectance Landsat would be rounded first. The two decimals nearest to 0.3 and 0.1 give 469,513 as they are and 469,512 as millionths, with the line of Landsat 8.

*Which value of MODIS.* A cell of MODIS has 250 m, in another projection than the pixel. The question takes one number for the pixel. *Code*: no `.resample` in the three files that fill, and the pixel gets the number of the cell in which its centre lies. That was so for 1,681 of 1,681 pixels in a square of 1.2 km ([nearest_modis.py](runs/6/nearest_modis.py)). All pixels with their centre in one cell get the same value.

*Which pixel.* 10 or 30 m is the size of a pixel of the output, in longitude and latitude, and not that of a stored one. So several pixels of 10 m can take one cell of Landsat, and at 30 m Sentinel-2 comes from a coarser level of its images, where a number is another one than those stored for 10 m. The question takes the numbers that the output pixel gets.

*Where it comes from.* The code alone, which names no source for the filling. The meaning of the qualities is written in the code, and is that of MODIS.

> **CHOICE, a date without any image of MODIS.** *Code*: the median of no images has no bands, and the next step names two, so the code stops. That is as far as we read it, and was not run. Here `M` with way 2, and the other dates are answered.
>
> **CHOICE, no line and no value of MODIS.** *Code*: the value -1, with the mark of the quality, so it passes for an NDVI ([fault 1](faults_6.md)). Here `M`.
>
> **CHOICE, `fit to`.** *Code*: 3, so clouds in MODIS take part in the line. We recommend 1.
>
> **CHOICE, `least`.** *Code*: 2, and a line through two pairs with different x always fits exactly. We recommend 6 of the 23 dates of a year, which is no more than our judgement.
>
> **CHOICE, `quality`.** *Code*: `median`. With two images of quality 0 and 3 the median 1.5 gets the mark 10, that of an own value. We recommend `worst`.
>
> **CHOICE, a falling line.** With a slope below 0, greener in MODIS becomes less green here. *Code*: used like any other. The rule gives the sign and the square, so that a reader can leave such a series out.

## 4. A profile over rings and its score (152)

**Input.** The means of 4 to 64 rings from the inside to the outside, each from -10^15 to 10^15 or `M`, and a `threshold` from 1 to 10^15 in the same unit. `degree` from 0 to 12. `start`: `first`, `third` or `best`. The outer radius `inner` of the first ring, from 0 to 10^6 m, and the width `apart` of a ring, from 1 to 10^6 m. The scale, for the score only.

**Rule.** The rings have the places i = 0, 1, ..., n - 1.

1. If a ring is `M`, there is no answer: reason 1.
2. *Smooth.* Let P be the polynomial of degree at most g with the least sum of (P(i) - ring i)² over all places, where g is the smaller of `degree` and n - 1. It exists and is the only one. The smoothed values are s(i) = P(i).
3. *Pieces.* Piece j, for j = 0, 1, ..., J - 1, has the places from 3j to 3j + 3, or to n - 1 if that is earlier. J is (n - 1) / 3, rounded up. Two neighbours share a place. Only the last piece can have fewer than four places, and it has at least two. The *slope* m(j) is that of section 2 for the pairs (0, s(3j)), (1, s(3j + 1)), and so on. So it is

   (3 · s(3j + 3) + s(3j + 2) - s(3j + 1) - 3 · s(3j)) / 10 for four places, (s(3j + 2) - s(3j)) / 2 for three, and s(3j + 1) - s(3j) for two. It is a change per ring, and not per metre.
4. *Score.* score(k, j) = -(m(k) + m(k + 1) + ... + m(j)) for 0 ≤ k ≤ j < J. It is above 0 where the profile fell from piece k to piece j.
5. *Impact.* The flag is 1 when some k from 0 to 2 and some j < J with k + 2 ≤ j ≤ k + 5 have score(k, j) ≥ `threshold`. Else it is 0.
6. *Distance.* The starts are k = 0 for `first`, k = 2 for `third`, and k = 0, 1 and 2 for `best`. Look at all these k and all j with k ≤ j ≤ J - 2. **The last piece is never looked at here.** Of those with score(k, j) ≥ `threshold` take the one with the highest score. Of several, the smallest k, and then the largest j. The distance is `inner` + 3 · `apart` · (j + 1), the outer radius of the last ring of the piece. If there is none, the distance is `M` with reason 2.

**The last piece**, J - 1, never gives a distance. For the flag j goes from 2 to 7, so it counts there only when J is from 3 to 8, which is with 8 to 25 rings. With 26 rings or more it counts for neither. With the 29 rings of the code it is piece 9, from 1,450 to 1,500 m, and the flag ends with piece 7, at 1,300 m. *Code*: the same (`utils.py:246`, `254`, `261` in `gee_computing`).

**Answer.** The distance in metres, its reason (0, 1 or 2), the flag, and the score that was taken, with its scale. With reason 1 distance, flag and score are `M`. With reason 2 distance and score are `M`, and the flag is given.

**Refused**, in this order: *Size*: the number of rings. *Value*. *Threshold*. *Degree*. *Rings*: `inner` or `apart`. *Scale*.

**A fit, and yet fixed weights.** The polynomial is fitted anew to each profile. But the places are always 0 to n - 1, so each slope is a sum of the rings with weights that depend on n and `degree` only. The polynomial can be worked out without a system of equations. With p₀ = 1, p₋₁ = 0, and

p(k + 1)(i) = (i - (n - 1)/2) · p(k)(i) - k² (n² - k²) / (4 (4k² - 1)) · p(k - 1)(i),

where the last part is left out for k = 0, s(i) is the sum over k = 0 to g of p(k)(i) · (Σ p(k) · ring) / (Σ p(k)²), with the sums over all places.

*How large it gets.* For 29 rings and degree 8 all weights of all slopes have one common denominator, 710,118,481,800. It has 12 digits. Over 4 to 64 rings it has up to 20 digits with degree 8, and up to 24 with any degree. So no large fractions arise ([check_fit.py](runs/6/check_fit.py)).

*Rounded rings.* If each of 29 rings is off by at most half a unit, a score is off by at most 1.51 units with degree 8. With rings in millionths that is 0.0000015, against a threshold of 0.01. The score that is given is off by as much. The distance and the flag change only when a score is so close to the threshold, or to another score, that such an error can change the order.

*Floating point.* The code works with powers up to 28⁸. Its scores were up to 0.0000065 off, and none of 3,000 made-up profiles got another answer. With the threshold exactly on a score it can fall on either side.

**The arguments of the code.** 29 rings, NDMI, `threshold` 0.01, `degree` 8, `third`, `inner` 100, `apart` 50. A ring without pixels is -1 there, and one such ring drops the water body. Reason 2 is given as 400 m.

*Where it comes from.* The code alone. It names no source for the degree, the pieces, the threshold or the 400 m. Only `generate_zoi_asset_on_gee` calls it, and nothing calls that ([#893](https://github.com/fplaunchpad/core-stack-backend/issues/893)).

> **CHOICE, `start`.** *Code*: works out all three and keeps the last, `third`. A fall in the first six ring steps, from 100 to 400 m, then counts for the impact but not for the distance. A second function in the same file, which nothing calls, has `best`. We recommend `first`.
>
> **CHOICE, 400 m.** *Code*: gives 400 m when no distance was found, which nobody can tell from a found one. Here `M` with reason 2.
>
> **CHOICE, a distance without an impact.** The two are decided on their own, and each can come without the other. *Code*: the same. Its second function gives no distance without an impact.
>
> **CHOICE, one empty ring.** *Code*: no answer for the water body. Another way is to fit to the rings that are there. We have not tried it, and keep the code.

## 5. Two columns that should agree (198)

**Input.** 1 to 1,000 pairs of x (actual) and y (predicted), in one unit, each from -10^15 to 10^15. `cell`, the area of a whole cell in that unit, from 1 to 10^18. `least`, from 2 to 1,000. Two scales: `ratio` for slopes and the square, `area` for areas. No pair has a missing part. The order changes no answer.

**Rule.**

1. *Error*: the median of |x - y|, with the scale `area`. *Percent*: nearest(10,000 · error / `cell`), in hundredths of a percent, with the error before it is rounded.
2. The other five have a reason, the first that holds: 1 with fewer than `least` pairs, 2 when all x are equal. The square also has 3, when all y are equal. With a reason the figure is `M`.
3. *Slope*, *offset* and *square* by section 2. Slope and square have the scale `ratio`, the offset has `area`.
4. *Middle slope* (Theil and Sen): the median of (y₂ - y₁) / (x₂ - x₁) over all two pairs with x₁ < x₂. Two pairs with the same x give nothing. The scale is `ratio`.
5. *Middle offset*: the median of all y, minus the middle slope times the median of all x. The slope is taken before it is rounded, and the scale is `area`.

**Answer.** The seven figures, and for each its reason, 0 when it is a number. Error and percent always have 0.

**Refused**, in this order: *Size*. *Value*. *Area*: `cell`. *Least*. *Scale*: `ratio` or `area`.

**The arguments of the code.** x and y in ha, `cell` = 10,000 ha, `ratio` 10,000 (four decimals), `area` 100 for each ha (two decimals), `least` 2. That is the default of `MCT_FIT_CAL.py:15` and `MCT_PRE_CNF.py:15`; the 100,000 ha in `ModelEval.py:341` are only in a comment. With areas in square metres, `cell` is 10^8 and `area` is 1/100.

*Size.* 1,000 cells of 10,000 ha are 100,000 km². They give up to 499,500 slopes.

*Where it comes from.* The names are those of known methods: Pearson, Theil (1950) and Sen (1968), as we know them. The middle offset has several definitions, and this one is that of the library that the code calls. The guide of the forest code (`PIPELINE_GUIDE.md:368`) asks for the error (MedAE), and not for the others. Only `MCT_FIT_CAL.py` and `MCT_PRE_CNF.py` ask for the plot, and nothing calls these two ([#916](https://github.com/fplaunchpad/core-stack-backend/issues/916)).

> **CHOICE, `least`.** *Code*: none. With two cells that differ in x and in y the square is always 1. We recommend 3 as the least that can disagree with a line.
>
> **CHOICE, all x equal.** *Code*: no plot. `linregress` raises a ValueError in SciPy 1.13 and 1.17, and gives nan only in 1.18. That happens when no cell lost any forest. Here `M` with reason 2.

## 6. Examples

Each was worked out by hand from the words and then by a program, [examples.py](runs/6/examples.py).

**The series.** `A` = 0, `B` = 32, `S` = `L` = 16, `whole`, `before` = `after` = 8, `median`, `fit to` 3, `least` 2, `zero` = `none`, `a` = 10^6, `b` = 1. So the dates are 0, 16 and 32. The own images are (day 0; 3, 1) and (day 32; 2, 2), and those of MODIS (day 0; 6,000; 0), (day 16; 4,500; 0) and (day 32; 3,000; 1). An answer is value, way, mark, number. That of the series is pairs, because, sign, square.

1. The pairs are (6,000, 1/2) and (3,000, 0), so the slope is 1/6,000 and the offset -1/2. Answer: 500,000 0 10 1; 250,000 1 8 0; 0 0 10 1. Series: 2 0 1 1,000,000.
2. *Marks.* The quality of day 16 is 1: mark 5. 2, 3 or `M`: 2.
3. *Two images of MODIS* in place of that of day 16: (day 10; 4,000; 0) and (day 20; 5,000; q). The value is 250,000 again. q = 1: mark 10, and 5 with `worst`. q = 3: 10, and 2 with `worst`.
4. *Ends.* The image of day 16 moved to day 8 counts for date 16 and gives 250,000. Moved to day 24 as (3,000; 1), it counts for date 32, and date 16 is `M` 2 `M` 0. One own image more, (1, 1), a millisecond before day 32: date 16 is 0 0 10 1. (2, 2) at day 32: date 16 is filled.
5. *Median.* One own image more at day 1, (1, 3): date 0 is 0 0 10 2. And (9, 1) at day 15: 500,000 0 10 3.
6. *One pair.* Without the own image of day 32: 500,000 0 10 1, then `M` 3 `M` 0 twice. Series: 1 1 `M` `M`.
7. *Equal x.* All values of MODIS are 6,000: 500,000, `M` 3, 0. Series: 2 2 `M` `M`.
8. *Flat.* The own image of day 32 is (3, 1): 500,000 three times. Series: 2 0 0 `M`.
9. *Two reasons.* Only the first own image and the first of MODIS: dates 16 and 32 have way 2, not 3. An image of day 16 with (`M`; 0) in MODIS: way 2.
10. *Falling, and outside.* Own images (2, 2) at day 0 and (3, 1) at day 32: 0, 250,000, 500,000, and the series 2 0 -1 1,000,000. Example 1 with 12,000 at day 16: 1,500,000 1 8 0.
11. One own image more at day 16, (0, 0): date 16 is filled, and with `zero` it is 0 0 10 1. (5, -1): filled, also with `zero`.
12. `cut`: the last date has no own image. 500,000, then `M` 3 `M` 0 twice. Series: 1 1 `M` `M`.
13. `fit to` 0: series 1 1 `M` `M`. `least` 3: series 2 1 `M` `M`.
14. `B` = 48. Own images (11, 9), (13, 7) and (12, 8) at days 0, 16 and 48, so 0.1, 0.3 and 0.2. MODIS 1, 2, 3 and 4 at the four dates. E = 14, C = 0.3, slope 0.3/14, offset 0.15. Date 32: 214,286 1 8 0. Series: 3 0 1 107,143.
15. No image in both lists: three times `M` 2 `M` 0. Series: 0 1 `M` `M`.

**The profile.** `degree` 8, `third`, 100 m, 50 m, scale 1. An answer is distance, reason, flag, score.

16. 29 rings, 100,000 - 1,000 · i. A straight line stays as it is, and each slope is -1,000. J = 10, so j goes to 8. score(2, 8) = 7,000, and the distance is 100 + 150 · 9 = 1,450. `threshold` 3,000 and 6,000: 1,450 0 1 7,000. 6,001: 1,450 0 0 7,000, as score(k, k + 5) is 6,000. 7,000: the same. 7,001: `M` 2 0 `M`. With `first` or `best` and 7,001: 1,450 0 0 9,000. The rings in the other order rise: `M` 2 0 `M`.
17. *Up to 9 rings* the polynomial of degree 8 meets every ring. 60 50 40 30 30 30 30 20 10: slopes -10, 0, -10. `first`, `threshold` 10: score(0, 0) = score(0, 1) = 10, and the larger j is taken: 400 0 1 10. 11: `M` 2 1 `M`, as score(0, 2) = 20 counts for the flag only. `third` with 10: `M` 2 1 `M`.
18. 40 40 40 30 30 30 30, `first`: the first slope is (90 + 40 - 40 - 120) / 10 = -3. `threshold` 3: 250 0 0 3. 4: `M` 2 0 `M`.
19. *Smoothing.* 0 0 0 0 0 0 -28, `first`. `degree` 1: the line has the slope -84/28 = -3, and `threshold` 3 gives 250 0 0 3. `degree` 8: the first piece is flat, `M` 2 0 `M`. `degree` 0 with `threshold` 1: all is flat, `M` 2 0 `M`.
20. 5 4 3 2, `best`, `threshold` 1: one piece, which is the last. `M` 2 0 `M`.
21. The rings of 16 with the last one `M`: `M` 1 `M` `M`. 29 rings of -1,000,000 are numbers: `M` 2 0 `M`.

**The cells.** `ratio` 10,000, `area` 1, `cell` 100, `least` 3. An answer is slope, offset, square, middle slope, middle offset, error, percent. `M2` is `M` with reason 2.

22. (1, 1) (2, 3) (4, 2), `cell` 40. E = 14, C = 3, F = 6: slope 3/14, offset 3/2, square 9/84. The three slopes are 2, 1/3 and -1/2. Answer: 2143 2 1071 3333 1 1 250.
23. *Equal x.* (0, 0) (0, 4) (2, 2) (2, 8). E = 16, C = 24, F = 140. The four slopes are 1, 4, -1 and 2, so the middle one is 1.5: 15000 2 2571 15000 2 2 200. The middle offset is 3 - 1.5 · 1 = 1.5, which gives 2.
24. (5, 1) (5, 2) (5, 4): five times `M2`, 3, 300. (1, 3) (2, 3) (4, 3): 0 3 `M3` 0 3 1 100. (5, 3) three times: five times `M2`, 2, 200.
25. (1, 2) (2, 4): five times `M1`, 2 (1.5), 150. With `least` 2: 20000 0 10000 20000 0 2 150. One pair (5, 6): five times `M1`, 1, 100.
26. *One far point.* (1, 1) (2, 2) (3, 3) (4, 4) (5, 50): 100000 -18 5525 10000 0 0 0.
27. *Twice as much.* (10, 20) (20, 40) (30, 60): 20000 0 10000 20000 0 20 2000. The square is 1 and the error 20%.

**Refusals.**

28. *Dates.* `A` = 5, `B` = 4 with empty lists. `S` = 0 while MODIS has the time -1 and the quality 4. `A` = 0, `B` = 400, `S` = 1 has 401 dates: *Size*. `B` = 399: accepted.
29. *One list empty, the other not.* No own image and 10,001 of MODIS: *Size*. 10,001 own images and none of MODIS: *Size*. One own image at -1, none of MODIS: *Time*. None of its own, one of MODIS at 10^13 + 1: *Time*.
30. *Beside a missing part, outside all windows.* Own (`M`, 10^40 + 1) at day 900: *Value*. MODIS 10^9 + 1 with quality `M`: *Value*. MODIS `M` with quality 4: *Quality*. Own (`M`, 10^40) at day 0: accepted, `M`. Both lists empty: `fit to` 4 *Quality*, `least` 1 *Least*, `b` = 0 *Scale*. A time of -1, a band too large and a quality 4 at once: *Time*.
31. *Profile.* 3 rings: *Size*. 65 rings of `M` with `threshold` 0: *Size*. `M` 1 2 10^15 + 1 with `threshold` 0: *Value*. Four rings of `M`: `threshold` 0 *Threshold*, `degree` 13 *Degree*, `apart` 0 *Rings*, `a` = 0 *Scale*.
32. *Cells.* None, with `cell` 0: *Size*. 1,001: *Size*. (0, 10^15 + 1) with `cell` 0: *Value*. One pair (0, 0): `cell` 0 *Area*, `least` 1 *Least*, `a` = 0 in `area` *Scale*.

**Four more.**

33. *A median quality that is no whole number.* Example 1 with two images of MODIS at day 32, both 3,000, in place of the one. Their qualities are 1 and 2, so the median is 1.5, and with `fit to` 1 day 32 is no pair: series 1 1 `M` `M`, and day 16 is `M` 3 `M` 0. 0 and 2 have the median 1: the answer of example 1. 0 and 1 with `fit to` 0: no pair. 2 and 3 with `fit to` 2: no pair. 1 and 2 with `fit to` 2: a pair.
34. *Two starts with one score.* 30 20 10 0 20 40 60 50 40 30 30 30 30, `degree` 12, so every ring is met. The slopes are -10, 20, -10 and 0. `threshold` 10: score(0, 0) = score(2, 2) = 10, and nothing is higher. `best` takes the smaller k: 250 0 0 10. `third`: 550 0 0 10.
35. *The last piece.* The rings are -i², `third`. They are a polynomial, so they stay, and piece j has the slope -(6j + 3). 25 rings: the last piece is 7, score(2, 7) = 15 + 21 + 27 + 33 + 39 + 45 = 180, and score(2, 6) = 135 is the highest without it. `threshold` 180: `M` 2 1 `M`. 181: `M` 2 0 `M`. 26 rings: piece 7 is not the last, so 180 gives 1,300 0 1 180. The last is piece 8 with two places and the slope -49. 181: `M` 2 0 `M`, though score(2, 8) = 229.
36. *Bands behind a line*, one image, the value alone. Sentinel-2, 9,500 and 500 stored: with `unit4` p = 95,760 · 105,681 = 10,120,012,560 and q = 5,240 · 100,450 = 526,358,000, so 901,120. As the code does: 100,397,030,317,560 and 5,022,524,108,000, so 904,714. Landsat 8, 5,033,165 / 2^24 and 13,421,773 / 2^27: p = 432,983,095,695,210,240, q = 156,304,976,752,715,680, so 469,513.

## 7. What a reader of the figures has to look at

[real.py](runs/6/real.py) counts dates at one pixel of each of six places in India, July 2022 to June 2023. [reader_6.py](runs/6/reader_6.py) counts made-up profiles and cells. They are no estimate for India.

1. *A filled value is a guess, and the line can be poor.* When each own value was left out in turn and worked out from the others and MODIS, the middle distance was 0.01 to 0.08, and the largest 0.31. That is with clear images only:

   | | dry west | Chintamani | Western Ghats | Bundelkhand | Bastar | Punjab |
   |---|---|---|---|---|---|---|
   | dates of 23 with an own value | 22 | 18 | 15 | 21 | 16 | 19 |
   | square of the line | 0.66 | 0.02 | 0.14 | 0.86 | 0.84 | 0.66 |
   | middle distance | 0.029 | 0.052 | 0.012 | 0.047 | 0.031 | 0.084 |
   | largest | 0.082 | 0.278 | 0.129 | 0.247 | 0.152 | 0.310 |

   At Chintamani MODIS said almost nothing about this pixel, and a filled value is close to the mean of the year. The mark 8 says that the image of MODIS was good. It does not say that the line was.
2. *Clouds that are not masked fill gaps with clouds.* With all images, as the code of the HLS series takes them, each of the six pixels had an own value at every date and nothing was filled. A gap would have been the better answer.
3. *One question, one line.* The yearly layers ask for one year at a time, so the same pixel gets another line in the next year, and a filled value can jump at 1 July without any change on the ground. The layer for planting sites asks for all its years at once (`site_suitability_raster.py:487`, from 1 July of the first year to 30 June after the last), and has one line for all. The filled values of a year are then others in the two layers.
4. *A filled series is smoother than the land*, and it repeats MODIS, which sees 250 m and not 30 m. Fields beside each other become alike.
5. *Noise can look like an impact.* Of 2,000 flat profiles with a random scatter of 0.02 in each ring, 398 were called impactful, and 173 had a distance, most of them far out, 1,300 m in the middle. With a scatter of 0.01 it was 11 and none. How large the scatter of real rings is was not measured. A ring with a few pixels has more of it.
6. *The start hides what is near.* An NDMI that falls from 0.3 at 100 m to 0.2 at 400 m and is flat after gets no distance with `third`, which the code gives as 400 m, and 550 m with `first`. The distance comes in steps of 150 m.
7. *Wetter near a dam is not wetter by the dam.* Fields near water lie lower and are often irrigated from wells. The profile has one year and no comparison with the time before.
8. *A square of 1 is no agreement.* A map that expects three times the loss in every cell has a square of 1, and an error of 600 ha in an example with 100 to 500 ha of loss. Look at the slope and the offset.
9. *An error of 0 can be empty.* When more than half of the cells have no loss in both maps, the error is 0, whatever the others show. In an example with 9 cells, 5 of them empty, the four others are off by 195 to 800 ha.
