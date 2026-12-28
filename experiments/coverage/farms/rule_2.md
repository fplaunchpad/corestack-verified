# The water and the drought of a farm: the rule in words

For the farm layer of CoRE Stack at revision `d5cdc25d`. Draft of 28 December 2026. **CHOICE**, `code letters` and *Code* as in [rule_1.md](rule_1.md), which is not needed otherwise. [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong.

| Section | Question | Entry |
|---|---|---|
| 2 | one map from the maps of several zones | 247 |
| 3 | evapotranspiration, corrected by how much is cropped | 248 |
| 4 | the moisture adequacy index of months, season and year | 249 |
| 5 | how often drought comes to a farm, and how strong it is | 253 |
| 6 | the same for moderate and for severe years | 254 |

**The way.** Section 2 is about maps. Between it and section 3 stands the mean of a map over a farm, which [native/overlaps](../../../native/overlaps/README.md) proves with the cropping intensity. Sections 3 and 4 are about one farm and one crop year, sections 5 and 6 about one farm and all its years. Each section can be asked alone.

**What is an input.** AET and PET, the actual and the potential evapotranspiration, are maps of 30 m made by models from satellite images and weather. AET comes from a trained model. The cropping intensity rests on land cover from a trained classifier. The rule takes them as they are.

**Where the rules come from.** The limits 0.5 and 0.25, the months and the correction are only in the code (`et_intersection.py:20-30`, `83-96`). The code names "Shuvam Chakraborty / ET Applications" and no publication. The constants of the correction have no source there.

## 1. Numbers

- Every input and result is a whole number, but for one: the exact corrected year, which section 3 hands to section 4, can be a fraction. **`M` = -10^18 means missing**, and no other number does.
- A **unit** is one ten-thousandth: of a millimetre a day for a month, of a millimetre for a year, of 1 for an index or an intensity.
- **R(a, b)**, for b > 0, is a / b rounded to the nearest whole number, and a half goes up: the largest whole number that is at most a / b + 1/2. For fractions a and b it is the same.
- "Exact" means a fraction that is not rounded. Decisions are made on the numbers that the rule names, exact or rounded.
- **A crop year** y goes from July of y to June of y + 1. Its months have the places 1 to 12, so July is 1, December 6, January 7 and June 12. The months at places 1 to 6 have the days of the calendar in year y, those at places 7 to 12 in y + 1. February has 29 days in a leap year of the Gregorian calendar.
- **Refusals**: the reasons of a section are looked at in the order of its list, each over the whole input, and the first that holds is the answer. There are no figures then.
- **Every number is checked, also one that has no effect** with the arguments that are given, or that belongs to something that is left out. A number that is not whole, where a whole one is asked for, is refused by the reason for this number. An argument that is a word, such as `water`, has only the values that are named. Another word is a mistake of the caller, and the rule has no reason for it.

## 2. One map from several zones

**Input.** `B` and `P`, and a list of maps, of which `K` is the number, one for each zone that the tehsil lies in, in the order of the zones: the one with the most of the tehsil first. All are on the same grid with `P` pixels, and have the same `B` bands. `B` and `P` are given on their own and not taken from the first map. A value is a whole number of millionths of a millimetre, or `M`.

**Rule.** A value is *there* when it is not `M` and

- with `low` = `mark`, it is above -9,999,000,000, which is -9999 mm;
- with `low` = `zero`, it is at least 0.

With `by` = `band`, each pixel and band is looked at alone. It gets the value of the first map in which its value is there.

With `by` = `pixel`, each pixel takes all its bands from one map: the first in which at least one of its bands is there. Bands that are not there in this map are missing, also when a later map has them. Their place is then 0, though the pixel has a map.

**Answer.** For each band, and in it for each pixel, the value and the place of the map that it comes from, 1 to `K`. Without a value that is `M` and 0.

**Refused:** 1. *Size*: `K` not from 1 to 100, `B` not from 1 to 100, or `P` not from 1 to 10^8. 2. *Map*: a map without exactly `B` bands of `P` values. 3. *Value*: not from -10^12 to 10^12 and not `M`.

> **CHOICE, `low`.** *Code*: `mark`, if the file says that -9999 means no data. If it does not say so, the code takes -9999 as a value, puts it in the map, and only then makes it missing. Then no later zone can fill it (fault 2). The rule does not offer this. A value below 0 is never used for a mean of a farm, so we recommend `zero`: then it does not hide a good value.
>
> **CHOICE, `by`.** *Code*: `band`. Then July can come from one zone and August from the next, and AET and PET from different zones. The model of AET is another for each zone, so the values can differ along such a seam. We recommend `pixel`. It keeps the bands of one map together. AET and PET are two questions, and only the places in the answer show whether they come from one zone.
>
> **CHOICE, a zone without a file** is left out of the list. *Code*: the same, with a line in the log. The places then count the maps that are there.
>
> **CHOICE, the grid.** A value stays in its pixel. *Code*: it reads the maps on a new grid that begins at the corner of the farms. That moves each value by up to half a pixel (fault 1).

**Examples.** 2 maps, 2 bands, 4 pixels. The first map: -9,999,000,000, 5, M, -1 and 7, M, M, 8. The second: 2, 3, M, 4 and 6, 6, M, 6.

1. `mark`, `band`: 2, 5, M, -1 from 2, 1, 0, 1. Then 7, 6, M, 8 from 1, 2, 0, 1.
2. `zero`, `band`: 2, 5, M, 4 from 2, 1, 0, 2. The second band is as before.
3. `zero`, `pixel`: M, 5, M, M from 0, 1, 0, 0. Then 7, M, M, 8 from 1, 0, 0, 1.
4. `mark`, `pixel`: M, 5, M, -1 from 0, 1, 0, 1. Then 7, M, M, 8 from 1, 0, 0, 1. In the first pixel the 7 settles the map, and the 2 of the second map is not used.
5. The last value of the second map is 2 · 10^12, which no answer above uses: refused, *Value*.

## 3. Evapotranspiration, corrected

**Input** for one farm: the crop year y. The mean AET of its 12 months, by place, from July, in units a day. The maps of section 2 are in millionths of a mm, and 100 of these are one unit. *Code*: the mean over the farm is rounded to a unit. The cropping intensity `x` of the farm in this year, in units: 10,000 is one crop on all its cropped land.

**The correction.** For a calendar month m from 1 to 12, `k(m)` is

0.65 - 0.0819421836584 · sin(30° · m) - 0.47 · cos(30° · m) mm a day,

rounded to the nearest whole number of 10^-10 mm. These are the numbers:

| m | `k(m)` | m | `k(m)` | m | `k(m)` |
|---|---|---|---|---|---|
| 1 | 2,019,969,684 | 5 | 10,160,608,479 | 9 | 7,319,421,837 |
| 2 | 3,440,359,873 | 6 | 11,200,000,000 | 10 | 4,859,640,127 |
| 3 | 5,680,578,163 | 7 | 10,980,030,316 | 11 | 2,839,391,521 |
| 4 | 8,140,359,873 | 8 | 9,559,640,127 | 12 | 1,800,000,000 |

**Rule.**

1. For a month with AET a, when `x` is there: *corrected* W = a · 10^10 + `x` · `k(m)`, in units of 10^-14 mm a day. It is exact. Without a or without `x` it is missing.
2. *Corrected year*: let S be the sum of W times the days of the month over the months that have W, and T the sum of these days. If no month has W, it is missing. With `gaps` = `skip` it is S. With `gaps` = `empty` it is S if all 12 months have W, else missing. With `gaps` = `scale` it is S · D / T, where D is 365 or 366, the days of the whole crop year. All in 10^-14 mm, and exact. S is a whole number. S · D / T can be a fraction, and is not rounded.

**Answer.** For each month R(W, 10^10), in units a day. For the year R(year, 10^10), in units. The number of months with W. Section 4 takes the exact values: W, and the year as the fraction that it is.

**Refused:** 1. *Year*: not from 1900 to 2098. 2. *Months*: not 12 values. 3. *AET*: not from 0 to 1,000,000 and not `M`. 4. *Intensity*: not from 0 to 30,000 and not `M`.

> **CHOICE, `gaps`.** *Code*: `skip`. A farm with rain months missing then has a year that is too low, and nothing in the row says so ([#220](https://github.com/fplaunchpad/core-stack-backend/issues/220)). The year without correction is scaled when the rasters are made, there with 365 days and each month counted alike. We recommend `empty`, with the number of months beside it.
>
> **CHOICE, the numbers `k(m)`.** *Code*: the formula in floating point. The table is at most 5 · 10^-11 mm a day from it.
>
> **CHOICE, all months are corrected**, with the intensity of the year. *Code*: the same. A farm that has one crop, in kharif, gets the largest correction in June, 1.12 mm a day, and 1.02 in May, when nothing may grow.
>
> **CHOICE, one rounding.** *Code*: it rounds each month to units and adds these up. In 36,000 made-up years the sum differs by up to 129 units, 0.013 mm.

**Examples.** Crop year 2019, with 29 February 2020.

1. AET 10,000 in all months, `x` 10,000. From July: 20,980, 19,560, 17,319, 14,860, 12,839, 11,800, 12,020, 13,440, 15,681, 18,140, 20,161, 21,200. The year: 366 mm and 238.1620 mm of correction, 6,041,620. 12 months.
2. Only December there: 11,800. The year with `skip` 31 · 1.18 mm = 365,800, with `scale` 366 · 1.18 mm = 4,318,800, with `empty` missing. 1 month.
3. AET 0 and `x` 25 in December: exactly 4.5, given as 5.
4. `x` 0: the corrected values are those of AET. `x` missing: all missing, 0 months.
5. *A fraction.* Crop year 2018, 365 days. AET 1 in July and 0 in September, the others missing, `x` 0. S = 31 · 10^10 and T = 61. The year with `scale` is 11,315 · 10^10 / 61, about 185.4918 · 10^10. That is no whole number. It is given out as 185, and section 4 takes the fraction.

## 4. The moisture adequacy index

**Input** for one farm and one crop year: the mean AET and PET of the 12 months, in units a day. The exact corrected months W and the exact corrected year of section 3. `aetyear` and `petyear`, the mean over the farm of the yearly band of each raster, in units of a year. Any of these can be missing. W is a whole number, and the corrected year a whole number or a fraction. That they fit together is not checked: each is used as given, also a W where AET is missing, or a corrected year without a month.

**Rule.**

1. *Water* of a month, in 10^-14 mm a day. With `water` = `raw` it is AET · 10^10. With `water` = `only` it is W. With `water` = `mixed` it is W, and AET · 10^10 where W is missing. Missing when what it needs is missing.
2. *Ratio* of a month: water over PET · 10^10, but at most 1. Missing when the water is missing, or PET is missing or 0. It is exact.
3. *MAI* of a month: R(10,000 · ratio, 1), from 0 to 10,000.
4. *Class* of a month: 2 severe when the ratio is at most 1/4, else 1 moderate when it is at most 1/2, else 0 none. With `decide` = `exact` this is the ratio of step 2. With `decide` = `rounded` it is MAI / 10,000, so an MAI of 2,500 is severe and one of 5,000 moderate. Missing when MAI is.
5. *MAI of the season*: over July to October, the places 1 to 4, R(sum of the MAI that are there, how many). Missing when none is there.
6. *MAI of the year*: R(10,000 · q, 1), where q is exact and at most 1. With `annual` = `band` q is `aetyear` / `petyear`, or 1 if that is above 1. With `annual` = `corrected` it is the corrected year / (`petyear` · 10^10), or 1 if that is above 1. The factor is there because the corrected year is in 10^-14 mm and `petyear` in 10^-4 mm. Missing when `aetyear`, or with `corrected` the corrected year, is missing, or `petyear` is missing or 0.

**Answer.** MAI and class of the 12 months, the MAI of the season, that of the year, and how many of the 12 months had a ratio above 1 before it was cut, with the water of step 1. The year is cut too, but not counted.

**Refused:** 1. *Months*: not 12 values of AET, PET or W. 2. *Rate*: AET or PET not from 0 to 1,000,000 and not `M`. 3. *Corrected*: W below 0, and not missing, or above 5 · 10^16. 4. *Year*: `aetyear` or `petyear` not from 0 to 10^9 and not `M`, or a corrected year below 0, and not missing, or above 2 · 10^19.

> **CHOICE, `water`.** *Code*: `mixed`. A year without land cover then has uncorrected months and looks drier than the others ([#214](https://github.com/fplaunchpad/core-stack-backend/issues/214)). We recommend `only`.
>
> **CHOICE, `annual`.** *Code*: `band`. So the months use the corrected AET and the year the uncorrected one. The year can be lower than each of its months. We recommend that both use the same.
>
> **CHOICE, `decide`.** *Code*: `rounded`. A ratio of 0.50004 is then a dry month. In 36,000 made-up farm-years this changed the class of a month in July to October in 18, and the drought figures of 13 of 4,000 farms. We recommend `exact`.
>
> **CHOICE, the season from rounded months.** Step 5 takes the numbers that are given out, so that a reader can repeat it. *Code*: the same.
>
> **CHOICE, a month with a ratio above 1** is cut to 1. *Code*: the same. It says that such a value comes from maps that do not fit, but the correction makes them too. The count shows how many there are.
>
> **CHOICE, no weights.** Each month counts alike in the season. *Code*: the same.

**Examples**, one month with PET 40,000 and `x` 0.

| AET | MAI | Class, `exact` | Class, `rounded` |
|---|---|---|---|
| 20,000 | 5,000 | 1 | 1 |
| 20,001 | 5,000 | 0 | 1 |
| 20,002 | 5,001 | 0 | 0 |
| 10,000 | 2,500 | 2 | 2 |
| 10,001 | 2,500 | 1 | 2 |
| 50,000 | 10,000 | 0 | 0 |
| 0 | 0 | 2 | 2 |

8. PET 0 or missing: MAI and class are missing.
9. AET 20,000 in July and `x` 10,000: W is 30,980.030316 units, MAI 7,745, class 0. With `raw` 5,000 and class 1.
10. AET 20,000 and `x` missing: `mixed` gives 5,000 and class 1, `only` gives missing.
11. *Season.* July 5,000 and August 5,001, the other two missing: 5,000.5, given as 5,001.
12. *Year.* `aetyear` 6,000,000, `petyear` 8,000,000, corrected year 900 mm: `band` 7,500, `corrected` 10,000. With the corrected year missing: `band` 7,500, `corrected` missing. With `aetyear` missing and the corrected year there: `band` missing, `corrected` 10,000. One never stands in for the other.
13. *The factor.* `aetyear` 4,000,000, `petyear` 8,000,000, corrected year 600 mm = 6 · 10^16: `band` 5,000, `corrected` 7,500. Without the factor 10^10 it would be 10,000.
14. *The fraction.* The corrected year 11,315 · 10^10 / 61 of section 3 and `petyear` 371: `corrected` gives 5,000, from 4,999.78. With the year rounded to 185 first it would be 4,987.
15. *How many above 1.* PET 40,000 in three months, AET 50,000, 40,000 and 30,000, `x` 0: MAI 10,000, 10,000 and 7,500, count 1. In July with AET 30,000 and `x` 10,000, W is 40,980.030316 units: `mixed` gives 10,000 and count 1, `raw` 7,500 and count 0.
16. AET missing, W = 20,000 · 10^10, PET 40,000: `only` and `mixed` give 5,000, `raw` gives missing.
17. *No effect, and refused.* `annual` = `band` and a corrected year of -1, or `annual` = `corrected` and `aetyear` -1: refused, *Year*. `water` = `raw` and a W of -1: refused, *Corrected*.

## 5. How often drought comes

**Input** for one farm: a list of years, and for each the MAI and the class of July, August, September and October, as section 4 gives them. The order of the years has no effect.

**Rule.**

1. A year *counts* when at least `need` of its four months are there. N is the number of years that count. The others are left out of everything.
2. A year that counts is a *drought year* when at least `dry` of its months have class 1 or 2. D is the number of drought years.
3. *Return period*: R(100 · N, D), in hundredths of a year.
4. *Intensity*: for each drought year, the exact mean of its MAI over the months that are there, also those that are not dry. The intensity is the mean of these means, rounded once, in units. A lower number is a stronger drought.

**Answer.** A word, N, D, the return period and the intensity. The word is `no data` when N is 0, `none` when N is above 0 and D is 0, else `drought`. With `no data` and `none` both figures are `M`.

**Refused:** 1. *Need*: not from 1 to 4. 2. *Dry*: not from 1 to 4. 3. *Years*: more than 1,000. 4. *Months*: a year without four MAI and four classes. 5. *Value*: an MAI not from 0 to 10,000 and not `M`, or a class not 0, 1 or 2 and not `M`. 6. *Pair*: a month with one of the two missing and the other there.

That MAI and class fit together is not checked. With `dry` above `need` a year can count and have too few months to be a drought year. It is then a year without drought.

> **CHOICE, `dry`.** *Code*: 1. One dry month of four makes a drought year, also a dry July before late rain.
>
> **CHOICE, `need`.** *Code*: 1. A year with only one month that is not dry counts as a year without drought. We recommend 4 with `dry` = 1, or at least that N is shown.
>
> **CHOICE, no drought.** *Code*: 0 for the return period and missing for the intensity. 0 is lower than 1, which means a drought every year, so a farm without drought is sorted as the worst. The rule gives a word.
>
> **CHOICE, a half goes up.** *Code*: a half goes to the even number, and 9 years with 8 droughts give 1.12. Here it is 1.13. That is the only such case up to 9 years.
>
> **CHOICE, a mean of means.** A year with one month weighs as much as one with four. *Code*: the same, with one more rounding for each year. The two differ by at most 1 unit.

**Examples.** MAI of the five years, with the class in brackets:

| | July | August | September | October |
|---|---|---|---|---|
| a | 3,000 (1) | 4,000 (1) | 8,000 (0) | 9,000 (0) |
| b | 2,000 (2) | 7,000 (0) | 7,000 (0) | 7,000 (0) |
| c | 7,000 (0) | 7,000 (0) | 7,000 (0) | 7,000 (0) |
| d | M | M | M | M |
| e | 2,000 (2) | 3,000 (1) | M | M |

1. `need` 1, `dry` 1: N = 4, D = 3 with a, b and e. Return period 133. The means are 6,000, 5,750 and 2,500, and the intensity is 4,750.
2. `need` 3: N = 3, D = 2, 150, 5,875.
3. `need` 1, `dry` 2: a and e, 200, 4,250.
4. Eight years like a and one like c: 113, 6,000.
5. Only c: `none`, N = 1. Only d, or no year: `no data`.
6. `need` 3 and one year with MAI 10,001 (0) in July and the other months missing. The year would not count, but it is refused, *Value*.

## 6. Moderate and severe years

**Input** and step 1 as in section 5, with `need`. There is no `dry` here.

**Rule.**

2. *Type* of a year that counts. With `kind` = `mode`: the class that most of its months have, among those that are there, and among equals the largest number, the more severe. With `kind` = `worst`: the largest class of its months.
3. For the moderate years, type 1, and for the severe years, type 2, each on its own: D is the number of years of this type, and word, return period and intensity are those of section 5, with the same N.

**Answer.** Word, N, D, return period and intensity for the moderate years, and then for the severe ones.

**Refused:** as in section 5, without *Dry*.

> **CHOICE, `kind`.** *Code*: `mode`. A year with one severe and three good months is a drought year in section 5 and has type 0 here. So the two types do not add up to the drought years. With `worst`, and `dry` = 1 in section 5, they do. We have no recommendation: the two answer different questions, and the layer should say which.
>
> **CHOICE, among equals the more severe.** *Code*: the same. Two months of class 2 and two of class 0 make a severe year. One of class 1, one of class 2 and two of class 0 make a year of type 0, though half of its months are dry.

**Examples**, with the years of section 5.

1. `mode`: a has two of class 1 and two of class 0, so it is moderate. b has type 0. e has one of class 2 and one of class 1, so it is severe. Moderate: N = 4, D = 1, 400, 6,000. Severe: 4, 1, 400, 2,500.
2. `worst`: moderate a, as before. Severe b and e: 4, 2, 200, 4,125.
3. `mode`, `need` 3: moderate 3, 1, 300, 6,000. Severe: `none`, N = 3.
4. One year with 2,000 (2), 4,000 (1), 8,000 (0) and M: severe, 1, 1, 100, 4,667.

## 7. What a reader of the figures has to look at

These follow from the rule as it stands.

1. *The return period is a count and no forecast.* With 9 years the smallest values above 1 are 1.13, 1.29 and 1.5, and a farm with one drought has 9.
2. *The intensity runs the wrong way.* It is an MAI, so 0.2 is a stronger drought than 0.4. It has months that are not dry in it, so it can be above 0.5: example a has 0.6.
3. *A higher cropping intensity makes a farm look wetter.* The correction adds water in proportion to it. A farm that crops twice in one year and once in the next has another MAI, with the same AET and PET.
4. *The correction can hide a drought.* It adds about 1.1 mm a day in July with `x` = 1, also when the rain fails. With PET of 4 mm that is 0.27 of MAI.
5. *The rate of the correction is added to a yearly mean of intensity.* A farm whose crop failed has a low `x` in that year and looks drier than its AET, beside its other years. The drought is then counted partly from the land cover.
6. *MAI is not measured dryness of a crop.* Fallow land, trees and built-up pixels inside a farm have their part in AET.
7. *A seam between zones* can run through a tehsil. Farms on its two sides have models of their own. The places in section 2 show where it is.
8. *Neighbouring farms share pixels.* A pixel of 30 m is about a fifth of an acre, so small farms next to each other have nearly the same figures. They are not independent observations.
9. *The correction does not ask how much of the farm is cropped.* `x` is per land that was ever cropped, and the correction is added to the AET of the whole farm. With AET 1.5 and PET 4 mm in July and one crop, the MAI is 0.649, also when only a tenth of the farm is cropped. With the correction for that tenth alone it would be 0.402, a dry month ([#1018](https://github.com/fplaunchpad/core-stack-backend/issues/1018)). This can matter most of all points here.
10. *`scale` is too low when the monsoon months are missing*, and too high when dry months are. It gives the missing months the mean of the others. A year of 617 mm without July to September becomes 455 mm.
11. *An AET of 0 counts as measured.* If a map has 0 where it has no data, the farm looks severely dry. A PET of 0 makes the month missing.
