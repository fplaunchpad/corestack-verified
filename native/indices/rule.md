# The drought indices of a watershed: the rule in words

What `../drought` takes as given for a season: rain and normal rain of each week, VCI, MAI and SPI of each window of four weeks. This rule says how they follow from daily rain and satellite images. The onset and the sown area are not here.

CHOICE marks a decision for the CoRE Stack team.

## Time

- Days of a year are numbered from 1. A leap year is divisible by 4, and not by 100 unless by 400.
- **Standard weeks.** Week w from 1 to 9 starts on day 7(w - 1) + 1. Week w from 10 to 52 starts on 5 March + 7(w - 10) days. 5 March is day 64, or 65 in a leap year. A week ends the day before the next one starts, and week 52 with the year. So week 9 has 8 days in a leap year, and week 52 has 8 days.
- **Windows.** Window s is weeks s to s + 3, for s from 19 to 40. It has 28 days.
- **Composites.** A satellite composite covers 8 days. Composite k, from 0, covers days 8k + 1 to 8k + 8. The program takes the 23 composites 15 to 37 of a year, days 121 to 304. They cover all days of all windows.

Example: window 23 of 2023 is days 155 to 182, 4 June to 1 July. Composite 19 (days 153 to 160) has 6 days in it, and composite 22 (days 177 to 184) also 6.

## Vegetation condition index (VCI)

**Index of an image.** From the near infrared n and another band b of MOD09A1: 10,000 (n - b) / (n + b), to the nearest whole number, halves up. b is red for the NDVI and short-wave infrared (band 6) for the NDWI. Missing when n or b is not in 0 to 16,000, or n + b = 0. An index outside -10,000 to 10,000 is missing.

**Clear.** From the state word q of MOD09A1: bits 0 and 1 are 0 (clear) or 3 (not set), bit 2 (shadow) is 0 and bit 10 (cloud) is 0. 65,535 is no data, and not clear. The other bits do not count.

- CHOICE `cirrus`: bits 8 and 9 say how much thin cirrus there is. An image with cirrus is clear here, as in CoRE Stack.
- In the record a pixel is clear when its value is 1. Any other value is not clear.

**Value of a year.** For a pixel, a window and one index: the highest value of the clear images with at least 4 days in the window. When no clear image has a value, the highest of all images, and the year is *cloudy* for this index. When there is no value at all, missing.

**Range.** The lowest and highest value over the years from the first one (2000) to the season, both included, over the same weeks. Missing years are left out.

- CHOICE `cloudy_years`: whether cloudy years count for the range (issue 219). CoRE Stack: yes. See the README for what it changes.
- CHOICE `growing range`: the range ends with the season, so an early season is measured against fewer years than a late one, and a season can get another VCI when its range is taken over all years. CoRE Stack does the same.
- CHOICE `least`: how many years the range needs, at least 1. CoRE Stack has no limit, which is 1.

**Condition of an index.** (value of the season - lowest) / (highest - lowest). Below 0 it is 0, above 1 it is 1, which can occur only when the season itself is cloudy and does not count. Missing when the value of the season is missing, when fewer than `least` years count, or when highest = lowest.

**Condition of a pixel.** The lower of the two, NDVI and NDWI. When one is missing, the other. Missing when both are.

**VCI of a watershed.** The mean over its cropland pixels with a condition, missing when there is none. In hundredths of a percent, **rounded down**.

Example: values 2000, 6000 and 4000 with the season last give 0.5. Two pixels with 1/3 and 1/2 give 41.666...%, which is 4166. Two with 1/3 and 7/15 give 40% exactly, which is 4000.

## Moisture adequacy index (MAI)

MOD16A2GF gives actual (ET) and potential (PET) evapotranspiration of each composite in tenths of a millimetre, 0 to 32,700. Larger numbers are codes, and missing. Each day gets an eighth of its composite. For a pixel and a window, ET and PET are the sums over the 28 days. A pixel counts when both have a value for every day, and its PET is more than 0.

**MAI of a watershed.** The ET of the cropland pixels that count over their PET, in hundredths of a percent, **rounded up**. More than 1000% is given as 1000%. Missing when no pixel counts.

Example: ET 160, 240, 280, 300, 320 and PET 400, 400, 440, 440, 480 with 2, 8, 8, 8, 2 days: 7520 / 12000 = 62.67%, given as 6267.

## Why down and up

`../drought` calls VCI severe under 40% and MAI severe at 50% or less. A number rounded down is under 4000 exactly when the true one is under 40%. A number rounded up is at most 5000 exactly when the true one is at most 50%. So no level of VCI or MAI changes by rounding, and no class by that of VCI and MAI. With the nearest number, 39.996% would become 40.00% and no longer be severe.

## Rain

Daily rain in whole micrometres on the cells of the rain grid, 0 to 2,000,000. A watershed is a list of pixels, and each pixel takes the rain of one cell.

- **Rain of a week**: the mean over the pixels of the sum over the days of the week, to the nearest micrometre, halves up. Missing when a day is missing for one of the pixels.
- **Normal of a week**: the mean of the same over all years from the first (1981) to the year before the season. Missing when a year is. The season is not in it.
- **Close**: twice the rain is within 1 micrometre of the normal. Only there can rounding decide whether the week is dry. The other rule for little rain, at most 40% of the normal in four weeks, has no such law.

CHOICE `sea`: CoRE Stack leaves cells without data (sea) out of the mean. Here one such cell makes the week missing.

## Standardised precipitation index (SPI)

For the total x of a window and the totals of the same window in the past years (first year to the year before the season), at least one:

1. q = dry years / years, where a year is dry when its total is 0. m = mean of the wet totals.
2. A = ln m - mean of ln over the wet totals. Shape a = (1 + sqrt(1 + 4A/3)) / (4A), scale b = m / a (Thom's estimate).
3. H = q + (1 - q) G(x), with G the gamma distribution of shape a and scale b. H = q when x = 0.
4. H is cut: under 0.000001 it is 0.000001, and over 0.999999 it is 0.999999.
5. SPI is the number with N(SPI) = H, N the standard normal distribution.

The cut gives an SPI to every total. Without rain and without a dry past year H is 0, and no number has N = 0. With the cut SPI is then -4.75. CoRE Stack has the same cut. It never changes the comparison with -1.5.

Missing when x or a past total is missing, with fewer than 3 wet years, or when all wet totals are equal (A = 0), also when other years are dry.

- CHOICE `wet years`: the shape needs only two different totals. Three is what CoRE Stack asks for.
- CHOICE `growing record`: the past years end before the season, so each season has one more than the last.

**What drought needs** is only whether SPI < -1.5. N grows, so that is H < N(-1.5) = 0.066807... No normal deviate has to be computed.

- With q at or above that number, SPI is never below -1.5, whatever the rain. That is 3 dry years in up to 44, and 1 in up to 14.
- With x = 0, H = q is a fraction and the comparison is exact.
- Otherwise it takes bounds of G. These are given to the program and not proved. When they do not decide, the SPI is *open*: it is given as -2,000,000, which `../drought` reads as missing.
- Bounds from floating point are safe only when the wet totals differ enough. A is then a difference of two almost equal logarithms. With totals that differ by 1 in 10,000 an error of G over 0.00000001 was found. The one who makes the bounds has to leave such a window open (`real.py` does it from a shape of 10,000 on).

CHOICE `SPI of a watershed`: of the mean rain of the watershed (here), or the mean of the SPI of its cells (CoRE Stack). The mean of indices is not itself an index of any rain, and comparing it with -1.5 needs the values and not only comparisons.

## Against the published methods and CoRE Stack

| | Manual of 2020 | CoRE Stack, local | CoRE Stack, Earth Engine |
|---|---|---|---|
| VCI | (value - min) / (max - min), lower of NDVI and NDWI (3.2.2) | this rule, but rounded to whole percent for each pixel, and reflectance under 0 or over 16,000 is used, so an index can lie outside -1 to 1 (issue 212) | mean of the images and not the highest, clouds kept, 29 days, NDWI from green and near infrared (issue 33) |
| MAI | ET / PET (3.2.3.2) | this rule, but the sums of each pixel are rounded to 0.1 mm | composites taken as the 8 days before their date (issue 24) |
| Weeks | standard weeks | this rule | weeks counted from the onset |
| Dry week | under half the normal | this rule | 50% less or more, so with the limit itself |
| SPI | gamma distribution | this rule for each cell, then the mean | distance from the mean in standard deviations, no gamma; one total is a daily mean (issue 25) |

The table on CoRE Stack is from reading its code. The local functions for VCI, MAI, SPI and the weeks are run in `compare.py`, the Earth Engine ones are not.
