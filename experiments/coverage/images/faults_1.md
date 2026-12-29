# One pixel over dates: what Earth Engine does, and what looks wrong in CoRE Stack

For [rule_1.md](rule_1.md) and [rule_2.md](rule_2.md). CoRE Stack at revision `800ff992`. For the files used here it is the same as `d5cdc25d`. Runs of 29 December 2026.

## 1. Facts on Earth Engine

Found by 65 small requests, on constant images, lists of made-up numbers and single pixels of public collections. The answers are kept in [found.json](runs/1/found.json), so they can be read without asking again. Scripts are in `runs/1/`.

| Question | Fact | Script |
|---|---|---|
| Median of an even number | the mean of the two in the middle: 1 2 4 10 gives 3 | `facts_1.py` |
| Percentile between two values | with k values, place k · p / 100. A whole place gives the mean of this value and the next, any other place the value at the next whole place. 95% of 1 to 20 is 19.5, of 1 to 21 it is 20, of 1 to 10 it is 10. 0% is the first, 100% the last | `facts_1.py`; for 1 to 64 values `facts_2.py` |
| Many values | exact up to 64 values, wrong from 65 on: then values are counted in classes. So the documented `maxRaw` seems to be 64 when it is not given. Off by up to 0.4% of the range for evenly spread values, and by more for uneven ones. A median of numbers that grow by powers of 2 was wrong by many orders | `facts_2.py`, `facts_3.py`, `facts_5.py exact` |
| The same for a list and for images | yes, for 100 to 2,000 values | `facts_2.py` |
| Heavy rain limit of real pixels | 816, 2,440 and 2,275 days above 1 mm: 23.265 for 23.248 mm, 23.155 for 23.236, 43.247 for 43.412. Heavy days change in 0, 0 and 2 of 21 years, by one day each | `facts_3.py`, `facts_6.py` |
| Most frequent class with a tie | the lowest one, in any order of the images. Also with 500 against 500. With 3,000 values and one vote more it is still right | `facts_1.py`, `facts_5.py few` |
| Masked values | left out by all: median, mean, sum, count, largest, most frequent, percentile | `facts_1.py` |
| Only masked values | the answer is masked for all, **also the count and the sum**. They are not 0 | `facts_1.py` |
| An empty collection | an image without bands. To select, rename or fill a band of it is an error. With one masked image added first it is a masked image | `facts_1.py` |
| Ends of `filterDate` | the start belongs to it, to the millisecond, and the end does not. The time is that of the beginning of an image. One that begins before the start and ends after it is left out | `facts_1.py` |
| Two images of one time | both are used | `facts_1.py` |
| Time zone | a date without one is UTC. 1 July with `Asia/Kolkata` is 5.5 hours earlier | `facts_1.py` |
| A month later | 1 January gives 1 February, 31 January gives 28 February | `facts_1.py` |
| 32 or 64 bits | sums and means are made in 64 bits: 2^24 + 1 + 1 in 32-bit images gives 16,777,218. Sums of bytes do not run over: 200 + 200 = 400. The type of a mean and a median of 32-bit images is 32 bits, that of a sum 64 | `facts_1.py` |
| Division by 0 | gives 0, and is not masked. So does 0 / 0 | `facts_5.py few` |
| `normalizedDifference` | masked when one of the two is below 0. 0 and 0 gives 0 | `facts_5.py few` |

## 2. The project's own functions against the words

They were loaded from the checkout with stand-ins for the settings, and run on Earth Engine with made-up images.

| Entry | Function | Result |
|---|---|---|
| 81, 227 | `Get_LS_16Day_NDVI_TimeSeries`, three files | 96 dates, all equal |
| 84, 229 | `interpolate_timeseries`, three files, and `interpolate_sar_timeseries` | 72 dates with 49 gaps, all equal. Gaps of exactly 120 and of 121 days are among them |
| 85 | `Get_S1_16Day_VV_VH_TimeSeries` | 6 dates, equal. 0 where there is no image |
| 35 | `make_raw_monthly_ndvi` | one month with six scenes, equal |
| 36, 37 | `build_pet_stack` | 12 months with two gaps, equal |
| 162, 163 | `make_chirps_image`, `make_modis_pet_image` | one month each, equal. 163 without the step to the grid of the rain |
| 166, 167 | `rainfall_index`, the whole function | 84 figures of 21 years, equal. The limit rests on 49 rainy days, so it is exact here. Only 2 days are above it |
| 168 | `fire_index`, the whole function | 84 figures, equal. Values of exactly 300 are among them |
| 170 | `max_wind_index`, the whole function | 63 figures, equal. A speed of exactly 10 is among them |

**Not run.** 8: `generate_run_off` does soil, slope and rain in one piece, and the GPU version downloads a file. Its reducer and its window were only checked alone. 35 for ET: the random forest is an asset. 163: the step to the larger cells.

## 3. Not known before

### 1. The NDVI series has no images on the date where one year ends and the next begins

Filed as [#1029](https://github.com/fplaunchpad/core-stack-backend/issues/1029).

`computing/misc/ndvi_time_series.py:279`, `395`; `computing/misc/hls_interpolated_ndvi.py:36-38`, `226-237`. A year is 364 days, and the dates are 14 days apart, so the last of its 27 dates is the end date. The images are limited to those before the end date, so the window of this date is always empty. Its value is then an estimate from MODIS, or a copy of the date before. The next year begins with the same date and has images for it, but `build_final_class_asset` keeps the first value: `combine(..., overwrite=False)`, line 227-234.

With a made-up image every five days, the last dates of a year ([facts_4.py](runs/1/facts_4.py)):

```
date         2023-06-02  2023-06-16  2023-06-30
images                3           3           0
```

On real images, the function `get_padded_ndvi_ts_image` at three pixels ([facts_7.py](runs/1/facts_7.py)):

```
              year to 1 July 2022          year from 1 July 2022
              2022-06-17  2022-07-01       2022-07-01
Chintamani         0.404       0.404            0.365
Punjab             0.222       0.222            0.439
Bastar             0.405       0.405           -0.005
```

The middle column is kept. In the published series of Chintamani, 114 watersheds and 209 dates, a value is exactly that of the date before in 343 of 912 cases at the ends of the eight years, and in none of 22,800 cases at the other 200 dates (crops, [seams.py](runs/1/seams.py)). For trees it is 345 and 1.

*Tried to refute.* A value filled from MODIS is a fair value, and one date in 26 is few. But it is always the same time of the year, the end of June, when kharif crops are sown. The value from the images is there and is thrown away. And the last of the 27 dates is also the last of the whole series. A year in steps of 16 days does not land on its end, so the other series of one year are not affected. #305 is about the start date when a series is extended, and is another one.

*A way out.* Take images up to 16 days after the end date.

### 2. Days without a MODIS image count as days without fire

`computing/hazards/forestfire_sensitivity/export_fire_index.py:121-158`. The sum, the count, the mean and the largest are set to 0 where nothing is known. There is no image for 2, 9 and 12 days of the years from July 2008, 2015 and 2022 ([facts_6.py](runs/1/facts_6.py)). The 12 days are 11 to 22 October 2022 ([facts_7.py](runs/1/facts_7.py)). Clouds hide more: 33, 60 and 86 days of that year at three pixels.

*Tried to refute.* `MaxFRP` has no value on a day without fire either, so the code cannot tell the two apart from this band alone. `FireMask` can. The docstring says "a continuous daily product". For most forests October is not the season of fires, so the effect of the missing days is small. The effect of clouds is another number in each year. A question for the team, and no wrong sum: a count of the days that were seen would settle it.

### 3. The limit of heavy rain is an approximation

`computing/hazards/rainfall_sensitivity/export_rainfall_index.py:97-102`. `percentile([95])` is used with its own settings, and is not exact above 64 values. The difference was 0.02, 0.08 and 0.17 mm at three pixels, and moved one day each in two of 63 years. *Small.* A larger `maxRaw` should make it exact; we did not try it.

### 4. A gap in only one of the two radar bands is filled with the wrong date

`computing/lulc/utils/cropland.py:74-77`, `96-111`. The times come from the first band, VV, and are used for VH too. Where VH is missing and VV is there, the line has no length, and VH gets the value before the gap. VH -20, gap, gap, -12 on days 0, 16, 32 and 64, with VV on all four, gives -20, -20, -20, -12, and should give -20, -18, -16, -12 ([facts_4.py](runs/1/facts_4.py)).

*Mostly refuted.* All 1,482 images over 76 to 78 E and 13 to 15 N in ten years have VH. Not worth an issue.

## 4. Known, seen again here

| Fault | Entry | Issue |
|---|---|---|
| A window without a radar image is 0 dB | 85 | 178 |
| Clouds stay in the NDVI images | 81, 227 | 301, 63, 915 |
| Images of 8 days go to the month of their first day | 163 | 1008 |
| PET of December, divided by 8 where the image has 5 or 6 days | 36 | 55 |
| Gaps of months are filled more than once | 37 | 993 |
| No land cover in a fortnight becomes water | 8 | 37 |
| A year of 364 days starts earlier each time. The NDVI series does it too: its last year begins on 22 June 2024 | 8, 81 | 280 for the water layers |

## 5. Looked at and refuted

- *Quality 0.2 is compared as a decimal number.* It works: the marks 0.2 are found in all three files.
- *A date of a 16-day series is counted twice or not at all.* With 16 and 16 days each image before the end is in one window. The last window has 12 days and not 16.
- *A month boundary.* The first and the last millisecond of July are in July, and that of August is not.
- *A fill from the month after the next.* 45 days never reach it.

## 6. For the other groups

In `gapfillLSM` (entries 82 and 228) a pixel that has no value of its own and none from MODIS, but whose MODIS quality is good, becomes an NDVI of **-1** with the mark 0.8. It is not dropped, and is used for filling (`hls_interpolated_ndvi.py:79-116` and the same in the two other files, run on made-up values in `facts_4.py quality`). Whether MODIS ever has a good quality without a value was not looked at. With two MODIS images in a window, of quality 0 and 3, the median 1.5 gets the mark 1, that of the pixel's own value.

Nothing here is posted.
