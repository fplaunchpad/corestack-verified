# The filled raster, the forests and the SPEI: what the libraries do, and what looks wrong in CoRE Stack

For [rule_8.md](rule_8.md). CoRE Stack at revision `800ff992`. Runs of 30 December 2026. Earth Engine was asked six times, only to read, at points. Its answers are kept in [found.json](runs/8/found.json), but for the trees of the project, of which only the first 700 letters are there, and the test of a missing feature in a deep tree, which `facts_8d.py` prints. R is not installed here. Scripts are in `runs/8/`. Those that need a file of the project or of a package take its path as an argument.

## 1. Where the facts come from

| What | Fixed by the project | Read here | Run here |
|---|---|---|---|
| GDAL, `alg/rasterfill.cpp` | 3.6.4 (`installation/environment.yml`) | 3.6.4 and 3.12.0. The steps for the inverse distance are the same | 3.12.2 |
| rasterio, `fill.py` and `_fill.pyx` | no version | `_fill.pyx` 1.3.9 and 1.5.2, `fill.py` 1.3.9 | 1.5.2 |
| SPEI | no version, only named (`compute_spei.R:21-25`) | 1.8.1, and what changed in 1.9.0 | no |
| lmom, lmomco, TLMoments, which SPEI calls | no version | 3.3, 2.5.8, 0.7.5.3 | no |
| Earth Engine | - | the public pages of `decisionTree`, `decisionTreeEnsemble`, `smileRandomForest`, `explain`, `setOutputMode`, `classify`, `train`, `resample` and `arrayArgmax`, and the guides on classification and projections | six requests |
| geemap, `ml.py` | 0.34.5 | 0.34.5 | no |

## 2. The code against the words

| Entry | Function | Result |
|---|---|---|
| 6 | `_fill_raster_band` with `_invalid_pixel_mask`, taken out of `et_download.py` ([check_fill.py](runs/8/check_fill.py)) | 900 made-up rasters up to 14 by 14. 20,885 gaps without a tie and 2,856 with one agree to 1/1,000 of a unit. 2,992 of the last column agree when the own column counts twice. 528 with a tie were not compared. In 3,143 the rule has `M` and the code 0. All 16,552 valid cells are kept |
| 165 | the answers of R that the package SPEI keeps in its tests ([check_spei.py](runs/8/check_spei.py)) | 29,515 values of 12 places, all hundredths equal. Two are infinite in R, on the side that the rule says. `compute_spei.R` itself was not run |
| 34 | `predict_daily_et` with `build_classifier` and the stored trees of zone 8 ([facts_8d.py](runs/8/facts_8d.py)) | 25 points of one image. 7 have no Landsat numbers and no value in both. 18 are equal to 1/1,000,000 mm per day. The input was the weather already averaged over the day, so the window and the mean over images were not compared |
| 86 | none of the project | only made-up tables ([facts_8b.py](runs/8/facts_8b.py)): the label is right for three orders of the rows |

[examples.py](runs/8/examples.py) has the 85 answers of the examples. [sizes_spei.py](runs/8/sizes_spei.py) has the made-up series of 165.

## 3. Not in an issue

Searches: resample, bilinear, GLDAS, composite projection, zones AEZ, random forest, fillnodata, SPEI, ET, `decisionTreeEnsemble`, `MULTIPROBABILITY`, start_year.

### 1. A cell out of reach is filled with 0

`computing/hydrology_gpu/et_download.py:497` sets every gap to 0 before it is filled, and `:528-532` sets the reach to the larger side of the raster. A corner can be farther than that. GDAL leaves such a cell as it is, so it keeps the 0, and `:594` counts it as filled.

*Run*: 5 by 5 cells with 7 in one corner and gaps elsewhere. The opposite corner gets 0, and all others 7.

*Tried to refute.* It needs a raster where one corner has no valid cell within its longer side. The rasters of India have land in every part, so we expect none there. *Small*, but a 0 is a number that nobody would question. The same line gives many zeros as soon as somebody sets a smaller reach.

### 2. The weather for the forest is smoothed over two degrees

`computing/et_downscale/aet.py:186-191` takes the mean of the GLDAS images first and asks for `resample("bilinear")` after it. The page of `resample` says that this "cannot be used on composites", and that the images should be resampled before. The mean of images has a grid of whole degrees. So Earth Engine takes the mean of the 16 cells of GLDAS in each whole degree, and draws a line between the centres of these.

*Run* ([facts_8c.py](runs/8/facts_8c.py)), 27 December 2022, along 13.4 N. `RootMoist_inst` in kg per m²:

| East | 77.55 | 77.65 | 77.75 | 77.85 | 77.95 | 78.05 | 78.15 |
|---|---|---|---|---|---|---|---|
| as the code | 256 | 263 | 270 | 277 | 283 | 290 | 297 |
| each image resampled, then the mean | 228 | 213 | 217 | 221 | 252 | 291 | 321 |
| the cell of GLDAS | 206 | 206 | 206 | 215 | 215 | 321 | 321 |

To give the mean the grid of GLDAS before `resample` has the same effect as the second row, but for rounding. The whole-degree cells are the means of 16 to 2 millionths ([facts_8d.py](runs/8/facts_8d.py)). At 18 pixels near 78.05 E and 13.4 N, evapotranspiration from the same trees moves by up to 0.24 mm per day, from 1.66 to 1.90. The effect on a year was not worked out.

At the coast of Chennai the code has weather over the sea, as whole-degree cells reach far beyond the land.

*Tried to refute.* `pet.py:67` does it on each image, before the mean, and is right. If the trees were made with weather from this same step, they fit it, and a change needs new trees. The training is not in the repository. We did not look into the other places with `resample`.

### 3. A month below the end of the curve is written as no data

SPEI has no lower end in the package. A balance below the end of the fitted curve gives minus infinity: 1 of 14,256 monthly values of the package's own places, 1 of 371 with a shorter reference, and 7 of 42,840 made-up ones. `compute_spei.R:158-160` gives it to `writeValues` of `raster`, which turns every infinite value into a missing one (`R/writeValues.R:121` of version 3.6-32). So the driest month that a place has had can be the one without a number. `computing/hazards/drought_sensitivity/drought_resistance_resilience.py:246-255` then leaves such a year out, where it should be a year with drought.

*Run*: the infinite values. The writing is from reading the package, and Earth Engine was not asked. *Rare*. To cut the index at -3 or -8 before it is written would mend it. An earlier text here said that the infinite value spreads to its neighbours. The first review of the proof found that it does not reach the file.

### 4. A later first year changes the reference without a word

`compute_spei.R:46-47` fixes the reference at 2004 to 2024 and `:18-20` warns against touching it. But `R/spei.R:611` of the package takes what the series has, and hides the warning. With `start_year` 2010 the reference is 2010 to 2024. With `end_year` 2023 it ends in June 2024, so January to June have 21 years and July to December 20, and the next run with 2024 changes all earlier values of these months.

*Run with our program of the rule*: 120 made-up series, a start in 2010 in place of 2004. SPEI-3 moves by 0.12 in the median and by up to 1.47, and 249 of 7,200 values change their side of -1.

*Tried to refute.* The default is 2004 and 2024, and the drought layer refuses a raster without the years 2004 to 2024 (`drought_resistance_resilience.py:75-76` and `:101-108`). So the drought layer is safe. *Medium* for any other use of the raster.

### 5. Zone 20 has no model, and nothing says so

`computing/et_downscale/et_downscale_AEZ.py:29` goes from 2 to 19, though the zones are 1 to 20. There is no table of trees for zone 20 ([trees_8e.py](runs/8/trees_8e.py): "not found", as for zone 1). So the loop fits the models. But a run for a tehsil of zone 20 asks for that table, as only zone 1 is stopped (`et_downscale.py:335`), and it fails later in Earth Engine with an error that does not name the reason.

*Run*: the request for the tables. The run for a tehsil of zone 20 is from reading. An earlier text here called the loop a fault.

### 6. Two places where GDAL is not even-handed

Not a mistake of CoRE Stack, but it is in its figures.
- *The last column.* A gap there counts the nearest cell above it twice, and also that below. 0 above and 90 to the lower left give 23.5, and the mirror image gives 37.3. *Run.* Source: `alg/rasterfill.cpp:811` and `:828-835`, where the column to the right is held at the last one.
- *Ties.* Which of two equally near cells is taken depends on how the root of their distance is rounded (`:356`). 5 takes the farther column and 13 the nearer. *Run.*

Both concern a strip or single cells. For most uses they do not matter.

### 7. A reach of 0 is no limit

`et_download.py:699-703` allows a largest distance of 0. GDAL reads 0 as "larger side plus 1" (`rasterfill.cpp:423-424`). *Run*: 7 and three gaps with 0 give 7 7 7 7. Nothing passes a 0 today. *Very small.*

## 4. Questions that were answered

1. *The trees of 34.* They are joined by their mean. The table of zone 8 has true ends of lines and no `#`, so `helper.py:344` cuts nothing. The limits of the albedo, from 7,201 to 33,621, answer [#794](https://github.com/fplaunchpad/core-stack-backend/issues/794) for zone 8: this forest was made with the stored numbers. So a change to reflectance needs new trees. Which bands the albedo of the training had cannot be seen from the limits, as both choices give thousands. The other zones were not opened.
2. *The order of the classes of 86* is that of their numbers. "Ordered by classes seen" on the page of `setOutputMode` does not mean the order of the rows. We did not open the training table, so we do not know that its classes are 0, 1 and 2.
3. *The trained forest of 86* came out the same for three orders of the rows. The seed is fixed, but Earth Engine can change its method, and nothing in the asset says which one made it.

## 5. Known already

| | Entry | Issue |
|---|---|---|
| ET below 0 is a gap | 6 | #158 |
| A filled raster is not made again when the raw file changes | 6 | #909 |
| Clouds are not taken out | 34 | #51 |
| Stored numbers in place of reflectance, and the bands and the constant of the albedo | 34 | #794 |
| The first zone, even for a sliver | 34 | #145 |
| A radar gap is 0 dB, for the classifier too | 86 | #178 |
| SPEI for all zones asks for 0 to 19 | 165 | #196 |
| A month that failed is not fetched again | 165 | #355 |
| No first year, or years as text | 165 | #779, #905 |
| Demand in leap years | 165 | #1008 |

## 6. Looked at and found right

- The places of the months in `compute_spei.R:103-117`: March, June, September and December, and June from the second year on.
- The names of the bands, `:132-148`, have the same order.
- `PWM` sorts its input, so the order of the years does not matter.
- SPEI 1.8.1 counts months from the start of the reference where it should count from the start of the series, when a reference has equal sums (`R/spei.R:635` and `:654`; mended in 1.9.0). Here the reference always begins in a January, so these are months of the same name, which have no value anyway.
- The sums of 3 and 12 months: the weights of the package are 1/3 · 3 and 1/12 · 12, which are 1 in 64 bits too.

## 7. What was filed, and a comment that was not posted

Fault 2 is filed as [#1034](https://github.com/fplaunchpad/core-stack-backend/issues/1034), with a run of its own for 1 November 2022.

**A comment for #794**

> The model for zone 8 was trained on the raw values. Its trees split on `Albedo` between 7201 and 33621, while an albedo from reflectance is below 1. Hence, we should not switch `aet.py` to reflectance without retraining it. The trees don't tell which bands were used for `Albedo`. I have not looked at the models of the other zones.
