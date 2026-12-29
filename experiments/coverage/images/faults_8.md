# The filled raster, the forests and the SPEI: what the libraries do, and what looks wrong in CoRE Stack

For [rule_8.md](rule_8.md). CoRE Stack at revision `800ff992`. Runs of 30 December 2026. Nothing was asked of Earth Engine, and R is not installed here. Scripts are in `runs/8/`. Those that need a file of the project or of a package take its path as an argument.

## 1. Where the facts come from

| What | Fixed by the project | Read here | Run here |
|---|---|---|---|
| GDAL, `alg/rasterfill.cpp` | 3.6.4 (`installation/environment.yml`) | 3.6.4 and 3.12.0. The steps for the inverse distance are the same | 3.12.2 |
| rasterio, `fill.py` and `_fill.pyx` | no version | `_fill.pyx` 1.3.9 and 1.5.2, `fill.py` 1.3.9 | 1.5.2 |
| SPEI | no version, only named (`compute_spei.R:21-25`) | 1.8.1, and what changed in 1.9.0 | no |
| lmom, lmomco, TLMoments, which SPEI calls | no version | 3.3, 2.5.8, 0.7.5.3 | no |
| Earth Engine | - | the public pages of `decisionTree`, `decisionTreeEnsemble`, `smileRandomForest`, `explain`, `setOutputMode`, `classify`, `train`, `resample` and `arrayArgmax`, and the guides on classification and projections | no |
| geemap, `ml.py` | 0.34.5 | 0.34.5 | no |

## 2. The code against the words

| Entry | Function | Result |
|---|---|---|
| 6 | `_fill_raster_band` with `_invalid_pixel_mask`, taken out of `et_download.py` ([check_fill.py](runs/8/check_fill.py)) | 900 made-up rasters up to 14 by 14. 20,885 gaps without a tie and 2,856 with one agree to 1/1,000 of a unit. 2,992 of the last column agree when the own column counts twice. 528 with a tie were not compared. In 3,143 the rule has `M` and the code 0. All 16,552 valid cells are kept |
| 165 | the answers of R that the package SPEI keeps in its tests ([check_spei.py](runs/8/check_spei.py)) | 29,515 values of 12 places, all hundredths equal. Two are infinite in R, on the side that the rule says. `compute_spei.R` itself was not run |
| 34, 86 | none | nothing was run |

[examples.py](runs/8/examples.py) has the 85 answers of the examples. [sizes_spei.py](runs/8/sizes_spei.py) has the made-up series of 165.

## 3. Not in an issue

Searches: resample, bilinear, GLDAS, composite projection, zones AEZ, random forest, fillnodata, SPEI, ET, `decisionTreeEnsemble`, `MULTIPROBABILITY`, start_year.

### 1. A cell out of reach is filled with 0

`computing/hydrology_gpu/et_download.py:497` sets every gap to 0 before it is filled, and `:528-532` sets the reach to the larger side of the raster. A corner can be farther than that. GDAL leaves such a cell as it is, so it keeps the 0, and `:594` counts it as filled.

*Run*: 5 by 5 cells with 7 in one corner and gaps elsewhere. The opposite corner gets 0, and all others 7.

*Tried to refute.* It needs a raster where one corner has no valid cell within its longer side. The rasters of India have land in every part, so we expect none there. *Small*, but a 0 is a number that nobody would question. The same line gives many zeros as soon as somebody sets a smaller reach.

### 2. The weather for the forest is interpolated on a mean of images

`computing/et_downscale/aet.py:186-191` takes the mean of the GLDAS images first and asks for `resample("bilinear")` after it. The page of `resample` says that it "relies on the input image's default projection being meaningful, and so cannot be used on composites", and that the images should be resampled before. A mean of images has a grid of whole degrees, which was measured before ([faults_3.md](faults_3.md), `facts_4.py`). The comment in `computing/hazards/generate_spei/download_base_datasets.py:343-346` describes this effect for a sum.

*What follows*: either each pixel gets the number of its GLDAS cell of 0.25 degrees, with steps at the edges, or a line between cells that are a whole degree apart, so that most cells are never read. An example for the second: cells of 0.25 degrees with 30 °C, and one with 40 °C that does not hold the centre of a whole degree. The 40 is nowhere in the figure.

*Not run.* It needs one small request. Until then it is a question. `pet.py:67` does it on each image, before the mean, and is right. We did not look into the other places with `resample`. If the models were trained with the same step, a change needs new models.

### 3. One value of minus infinity can spread to its neighbours

SPEI has no lower end in the package. A balance below the end of the fitted curve gives minus infinity: 1 of 14,256 monthly values of the package's own places, 1 of 371 with a shorter reference, and 7 of 42,840 made-up ones. `compute_spei.R:83-121` writes it as it is. `computing/hazards/drought_sensitivity/drought_resistance_resilience.py:227-233` and `:246-255` then interpolate SPEI-3 between four cells of 5.5 km, and compare with -1. Any mean with a part of minus infinity is minus infinity. So all pixels up to one cell away would be in drought, whatever their own cell says. Example: -∞ and +1, a pixel with the weights 0.01 and 0.99: -∞, where with -3 it would be 0.96.

*Run*: the infinite values, not the script and not Earth Engine. Whether the upload keeps an infinite number is not known. *Rare*. To cut the index at -3 or -8 would mend it.

### 4. A later first year changes the reference without a word

`compute_spei.R:46-47` fixes the reference at 2004 to 2024 and `:18-20` warns against touching it. But `R/spei.R:611` of the package takes what the series has, and hides the warning. With `start_year` 2010 the reference is 2010 to 2024. With `end_year` 2023 it ends in June 2024, so January to June have 21 years and July to December 20, and the next run with 2024 changes all earlier values of these months.

*Run with our program of the rule*: 120 made-up series, a start in 2010 in place of 2004. SPEI-3 moves by 0.12 in the median and by up to 1.47, and 249 of 7,200 values change their side of -1.

*Tried to refute.* The default is 2004 and 2024, and the drought layer refuses a raster without the years 2004 to 2024 (`drought_resistance_resilience.py:75-76` and `:101-108`). So the drought layer is safe. *Medium* for any other use of the raster.

### 5. The run for all zones leaves out zone 20

`computing/et_downscale/et_downscale_AEZ.py:29` goes from 2 to 19. The zones are 1 to 20, and only zone 1 has no model (`et_downscale.py:335`).

*Run* with a stand-in ([zones.py](runs/8/zones.py)): 2 to 19. *Tried to refute*: there may be no model for zone 20. We could not look. The same slip as [#196](https://github.com/fplaunchpad/core-stack-backend/issues/196), in another file.

### 6. Two places where GDAL is not even-handed

Not a mistake of CoRE Stack, but it is in its figures.
- *The last column.* A gap there counts the nearest cell above it twice, and also that below. 0 above and 90 to the lower left give 23.5, and the mirror image gives 37.3. *Run.* Source: `alg/rasterfill.cpp:811` and `:828-835`, where the column to the right is held at the last one.
- *Ties.* Which of two equally near cells is taken depends on how the root of their distance is rounded (`:356`). 5 takes the farther column and 13 the nearer. *Run.*

Both concern a strip or single cells. For most uses they do not matter.

### 7. A reach of 0 is no limit

`et_download.py:699-703` allows a largest distance of 0. GDAL reads 0 as "larger side plus 1" (`rasterfill.cpp:423-424`). *Run*: 7 and three gaps with 0 give 7 7 7 7. Nothing passes a 0 today. *Very small.*

## 4. Questions that only a look can answer

1. *How are the trees of 34 joined, and what is in the table?* See section 3 of the rule. One thing should be looked at first. `helper.py:344` cuts each line from the first `#` on. The export of geemap, which the project installs, writes a whole tree on one line with `#` for the end of a line, and its own reader turns them back. Of a tree that was stored so, only the root would be left. The published maps would then have one value everywhere, so the table is probably in another form.
2. *Is the order of the classes of 86 that of their numbers?* `cropland.py:398-403` takes the place of the largest probability and adds 5. The page of `setOutputMode` says that the probabilities are "ordered by classes seen". If this is the order in the training table, the labels depend on which row is first. The maps suggest that it works. A made-up table of three rows in two orders would show it.
3. *Does the trained forest stay the same?* It is made anew in each run. The seed is fixed, but Earth Engine can change its method, and then a year that is worked out later has another classifier than those before. Nothing in the asset says which one.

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
