# Fits and scores: what Earth Engine does, and what looks wrong in CoRE Stack

For [rule_6.md](rule_6.md) and [rule_7.md](rule_7.md). CoRE Stack at revision `800ff992`. For the files used here it is the same as `d5cdc25d`. Runs of 29 December 2026.

## 1. Facts on Earth Engine

Found by 36 small requests ([requests.txt](runs/6/requests.txt) counts them), on made-up images, at single pixels, and on small squares of public collections. The answers are kept in [found.json](runs/6/found.json). Scripts are in `runs/6/`.

| Question | Fact | Script |
|---|---|---|
| `linearFit` of (1, 1), (2, 3), (4, 2) | scale 3/14, offset 1.5: least squares, the first band is x | `facts_1.py` |
| One pair, no pair, or equal x | scale and offset are masked | `facts_1.py` |
| Equal y | scale 0, offset y | `facts_1.py` |
| A pair with a masked half | left out | `facts_1.py` |
| `stdDev` | over n, not n - 1. Of one value it is 0. Masked values are left out | `facts_1.py` |
| A pixel of 30 m in longitude and latitude from a median of MODIS | the value of the MODIS cell under its centre, at 1,681 of 1,681 pixels | `nearest_modis.py` |
| `where` with a masked value, or a masked test | the pixel keeps what it had | `facts_1.py` |
| `min` of two images, one masked | masked | `facts_1.py` |
| 0 / 0 and 5 / 0 | 0 | `facts_1.py` |
| 0 / 0 of two numbers of a feature | 0 | `project_scores.py`, an area without cropland |
| MODIS, NDVI and quality | in one image, July 2022, 72 to 86 E and 9 to 29 N, about 130,000 points 5 km apart: where NDVI is masked, the quality is masked too | `real_get.py` |

## 2. The project's own functions against the words

| Entry | Function | Result |
|---|---|---|
| 82, 228 | `Get_LS_16Day_NDVI_TimeSeries` and `Combine_LS_Modis`, three files, on Earth Engine ([project_fill.py](runs/6/project_fill.py)) | 720 dates of 60 pixels each. 679 have an answer in the rule, and all agree to a millionth, with their marks. In 41 the rule has `M` and the code -1 |
| 57, Earth Engine | `get_spi` ([project_scores.py](runs/6/project_scores.py)) | 12 cells. Equal to our formula with the mean of a day for the window, in 10 cells. In two all past totals are equal: `M`, and 0 in the code |
| 57, local | `gamma_fit` and `spi` ([check_spi.py](runs/6/check_spi.py)) | 3,000 windows, all hundredths equal, also where there is none |
| 62, Earth Engine | `get_monthly_vci` ([project_scores.py](runs/6/project_scores.py)) | 12 areas of one cell and 3 of several. The 10 cells with cropland agree, but for two without a value, where the code has 0. Areas of several cells differ by the parts of pixels at their edge |
| 62, local | `clear_mask`, `normalized_difference`, `window_max`, `vci` ([check_vci.py](runs/6/check_vci.py)) | 1,500 pixels: equal to 0.000015 percent. With the step to 1/10,000 for each index, up to 0.010, and another whole percent in 5 |
| 152 | `classify_checkdams` and `classify_checkdams_updated` ([check_fit.py](runs/6/check_fit.py)) | 3,000 profiles with three settings, all equal |
| 198 | `create_plot`, the texts that it writes ([check_agreement.py](runs/6/check_agreement.py)) | 400 plots. In 103 lines the last digit is one off, by the step to 32 bits and by halves |

scikit-learn is not installed here. For 152 a class of our own does what its `LinearRegression` does: it takes the means off and calls `scipy.linalg.lstsq`. So the code around the fit was run, and not the library. For 198 the drawing is a stand-in, and scipy is version 1.18.

## 3. Not known before

Searches: SPI, VCI, linearFit, gapfill, regression, SummaryQA, NDVI -1, masked pixels mean, stdDev, checkdam, zone distance, ring, NDMI, farthest, MedAE, R², Theil, ModelEval, and the names of the files.

### 1. A gap that cannot be filled becomes an NDVI of -1

`computing/lulc/utils/cropping_frequency.py:303-339`, `computing/misc/hls_interpolated_ndvi.py:79-116`, `computing/plantation/utils/harmonized_ndvi.py:210-247`. The gap is set to -1 first and then replaced by the estimate. When there is no estimate, -1 stays, and it gets the mark of MODIS: 0.8 when that is good. Only the mark 0.2 is dropped later, so -1 goes on into the series and into the filling of other gaps.

There is no estimate when the pixel has fewer than two dates with a value in the year. In the run, a pixel with one value of 0.5 gets -1 with the mark 0.8 or 0.5 at the other dates.

*Mostly refuted.* It needs a pixel with almost no image in a year. [real_minus.py](runs/6/real_minus.py) ran the whole functions on squares of 600 m at a reservoir and in the Western Ghats: no -1 in 4 times 462 pixels. The other way to it, a good quality without a value of MODIS, which [faults_1.md](faults_1.md) left open, was not found in 130,000 points. Not worth an issue by itself. A masked value in place of -1 would be right.

### 2. A crop pixel without a VCI counts as 0% on Earth Engine

`computing/drought/generate_layers.py:881-895`. The sum of VCI leaves out the pixels without a value, and the sum of the cropland that it is divided by does not. With one of three cells at 77.8% and two without a value, the area gets 23.2% (`project_scores.py`). An area without any value gets 0.

*Tried to refute.* It is right that such a pixel has no VCI. How often it occurs: at six real pixels and 270 windows never, as clouds are not masked there and only a reflectance below 0 is. If clouds are masked one day, it would matter at once. Small, and the same lines as question 1 of [#918](https://github.com/fplaunchpad/core-stack-backend/issues/918), which has the 0 of an area without crops.

### 3. The distance of a check dam leaves out the first 300 m

`gee_computing/utils.py:240-287`. The scores are worked out from the pieces 0, 1 and 2 on, and each result is written over the one before. So the third stays, which begins at the ring of 400 m. An NDMI that falls from 0.3 at 100 m to 0.2 at 400 m gives "impactful" and no distance, which is then given as 400 m. From the first piece on it is 550 m ([reader_6.py](runs/6/reader_6.py)). In 123 of 3,000 made-up profiles the first start gives another distance.

*Tried to refute.* The comment says "We will consider up to 3 starting points", and the flag does use all three. The second function takes the best of the three. So the last one alone is hardly meant. **But nothing calls this code**, and #893 asks whether it can go.

### 4. Small, and in code that nothing calls

- *400 m stands for "not found"* (152), `utils.py:279-282`. It is also a distance that can be found.
- *A branch that is never used* (152), `utils.py:265-266` and `273-274`. With a threshold above 0 the best score never ends on a rising piece, as the score before it is higher.
- *A NaN closes the rings up* (152), `utils.py:145-147`. The rings behind it move inwards by 50 m. It cannot happen as things are, since an empty ring is -1 and drops the whole water body.
- *The dictionary is stored as `zoi`* (152), `water_rejuventation.py:479`: distance, flag and scores in one property. Read, not run.
- *The texts of the plot can lie outside it* (198), `ModelEval.py:569`. Their place from left to right is 5% of the largest y, and not of x. When the prediction is over 20 times the loss, they are off the plot. Read, not run.
- *"nan" on the plot* (198) when no cell has any loss. Run.

## 4. Known, seen again here

| Fault | Entry | Issue |
|---|---|---|
| The window is a mean of a day, and the past a total | 57 | 25 |
| -1.5024 is stored as -1.50 and is no trigger | 57 | 210 |
| NDWI from green and near infrared | 62 | 33 |
| An index above 1 from a reflectance below 0, local | 62 | 212 |
| Cloudy years in the range | 62 | 219 |
| A VCI of 0 is given the best class | 62 | 918, question 1 |
| No date-end images, so the last date is filled | 82 | 1029 |
| Clouds in the HLS images, so gaps are not seen | 82 | 301 |
| The code of 152 is called by nothing, and fails | 152 | 893 |
| The code of 198 is called by nothing | 198 | 916 |

`get_Pearson_Correlation_Coefficients` is worked out in `cropping_frequency.py:359` and its result is not used. In the two other files the call is commented out.

## 5. Looked at and refuted

- *The unit of MODIS.* By the formula the fit takes it up: 6,000 and 0.6 give the same filled value.
- *x and y of the fit exchanged.* The first band is x, and it is that of MODIS.
- *A polynomial of degree 8 is too much for floating point.* The largest singular value of its matrix is 10^12 times the smallest. The scores were still right to 0.0000065, against a threshold of 0.01.
- *The 32 bits of the plot.* They move a last digit, and no more in 400 plots.
- *The gamma fit when the past years are almost alike.* For nearly equal years the score has to come close to that of a normal distribution, √6 = 2.4495 in the example of `check_spi.py`. With years that differ by a millionth the code gives 2.4472, and with ten times that 2.4495. Rain is never so even.
- *The rounding of an index to 1/10,000* in the local VCI: see section 2.

Nothing here is posted.
