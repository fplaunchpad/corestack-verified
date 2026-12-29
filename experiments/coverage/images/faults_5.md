# Arithmetic of one image: what Earth Engine does, and what looks wrong in CoRE Stack

For [rule_5.md](rule_5.md). CoRE Stack at revision `800ff992`. For the files used here it is the same as `d5cdc25d`. Runs of 29 December 2026.

## 1. Facts on Earth Engine

Found by 59 small requests ([requests.txt](runs/5/requests.txt) counts them), on made-up images and at single pixels of public collections. The answers are kept in [found.json](runs/5/found.json), so they can be read without asking again. Scripts are in `runs/5/`.

| Question | Fact | Script |
|---|---|---|
| `normalizedDifference` with a value below 0 | masked, whether the first, the second or both are below 0 | `facts_1.py` |
| The same with 0 and 0 | 0, not masked | `facts_1.py` |
| The same with a masked band | masked | `facts_1.py` |
| Its type | 32 bits, also from bands of 64 or 16 bits. Its square and the tanh of that are of 64 bits | `facts_1.py` |
| A quotient that is written out | does not mask: 3 and -1 give 2, 1 and -1 give 0. A division by 0 gives 0 | `facts_1.py` |
| `bitwiseAnd` on a masked pixel, and `multiply(0)` | masked | `facts_1.py` |
| `bitwiseAnd` on a band that is not of whole numbers | an error: "Bitwise operands must be integer only" | `facts_1.py`, seen while it was written |
| Root of a number below 0, alone or in an `expression` | masked | `facts_1.py` |
| Bands of 16 bits | do not run over: 40,001 squared is 1,600,080,001, 1 - 3 is -2, 2 · 65,535 + 1 is 131,071, and 7 / 2 in an `expression` is 3.5 | `facts_1.py` |
| `updateMask` with a masked mask | masked. With 1/2 the pixel stays | `facts_1.py` |
| A stored number of 16 bits times 0.0000275 | 64 bits | `facts_1.py` |
| Distance from the exact figure | with `normalizedDifference` at most 0.02 millionths beyond the rounding. Without it none was seen. So only a last digit near a half can differ. Sentinel-2 as stored, after `.float()`: up to 0.00024 of about 5,000 | `project_1.py` |

## 2. The project's own functions against the words

Run on Earth Engine with made-up pixels by [project_1.py](runs/5/project_1.py), against [rule.py](runs/5/rule.py) with the arguments of section 7. Functions inside a function are read from the file by their names and run as they are.

| Entry | Function | Result |
|---|---|---|
| 33 | `calc_landsat_indices` | 150 pixels, nine figures, all equal |
| 43 | `_landsat_ndvi` with `_mask_landsat_l2_sr` | 107 pixels, all equal. Each bit of both quality bands alone, and both sides of 0 and 1 |
| 78, 79, 80, 226 | the three cloud masks, `harmonizationChastain` and `addNDVI` in both files | 70 pixels for each sensor and file, all equal in blue, red, near infrared and NDVI. The other three bands were not compared |
| 78, 80 | `mask_s2cloud`; `mask_landsat_clouds` with `calculate_elevation` on two images | 60 pixels each, all equal |
| 61, 80 | `modis_ndvi_ndwi`; the indices of `get_hls_collection` | 60 pixels each, all equal |
| 61, local | `clear_mask`, `normalized_difference` ([calls.py](runs/5/calls.py)) | 65,536 quality numbers and 2,004 pairs, all equal |
| 174, 175 | `prepL57`, `prepL89` and `getAnnualKNDVI` in all four hazard files, one image in each year | 90 pixels each, all equal |

The same script finds that the finished programs agree with this rule: 4,008 questions to native/images, and all 65,536 quality numbers and 16,900 pairs of the test table of native/indices.

## 3. Not known before

Searches: B8A, near infrared, HLS, NIR band, coefficient, Chastain, constant, kNDVI, tanh, NDMI, snow, saturation, cirrus and the names of the files.

### 1. The NDVI series mixes two near infrared bands

`computing/misc/hls_interpolated_ndvi.py:245-246`. The HLS images of Sentinel-2 have two near infrared bands. The code takes B8 and puts the images beside those of Landsat, with band 5. By the [description of HLS](https://hls.gsfc.nasa.gov/products-description/s30) B8A is the band that is fitted to band 5 of Landsat, and B8 keeps the "original MSI" response. So the two halves of the series do not measure the same.

At six places in India, July 2022 to June 2023, clear by `Fmask` ([real.py](runs/5/real.py)):

```
                                                B8       B8A
NDVI, Sentinel-2 minus Landsat, median      -0.020    +0.006
mean of the distances                        0.031     0.021
94 pairs of images within 1.5 days

B8A minus B8 in 273 images: median 0.028, never below 0
```

It reaches the NDVI series of watersheds (`ndvi_time_series.py:395`) and of the zones of influence (`zoi_ndvi_from_timeseries.py:105`).

*Tried to refute.* B8A is nearer in four of six places. In Bundelkhand and Punjab B8 is nearer, 0.015 and 0.008 below against 0.018 and 0.024 above. 1.5 days, haze and the angle of view are in these numbers too. 

**A second measurement does not confirm that B8A is better.** At 12 other places, July 2021 to June 2022, 176 pairs at most a day apart ([again.py](runs/5/again.py), [again.txt](runs/5/again.txt)): the median is -0.009 with B8 and +0.029 with B8A, the mean distance 0.036 and 0.044, and B8A is nearer at 3 of 12 places. The two bands differ, and which one is nearer to Landsat depends on the place. So this is not filed.

B8 has 10 m against 20 m in the images of ESA, but HLS gives both at 30 m, so there is no gain in B8. The error is small beside that of the clouds ([#301](https://github.com/fplaunchpad/core-stack-backend/issues/301)). `NDWI` of the same function has the same mix, and we found no user of it.

### 2. Fifteen of the 24 numbers of the lines may have a digit too many

`computing/lulc/utils/cropping_frequency.py:22-27`, `computing/plantation/utils/harmonized_ndvi.py:16-20` and the four hazard files. Nine of the 24 slopes and offsets to Landsat 7 have four decimals. The 15 others have five, and **the fifth is 1 in all of them**: 1.10601, 0.99091, 1.05681, 0.00411 and so on. In the table for Sentinel-2 from Landsat 8 all have four. It looks as if the mark of a footnote was copied with the number.

*It hardly matters.* Without that digit an NDVI changes by at most 5 millionths in 10,000 made-up pixels ([calls.py](runs/5/calls.py)). *Not checked:* we could not open the tables of the paper. A question for whoever has it, and no fault that shows on a map.

### 3. Small, and read or run without an effect

- *Two rules for a saturated pixel.* `gee_computing/utils.py:133` drops a pixel for any bit of `QA_RADSAT`, also for a band that the NDMI does not use. `gpp.py:351` looks at the bands in use. In a year at six places both kept the same images.
- *The line `forth` hides more dark pixels.* With 174 a red reflectance under 0.00206 falls below 0 and is masked; with `back` this begins at -0.0021. In the made-up row 10 of 90 pixels had no kNDVI from Landsat 8 and 7 from Landsat 7. It goes away with #190.
- *The quality band is divided too.* `lulc/misc.py:17` divides all bands by 10,000, also `QA60`. Nothing reads it afterwards.

## 4. Known, seen again here

| Fault | Entry | Issue |
|---|---|---|
| The line to Landsat 7 is taken in the wrong direction | 174, 175 | 190 |
| Its numbers are for the top of the atmosphere, and the images are of the surface | 174 | 918, question 4 |
| Its offsets meet Sentinel-2 values from 0 to 10,000 | 79, 226 | 182 |
| Bit 4, cloud shadow, is taken for the cloud | 78, 79, 226 | 63 |
| No cloud mask before the indices | 33 | 51 |
| No cloud mask for HLS | 80 | 301 |
| `QA60` is 0 for two years | 78 | 915 |
| Indices from stored numbers, and other bands in the albedo | 33 | 794 |
| NDWI from green and near infrared | 61 | 33 |
| An index above 1 in the local code | 61 | 212 |

**New numbers for #190 and #918**, from real images and not from the line itself. At 54 places in India with trees, medians of the year from July 2014 ([direction.py](runs/5/direction.py)):

```
Landsat 8 minus Landsat 7, median over the places
                     no line    as in 174   right direction
near infrared        +0.0155      +0.0346           -0.0032
NDVI                 +0.054       +0.069            +0.027
kNDVI                +0.047       +0.071            +0.023
closest in kNDVI   6 places     9 places         39 places
```

So the line of 174 makes the difference larger than no line at all. The right direction halves it. In kNDVI 0.023 are left, which speaks for numbers that are for the surface. The dates of the two satellites are 8 days apart, and from May 2003 Landsat 7 has gaps. Both make noise, and we know of no reason why they should favour one side.

## 5. Looked at and refuted

- *Other coefficients in one of the files.* The tables are the same in all six files.
- *The numbers of one band used for another.* The order of the bands is right for Landsat 5, 7, 8, 9 and Sentinel-2.
- *Two versions of kNDVI.* The four hazard files give the same figures.
- *Wrong scale of Landsat.* 0.0000275 and -0.2, and 0.00341802 and 149, are those of the [catalogue](https://developers.google.com/earth-engine/datasets/catalog/LANDSAT_LC08_C02_T1_L2).
- *Wrong bits in 43.* Bits 3 and 4 of `QA_RADSAT` are bands 4 and 5 there, as the count begins with band 1 at bit 0.
- *Masked too late.* No order of mask, line and index changes an answer.
- *Overflow of 16 bits.* There is none.

Nothing here is posted.
