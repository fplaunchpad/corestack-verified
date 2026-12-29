# Means and counts in an area: what Earth Engine does, and what looks wrong in CoRE Stack

For [rule_3.md](rule_3.md). CoRE Stack at revision `800ff992`. For the files used here it is the same as `d5cdc25d`. Runs of 29 December 2026.

## 1. Facts on Earth Engine

Found by 87 small requests, on made-up outlines and images, and at single small places of real ones. The answers are kept in [found.json](runs/3/found.json), so they can be read without asking again. Its own count says 84, and three calls in `facts_8.py` are not in it. Scripts are in `runs/3/`. The made-up grid has pixels of 30 m in UTM.

**The weight of a pixel**

| Question | Fact | Script |
|---|---|---|
| Which reducers use weights | `sum`, `mean`, `frequencyHistogram`, `median` and `mode` do. `count`, `countDistinct`, `min`, `first` and `toList` do not, and take the pixels whose centre is inside. This holds for each of them alone | `facts_2.py` |
| Steps of a weight | multiples of **1/255**, not of 1/256. Half a pixel has 127/255 = 0.498 | `facts_1.py` |
| How the part is measured | not as an area. It looks like 8 lines through each pixel from west to east, whose length inside is measured in steps of 1/256 of a pixel. So a cut from the west has fine steps, and one from the north has only 8: the northern 10% of a pixel weigh 0.125, the northern 30% weigh 0.251. The northern or southern 6% weigh nothing. This is our reading of the numbers | `facts_1.py`, `facts_2.py` |
| Sum of weights and exact area | for 198 shapes with slanted edges, of 1 to 470 pixels, the sum was too small by 0.005 pixels on average for the smallest and 0.11 for the largest, and off by at most 0.30 | `facts_3.py` |
| Mean and exact mean | in the same shapes, for an image that rises by 1 from pixel to pixel, off by at most 0.04. With centres in place of parts, by up to 0.83 | `facts_3.py` |
| Real data | crops, trees and shrubs in a watershed of 5,765 pixels: 0.360303, 0.479704 and 0.372639 beside 0.360304, 0.479704 and 0.372628 exactly | `facts_6.py`, `real_155.py` |
| Which centres are counted | corners are rounded to 1/256 of a pixel or so. A centre on a west or north edge is in, one on an east or south edge is out. [native/outline](../../../native/outline/README.md) takes west and south. Of 198 shapes 7 had another count than the exact one, by 1 or 2 | `facts_2.py`, `facts_3.py` |
| **`count` together with `sum`** | combined with `sharedInputs`, `count` takes every pixel with a weight above 0, so a cut of 1% counts as 1. Alone it takes centres | `facts_1.py`, `facts_2.py` |
| Shape without a centre | `count` 0, and `sum` and `mean` have a value | `facts_2.py` |
| Shape in the middle of a pixel, 1/10 wide | `count` 1, `sum` 0 and no mean: it lies between the 8 lines | `facts_2.py` |
| Mask that is a fraction | multiplies the weight: 0.5 gives half. `count` gives 1 for it | `facts_2.py` |
| `clip` to the same shape first | gives the mask the same parts, and they are not multiplied twice | `facts_5.py` |

**Nothing to count**

| Question | Fact | Script |
|---|---|---|
| All pixels masked, or no pixel | `reduceRegions` gives `count` 0 and `sum` **0**, an empty histogram, and no property for the mean. In `rule_1` the sum over *images* is masked in this case, so the two are not alike | `facts_2.py` |
| A stack of dates | the date without a value has its name but no value. `toDictionary` drops it | `facts_5.py` |
| Name of a figure | with one band it is that of the reducer, `mean`. With several it is that of the band. The images of 148 and 230 have three bands, so the code finds them. With one band it would write -9999 for every date | `facts_10.py` |

**Which pixels**

| Question | Fact | Script |
|---|---|---|
| Grid of a composite | a mean, median or mode of images has the grid of whole degrees in EPSG:4326, whatever the images had. So have the NDVI of 148, 155 and 230, the NDMI of 149 and the yearly Dynamic World of 231 | `facts_4.py` |
| `scale` on such an image | pixels of 30 / 111,319.49 degrees, counted from 0° east and 0° north. At 13.4° north they are 29.2 m wide | `facts_4.py` |
| `scale` equal to that of the image | its own grid. With `crs` given too, even the same one, the grid starts at 0 again: rows of a shape of exactly 2 by 2 pixels then had the weights 0.75, 2 and 1.25 | `facts_4.py` |
| Smaller or larger `scale` | every pixel is repeated, 9 times for 10 m in 30 m; or one is picked | `facts_4.py` |
| Class map of 10 m at 30 m | the class map v4 shows a class of its reduced copy. In 443 of 4,553 pixels of 30 m this is not the class in the middle | `facts_5.py` |
| Area of pixels in degrees | not used by a mean. Within one area it changes nothing: 0.360303 with it and 0.360304 without | `real_155.py` |
| Shapes that overlap | `reduceRegions` takes each by itself. A collection given to `reduceRegion` is one area, and a place in two shapes counts once: 24 for two squares of 16 that share 8 | `facts_5.py` |
| `maxPixels` | an error above it. With `bestEffort` the pixels become larger: 100 in place of 10,000, so an area made as count × 0.01 ha would be 100 times too small. The limit of the code is the default, 10 million, or 100,000 ha at 10 m, and no site is so large | `facts_5.py` |
| `tileScale` 1, 4 and 16 | the same to 15 digits | `facts_5.py` |
| Division by 0 | 0, see [faults_1.md](faults_1.md) | |

## 2. The project's own functions

They were loaded from the checkout with stand-ins for the settings, and run on Earth Engine.

| Entry | Function | Result |
|---|---|---|
| 3 | `et_fldas`, whole | 60 made-up shapes in the stored image of 2017-18: section 3.1 |
| 149 | `calculate_elevation`, `get_centroid_point`, `compute_metrics` | one real water body, 29 rings. Off by at most 0.007 from exact parts and 0.022 from centres. We draw the circle on the ellipsoid, and Earth Engine perhaps does not |
| 148 | `_ndvi_bands_to_json_property` | a date without a value is not in the series |
| 155 | `get_padded_ndvi_ts_image`, with the masks and the reducer of the code written again | equal to the exact mean, but **not to the published layer**: section 3.3 |
| 230 | `get_ndvi_data`, whole, on made-up images | -9999 for a date without a value |
| 231 | `get_lulc_data`, whole | two made-up sites: section 3.2 |

**Not run.** The standard series of 148, `waterrejuvenation/utils.py:541`, which has the same steps as 230. Its images, and those of 230, come from other functions, which are in group 1.

## 3. What looks wrong

### 1. Evapotranspiration of a small watershed: a sum of parts over a number of centres

Known: [#276](https://github.com/fplaunchpad/core-stack-backend/issues/276), which has it from a stand-in for watersheds. `computing/mws/evapotranspiration.py:239-279`.

Here with the project's function and the real image, 60 made-up shapes in Bundelkhand ([facts_7.py](runs/3/facts_7.py)):

```
size      off by more than 10%    without a centre
250 ha    16 of 20                1
500 ha    12 of 20                0
1000 ha    6 of 20                0

        exact mm   project mm   area in pixels   centres
worst      641.5       1567.2             2.45         1
           618.5        409.1             2.00         3
           595.9        -35.7             1.91         0
```

The last line is **not in the issue**. The number of negative pixels is a sum of parts and is taken from a number of centres. A watershed without a centre, beside a pixel without data, so gets a count below 0 and a negative ET. Without such a pixel it would be divided by 0 and get 0 mm.

*Tried to refute.* The watersheds of Chintamani have 501 ha or more, and all 60 shapes are our own. The rule and [native/overlaps](../../../native/overlaps/README.md) give the exact mean.

### 2. Land cover of a site is too large, and for IndiaSat too

Known for Dynamic World: [#324](https://github.com/fplaunchpad/core-stack-backend/issues/324), which leaves open whether `IS_LULC` has it. **It has.** The map v3 is in EPSG:4326. `computing/plantation/utils/lulc_attachment.py:149-168`, run on two squares of 200 m ([facts_10.py](runs/3/facts_10.py)):

```
             site ha   IS_LULC ha   DW_LULC ha
13.4 north    4.013        4.137        4.137
31.0 north    4.013        4.694        4.694
```

### 3. The published series of 155 is not what the code gives

Not a fault that we can name. For watershed 3_7453 and three dates ([facts_6.py](runs/3/facts_6.py)):

```
date         crops: published  code     trees: published  code
2022-10-15              0.572  0.556               0.634  0.645
2023-01-21              0.379  0.360               0.467  0.480
2023-05-27              0.290  0.275               0.399  0.412
```

The mean itself is right: from the same pixels we get the same number to six digits. So the published layer was made from other images or another class map. The maps v3 of 2017 to 2025 do not explain it: for January 2023 they give crops from 0.359 to 0.365 ([real_155.py](runs/3/real_155.py)). It is one watershed. A question for the team: with which revision was the layer made?

### 4. Three signs for "no value" in the NDVI series of one kind

`waterrejuvenation/utils.py:598-602` and `computing/plantation/utils/ndvi_attachment.py:60-64` write -9999 into `NDVI_<year>`. The fast series, `computing/zoi_layers/zoi_ndvi_from_timeseries.py:54-68`, has no entry. A reader who takes the mean of a series gets a wrong number from the first kind. We found no issue for this one. [#78](https://github.com/fplaunchpad/core-stack-backend/issues/78) and [#587](https://github.com/fplaunchpad/core-stack-backend/issues/587) have -9999 in other layers. *Small:* the series is filled from MODIS, so a date without any value should be rare. We did not look for one in a published layer.

## 4. Known, seen again

| Fault | Entry | Issue |
|---|---|---|
| The fast series also takes areas and percentages, by their name | 148 | 95 |
| The rings are called by no program, and the path of the project always fails | 149 | 893 |

So 149 is a calculation that nobody can run at present. A proof of it is worth little until the team says that it is wanted.

## 5. Looked at and refuted

- *The class map is of another year than the images.* In 155 it is named by the year in which the 364 days begin. These beginnings move from 1 July 2017 to 22 June 2024 and stay in the right year. In 149 the map and the images are both of the year of the best water body, one year for all bodies.
- *The date of 30 June is lost* in 148 and 230. The dates are 16 days apart from 1 July, and the last is 17 or 18 June.
- *A mean over pixels of another class.* The masks are right in 155. In 148 and 230 all classes are meant.
- *The zone counts the water.* It does, and is meant to be a full circle ([rule_1.md](../zones/rule_1.md) of the zones). It is a CHOICE in the rule. At one body it moved the mean by 0.003. Zones are up to 58% water.
- *A first ring from 50 m.* It leaves out the water below the point.
- *-1 for an empty ring* can be an NDMI in principle. 16 of 29 rings were below 0, the lowest far from -1.
- *Parts are multiplied twice by `clip`.* They are not.

## 6. For the other rules

- The stored ET images hold a sum over their period. Times 86,400 the yearly one reaches 1,527 and that of a fortnight 41, which fits mm in the period and not mm a day. The catalogue asks this at entry 3. They cover land north of 21° ([facts_8.py](runs/3/facts_8.py)), so Chintamani gets the other path, `et_global_fldas`.
- Where a rule speaks of the "count" of Earth Engine, it has to say whether it stood alone.

Nothing here is posted.
