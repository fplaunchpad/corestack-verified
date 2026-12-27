# Suitability for plantations: the boundary

Code: `.tools/core-stack-backend` at d5cdc25d. The rule is in [rule.md](rule.md).

## Covered

| Catalogue entry | Lines | In the rule |
|---|---|---|
| suitability-interval-classification | `computing/plantation/site_suitability_raster.py` 537-599 | sections 3a, 3b |
| weighted-suitability-overlay | same file, 140-160, 189-259, 270-284, 295-305, 315-347 | 6 |
| final-suitability-class | same file, 351-385 | 7 |
| distance-to-feature-raster | same file, 493-533; `utils/site_properties.py` 76-114 | 4, given the maps of yes and no |
| land cover of three years | same file, 472-484, 514-526 | 5 |
| profile-ranges-to-intervals | `utils/process_profile.py` 114-229 | 3c, from numbers and not from text |
| profile-theme-weights | `utils/process_profile.py` 357-371 | 6, whole percentages |
| site-suitability-patch-score | `site_suitability_vector.py` 219-267 | 8, only 0 and 1. A tehsil never gets there: line 103 returns first |
| aridity-class, aspect-direction-class | `utils/site_properties.py` 156-206 | 10 |

The default tables and weights are data: `plantations/management/commands/seed_default_plantation.py` 15-83. How the default and an own profile are merged is in `site_suitability_raster.py` 88-92.

If this is too much for one round, section 10 can go first and then section 8. The core is sections 3 to 7.

## Taken as given

| Step | Why |
|---|---|
| slope and aspect (terrain-slope-aspect) | `ee.Terrain`, and we have its output |
| NDVI of the years, gap-filled | satellite series and a model for gaps, `utils/harmonized_ndvi.py` |
| climate and soil maps, land cover | made elsewhere |
| roads as pixels | `reduceToImage` decides which pixels a line touches. The rule starts from the map of yes and no |
| the value of a coarse pixel at a 30 m pixel | done when the files are read. Earth Engine may read a coarser copy of the 10 m land cover for 30 m pixels |
| means over a site of soil, climate and aspect | known to be wrong for codes and angles (#334, #117) |

## Left out

- Class names of an own profile turned into codes (profile-classes-to-codes, `process_profile.py` 44-111, 232-318). The rule takes codes. The tables of names disagree with the maps ([#114](https://github.com/fplaunchpad/core-stack-backend/issues/114), [#116](https://github.com/fplaunchpad/core-stack-backend/issues/116)), and which is right is an open question.
- Reading ranges and percentages from text.
- Yearly land cover and NDVI tables of a site, KML files, export and database.
- `site_suitability_local.py`. It cuts a finished map of India and calculates nothing.

## Data

In `native/build/pipelines/E`, git-ignored; `../sources.tsv` has the addresses and checksums. No file has a gap inside the watersheds. Counts are for the 1,618,442 pixels of 30 m inside them.

| File | What is in it | Labels that occur with the default tables |
|---|---|---|
| `annualPrecipitation` | 531 to 715 mm | 5 |
| `meanAnnualTemperature` | 22.9 to 26.2 | 1 |
| `aridityIndex` | 2516 to 3713 | 5 |
| `referenceEvapoTranspiration` | 1911 to 2119 | 1 |
| `topsoilOC`, `topsoilCEC` | 0.58 and 0.86; 9 and 12 | 3 and 4; 2 and 3 |
| `topsoilPH`, `topsoilBD`, `subsoilOC`, `subsoilBD` | two values each | one each: 1, 4, 3, 3 |
| the other six soil maps | one value each | one each |
| `elevation` | 576 to 1343 m in the box | 1 |
| `slope` | 0 to 71.7 | 1 to 5 |
| `aspect` | 0 to 359.3. All flat pixels have 0 | 1 and 3 |
| `distToDrainage` | the order of the stream, 1 to 8, and 255 elsewhere. It is not a distance | 1 to 5 |
| `roads.geojson` | 4,816 features | 1 to 5 |
| land cover, `native/build/india/*.tif`, 10 m | classes 1 to 13 without 5 | 1 and 5 |

- **There is no NDVI map.** `native/build/pipelines/B` has NDVI for each watershed, for crops and for trees apart, which is another figure. NDVI has 5% of the weight.
- **The land cover here is not the one that the code reads.** The code reads version 3, with classes 1 to 12. These files have class 13, so they are version 4. For a comparison with a published map, version 3 is needed.
- The 30 m maps start at 77.8197954, 13.7700953, and the 10 m land cover at 77.8686638, 13.7177235. The grids fit: one pixel of 30 m is 3 by 3 pixels of 10 m. The 10 m file starts one pixel inside a 30 m pixel, in both directions, so it has to be padded with missing pixels.
- The climate maps give 0 for no data, or name no such value.

## What real data cannot test

Eight of the 24 variables have more than one label in Chintamani: topsoil carbon and CEC, slope, aspect, the three distances and land cover. NDVI is unknown, and the other 15 have one label. We calculated the scores with one NDVI value everywhere, five times. All scores are from 1.81 to 3.01, so only classes 2 and 3 occur. No score is exactly at a limit.

Made-up maps are needed for:

- classes 1, 4 and 5, and scores at 1,500,000, 2,500,000, 3,500,000, 4,500,000, 3,000,000 and 500,000 exactly, and the nearest scores that labels can give on either side;
- each limit of each table: the limit, one ten-thousandth below and one above. In these data only organic carbon of 0.40 in the subsoil is at a limit;
- all codes of the four soil maps, with 0, unlisted ones and missing ones;
- a missing value for each variable alone, with the three answers;
- ties of land cover, years without data, and class 5;
- no road, line or settlement at all, one exactly at 60 m, and one just outside the area;
- own profiles: every kind of range, overlaps and ranges that touch, weights that do not add up to 100;
- sites: none are in the data. Pixels all masked, half suitable, and a mix.

## What can be compared with the project

The table in the plan says that this pipeline runs on Earth Engine only. That holds for the maps and not for all of the code.

1. **Plain Python, no Earth Engine.** `process_profile.py` runs as it is. Its text for thresholds and labels, and its weights, can be compared with section 3c and the weights of section 6. We did this for 2,834 random sets of ranges, reading the text with the project's `create_classification` and the stand-in below: `a ≤ x < b` agrees in all.
2. **The project's code on a stand-in for Earth Engine.** `get_pss` and `create_classification` only ask an image for comparisons, `where`, `expression`, `And`, `Or` and `updateMask`. A stand-in of about 20 lines with arrays runs the real functions, with the maps put in for `get_dataset`. This compares limits, order of intervals, weights, class and mask. It does not compare what Earth Engine does itself: distances, the mode of three years, reading of maps, 32-bit numbers against limits, and what a masked value does. Those are our reading of its documentation, built into the stand-in.
   We ran it on Chintamani with the version 4 land cover and five values of NDVI: the class before the mask is the same as by the rule, with `best`, for all 1,618,442 pixels each time. In both runs the distances, the mode and the maps came from our own code.
3. **The published map.** CoRE Stack may publish `chik_ballapur_chintamani_site_suitability_raster` in the workspace `plantation`. We have not looked. This would be the only comparison with Earth Engine's own results. The style of the layer uses band 7, so the map should have a constant, the five themes and the class as bands. The theme bands say more than the class: with land cover known, ecology gives the label of NDVI at each pixel, and distances and topography can be compared one theme at a time. It needs a download, the years of the run and land cover of version 3. The profile in the database may differ from the seeded one.
4. **A run on Earth Engine**, with an account: a few pixels with known values for the questions that the stand-in cannot answer.
