# Land cover of the years: what is covered, and what it is compared with

For revision `d5cdc25d` of CoRE Stack.

## Covered

| No. | Entry | Lines | In [rule.md](rule.md) | In use |
|---|---|---|---|---|
| 99 | lulc-v4-grouping-flip-table | `v4/temporal_correction/rules.py:28-77` | C, table and step 1 | yes |
| 100 | lulc-v4-singlet-correction | `rules.py:83-234` | C, step 2 | yes |
| 101 | lulc-v4-doublet-correction | `rules.py:241-291` | C, step 2, point 1 | yes |
| 102 | lulc-v4-subclass-restoration | `rules.py:297-401` | C, step 4 | yes |
| 103 | lulc-v4-incremental-correction | `rules.py:419-433`, `runner.py:423-432` | C, steps 3 and 5 | yes |
| 104 | lulc-v4-nodata-rule | `runner.py:149-162`, `190-193`, `349-359` | sections 1 and 2 | yes |
| 94 | lulc-hierarchical-merge | `river_basin_lulc/lulc_v2_river_basin.py:101-133`, `tehsil_level/lulc_v2.py:100-132`, `misc.py:32-70` | A | can be called |
| 95 | lulc-pre-2017-extension | `lulc_v2_river_basin.py:73-97`; old variant `utils/lulc_v3.py:497-537` | A, years before 2017 | can be called; the variant cannot |
| 96 | lulc-background-year-fill | `lulc_v3_river_basin_using_v2.py:85-110`, `tehsil_level/lulc_v3.py:88-113` | B, step 1 | can be called |
| 97 | lulc-v3-sandwich-correction | the same files, `116-408` and `119-411` | B, steps 2 and 3 | can be called |
| 98 | lulc-v3-first-year-correction | the same files, `413-442` and `416-445` | B, step 4 | can be called |

All paths are below `computing/lulc/`.

## Which version makes which maps

- **Version 4** is what the tehsil layers, local pipelines, drought, hydrology and forest layers read: `clip_lulc.py:128`, `config_loader.py:216`, `PAN_INDIA_LULC_V4_DATASET`. The maps of Chintamani in `native/build/india` are version 4: they have class 13, all their first five years are results that step 2 can give, and in 2022 to 2024 no pixel has a single year that the table allows, as proved for step 3 ([runs/published.py](runs/published.py)). They fit a six-year run for 2017 to 2022 and yearly runs after it.
- **Version 3**, maps of India that end in 2024, is still read by water rejuvenation (`waterrejuvenation/utils.py:141`, `192`, `280`), plantation sites (`plantation/utils/lulc_attachment.py:32`, `site_properties.py:101`) and the check of demands (`moderation/utils/demand_validator_lulc.py:11`). No code here writes these maps: the river basin task writes to `lulc_v3/`, and they are in `LULC_v3_river_basin/`. So whether this code made them cannot be seen.
- **Version 2** is only the input of version 3.

**Nothing calls** `utils/lulc_v2.py`, `utils/lulc_v3.py`, `utils/temporal_correction.py`, `utils/lulc_v3_using_v2_river_basin.py` and `misc.py:73` (`clip_lulc_from_river_basin`, used only by the last file). [#916](https://github.com/fplaunchpad/core-stack-backend/issues/916) names the second and third. In version 4, the water class of two years before (`rules.py:355-362`) is never used: only trees may become water, and a pair needs two different kinds.

## Taken as given

| Step | Why |
|---|---|
| Partial maps: built-up, water, barren, crops and trees, crop class, class of Dynamic World | classifiers and satellite images in Earth Engine |
| The raw maps of version 4 and their second band | made by another repository. The merge of part A is not that of version 4 |
| All years on one grid | checked by `runner.py`; moving maps is proved in `native/regrid` |
| Earth Engine | `where` leaves a pixel alone if it, the test or the value has no data. From the documentation, not run |

## Left out

Blocks, processes, the lock, the manifest and file names of `runner.py`; starting a six-year run again (#184); map files of floating point, where a pixel with data in some years gets 0 and not "no data" in the others. The merge has an example in the library (`native/library/uses/merged_land_cover.ml`). Its result for no data in `built` is -1, and here it is 0.

By size: C is about 60 lines of plain Python in [runs/rule.py](runs/rule.py), B 45 and A 10. If it is too large, B can go: its maps have been replaced, and four of its choices are open questions. That leaves out 96 to 98.

## Comparison

All with CoRE Stack's own functions from the checkout, and a stand-in for Earth Engine ([runs/project.py](runs/project.py)). [runs/check.py](runs/check.py):

| | Cases | Different |
|---|---|---|
| C, step 3 and 4, all classes | 10,985 | 0 |
| C, step 2 and 4, every history of kinds; random classes | 262,144; 200,000 | 0; 0 |
| B, every history of kinds, 3 to 6 years, both tasks | 137,200 each | 0 |
| B, random, 7 to 9 years, both tasks | 450,000 each | 0 |
| A, all combinations of partial maps, both tasks, for 2018 and 2015 | 2,700 each | 0 |
| C, nine years through `runner.py` with real map files ([runs/runner_check.py](runs/runner_check.py)) | 60,000 | 0 |

Only the values of the code were compared. The arguments that the code does not have (`later`, `same`, `again`, `wet`, `town`) have examples only. `third` = 1 agrees with the old file on 273,581 histories with one crop class.

## Data here

Published land cover of Chintamani for 2017 to 2025, `native/build/india/*.tif`, 5,440 by 4,192 pixels, 14,565,716 with data, uint8.

**Not here:** the raw maps of version 4 with two bands (`base_layers/lulc/raw/lulc_v4_<year>_<year+1>.tif`, the source in `config.yaml` is empty). Without them it cannot be said how many pixels were corrected, or how often a cleared forest was hidden. A cut of the nine raw years for Chintamani would be about 50 MB: the published maps have 25 MB, and there are two bands. This has to be asked for. Maps of version 3 of the same area (`s3://corestack-datasets/base_layers/periodic_layers/lulc/lulc_v3/`, whole of India, size not looked up) would show how far the two versions differ.
