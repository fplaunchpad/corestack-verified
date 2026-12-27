# Pipeline D: what is covered, and what it is compared with

For revision `d5cdc25d` of CoRE Stack. The rule is in [rule.md](rule.md). File names are in `computing/forest_additionality/`.

## Covered

| Catalogue entry | Lines | Step of the rule | Left out |
|---|---|---|---|
| deforestation-and-change-maps | `GEE_Manager.py:793-795` | 3 | gains of forest (`GEE_Manager.py:838-843`, `FC_Change.py:50-62`), which the risk maps do not use |
| negligible-risk-threshold | `VulnerabilityMap.py:46-79` | 4 | |
| geometric-distance-classes | `VulnerabilityMap.py:147-178` | 5 | |
| modelling-region-id | `AllocationTool.py:72-89`, `180-195` | 6 | the number `class × 1000 + division`. The rule keeps the pair |
| relative-deforestation-frequency | `AllocationTool.py:100-133` | 6 | |
| missing-region-frequency | `AllocationTool.py:477-482`, `494-534` | 6 | |
| deforestation-density-map | `AllocationTool.py:210-228` | 7 | the fitted map (`145-164`): rate times area of a pixel, which can be read off the table |
| adjusted-density-allocation | `AllocationTool.py:239-295`, `409-427`, `448-464` | 7 | |
| annual-expected-deforestation | `FinalClass.py:296-321` | 7 | |

The order of the steps is `FinalClass.py:323-421`: `testing_stage_fitting_phase_CAL` and `testing_stage_prediction_phase_cnf` are the test, `application_stage_fitting_phase_HRP` and `application_stage_prediction_phase_VP` the application. Both use one rule with other maps.

**If it is too large for one proof,** leave out the stage called test. The application alone has every step.

## Taken as given

| Step | Why |
|---|---|
| Land cover, and which classes are forest (`GEE_Manager.py:105-197`) | a classifier on satellite images. The table of classes is a lookup of eleven codes: 51, 52, 61, 62, 71, 72, 81, 82, 91, 92 and 185 |
| Moving the maps to 25 m (`GEE_Manager.py:604-650`) | a map projection. See below for what it does to the pixels |
| The boundary as pixels, and the divisions (`GEE_Manager.py:332-406`) | overlap of a polygon. CoRE Stack has one division, with the number 1 |
| **Distance to the edge of the forest** (`GEE_Manager.py:695-754`) | the entry `forest-edge-distance`, not in this pipeline. It is the only step that looks at neighbours, and needs the places of the pixels. Everything else needs only lists. The rule asks for what the later steps need: 0 without forest, at least 25 with forest |

What the distance means: 25 m times the distance in pixels, from centre to centre, to the nearest pixel that is not forest, cut to whole metres. Outside the district nothing is forest. A program that is to be compared with the code has to use this map, not one of its own.

What is therefore not said by any proof here: that a distance is right, that the border of the district is no edge of the forest (issue 236), or that a metre on the grid is a metre on the ground ([faults.md](faults.md), 2).

**Moving to another grid.** For the district and 2005 we gave every pixel of the 30 m map its own number and moved it as the code does. No pixel is lost. Of 8,681,750, 5,517,630 are copied once, 3,046,137 twice and 117,983 four times. The projection keeps areas, so 25 m by 25 m is 625 m² on the ground.

| Forest, ha | on the 30 m map | on the 25 m map |
|---|---|---|
| 2005 | 46,736.0 | 46,709.2 |
| 2010 | 47,546.6 | 47,530.5 |
| 2015 | 48,220.8 | 48,212.7 |
| lost 2005 to 2015 | 8,876.4 | 8,874.6 |

## Not covered, though near

- The comparison of predicted and seen loss (`deforestation_area_estimation.py`). It reads the wrong map (issue 202). With the right one the two agree, because the test is scaled to the loss that was seen.
- The test in cells of 10,000 ha and its statistics (`ModelEval.py`), which nothing calls.
- The other classification and the 50% threshold (`VulnerabilityMap.py:81-128`, `180-243`), which this pipeline does not call.
- Slope, distance to a value, and gain of forest.

## Data

In `native/build/pipelines/D/` (git-ignored): `district.geojson`, Chik Ballapur, the district of Chintamani, and `glc_2005.tif`, `glc_2010.tif`, `glc_2015.tif`, `glc_2020.tif`, 2,750 by 3,157 pixels in degrees. `sources.tsv` in the folder above has where they come from. They cover the rectangle around the district, so forest outside it is known.

Two runs are possible: 2005, 2010, 2015 and 2010, 2015, 2020. On the 25 m grid there are 12,081,836 pixels, 6,789,131 of them inside, with 747,347 to 928,096 of forest.

| Years | `N` | Classes in use | Amount of the test | of the application |
|---|---|---|---|---|
| 2005, 2010, 2015 | 137 | 14 | 6,846 ha | 887.45625 ha a year |
| 2010, 2015, 2020 | 112 | 12 | 5,697.8125 ha | 750.375 ha a year |

These data do not reach everything. There is one division, no gap, no class without a rate, and no pixel is full. The highest density is 22% of a pixel. For the rest, made-up cases are needed.

## What of the project's code runs here

All of it from the forest maps on: `RiskMaps.prepare_data`, `final_check`, `run_udefarp`, and `get_deforestation_area_estimation`. It runs from the checkout, unchanged. GDAL is not installed, so `osgeo.gdal` was replaced by a stand-in on `rasterio` that reads and writes one band. Earth Engine is never called. Forest was set by the eleven classes, and to 0 outside the boundary by the centre of the pixel. That stands for the export, which we did not run.

A run takes 7 s. The rule in exact arithmetic, written in Python from section 3 to 7, was compared with it:

| Years | Pixels in another class | Largest difference in the test | in the application |
|---|---|---|---|
| 2010, 2015, 2020 | 0 | none beyond single precision | none beyond single precision |
| 2005, 2010, 2015 | 57,188 of 760,488 (test), 59,582 of 771,403 (application) | 341.9 ha of 6,846 lie elsewhere (5.0%) | 43.9 ha of 887.5 lie elsewhere (4.9%) |

The second line is the known fault of issue 202: classes 25 to 29 are read again as distances. A comparison with the code has to expect it, or correct it for all classes from 25 to 29. The other known differences are in the choices of the rule: the last bin, and no map when pixels are full.

The Python is a test and proves nothing. It has no state "not known", so that part of the rule was only worked out by hand. All limits of the classes were compared with the floating-point ones of the code for every `N` from 37 to 5,000: none differs for whole distances.
