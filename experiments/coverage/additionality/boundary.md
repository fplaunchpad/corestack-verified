# Forest additionality: what is covered

For revision `d5cdc25d` of CoRE Stack. File names are in `computing/forest_additionality/`. Two rules, as they share no step: [rule_1.md](rule_1.md) comes before [pipeline D](../../pipelines/D/rule.md) and [rule_2.md](rule_2.md) after it.

## Covered

| No. | Entry | Lines | Rule | What is new against what is proved |
|---|---|---|---|---|
| 183 | equal-area-25m-resample | `GEE_Manager.py:604-650` | 1, section 3 | all of it: the projection with bounds, and which source pixel is taken |
| 184 | forest-edge-distance | `GEE_Manager.py:695-754` | 1, section 5 | the edge pixels, and whole metres from the smallest square, which `Near.nearest_rows` in `native/suitability` gives |
| 185 | deforestation-and-change-maps | `GEE_Manager.py:783-802`, `838-843`, `FC_Change.py:50-62` | 1, section 4 | the gain, "not known", three periods, and the states of the method |
| 187 | median-risk-threshold | `VulnerabilityMap.py:95-128` | 1, section 6 | the share as an argument. The rest is `threshold.ml` in `native/deforestation`, with 995 |
| 189 | rescaled-geometric-classes | `VulnerabilityMap.py:195-243` | 1, section 7 | all of it. The powers are like those of `classes.ml` |
| 202 | dem-slope-degrees | `GEE_Manager.py:866-880` | 1, section 8 | the angle as a number, and the edge of the map. The square of the tangent is `slope_level` in `native/landforms` |
| 196 | thiessen-evaluation-cells | `ModelEval.py:325-336`, `353-399` | 2, section 3 | all of it |
| 197 | cell-deforestation-residual | `ModelEval.py:222-277`, `408-433` | 2, section 4 | all of it |
| 199 | deforestation-review-code | `ModelEval.py:455-470` | 2, section 5 | all of it |
| 200 | predicted-versus-observed-loss-area | `deforestation_area_estimation.py:103-130`, `153-195` | 2, section 6 | all of it |

## How it joins on to pipeline D

Program A of rule 1 gives the eight columns of pipeline D, row by row: `inside`, `division`, the states of section 4, step 1, as `s1` to `s3`, and the distances as `d1` to `d3`. The meaning and the units are the same. Pipeline D refuses a forest pixel inside with a distance of -1 (no edge) or above 100,000 m. Its densities in mm², with -1 for outside or not known, go into rule 2 unchanged, in the same order of pixels. The fitted map comes from entry 193 in `native/completions`, also in mm².

With `regrown` 1, `border` 1 and `blank` 1 the inputs are those of the code. The rule of pipeline D then need not change for `regrown` 0: it works out its losses from the states that it is given.

## If it has to be smaller

Programs B and C of rule 1 stand alone. Of program A, the moving of the maps (section 3) needs bounds of real numbers, and the rest needs only whole numbers. So they can be proved apart, with the maps on the new grid between them.

## Taken as given

| Step | Why |
|---|---|
| Land cover and its forest classes, the outline as pixels | as in pipeline D. Entry 182 is in [trees](../trees/rule.md) |
| WGS 84 and the formula of EPSG:6933 | a definition. The formula was written down from memory, and agrees with PROJ through the runs below |
| That a pixel of 25 m has the same size on the ground everywhere | true for its area and not for its sides, [#985](https://github.com/fplaunchpad/core-stack-backend/issues/985) |
| Sizes on the ground for the slope | an input for each row. [grounded](../../../native/source/grounded/README.md) has them for a grid in degrees |
| The risk of entry 189 | a model that CoRE Stack does not have |

## Left out

- **Entry 198**, the regression, R² and the line of Theil and Sen: a statistics library. The median of the absolute residuals (MedAE), which is what the method decides by, is a short step from the table of section 4 and would be worth adding.
- The map of residuals as a raster, the polygons themselves, plots, legends and files.
- The CSV report, which keeps rows of earlier runs.
- Sizes of pixels other than 25 m.

## Against the published method

We read VT0007 version 1.0 (from Verra's site) and two files of [UDef-ARP](https://github.com/ClarkCGA/UDef-ARP), `vulnerability_map.py` and `model_evaluation.py`. The two files were read through a tool that describes a page, and not line by line.

| Step | Method | CoRE Stack |
|---|---|---|
| Which pixels are forest later | only those that were forest in all earlier years (Table 1, 5.2) | the map of each year alone |
| First bin of the threshold | starts at the width of a pixel (5.3.1.1) | at the smallest distance, as UDef-ARP |
| Threshold at half | none | `mrt_calculation`. UDef-ARP has none either |
| Classes of another model | risk from 0 to 1, moved to 1 to 2, class 30 is the highest (5.4.1) | divided by the largest value first, and the highest value gets no class. By the description UDef-ARP does the same |
| Size of a cell | median size of projects, or 100,000 ha (5.5) | 10,000 ha |
| Cells at the edge | removed unless within the district (5.5) | kept from 99.9% of the largest. UDef-ARP the same |
| Number of points | area of the district over the size of a cell | a grid over the whole map |
| Prediction test | density of the test against `T2` to `T3` (5.5.2) | in cells the same, never run. For the district the density of the application |
| Map of both periods | not in the method | the third test compares a file name with 1. UDef-ARP compares the map |

## The project's own code, run here

`P` is a Python with rasterio, geopandas and shapely. `scratch` is a folder for its files.

| File | What it does |
|---|---|
| `runs/rule_1.py`, `runs/rule_2.py` | the rules in Python. **The author of the second program should not open them** |
| `python3 runs/examples.py` | the examples of both rules, 58 checks |
| `runs/project.py` | loads the project's code, with a stand-in for GDAL. Three methods of `ModelEval.py` that need OGR are written anew with rasterio: the outline of the mask, the sums in a cell, and the burning of residuals. The last does nothing |
| `P runs/compare.py scratch` | the comparison below, 15 s |
| `P runs/faults.py scratch` | the runs behind [faults.md](faults.md), 20 s |

| | Compared | Different |
|---|---|---|
| 183 source row and column of each pixel, in degrees | 12,713,073 pixels: the grid of Chik Ballapur and 40 made-up ones, 8° to 37° north | 0 |
| 183 size of the new map | 41 maps | 15 by one row or column. Chik Ballapur is the same |
| 183 in metres | 20 maps | 0 |
| 184 distance | 6,250 pixels, `border` 1 | 0 |
| 184 the cut to whole metres | all squares up to 3,000,000 | 0 |
| 185 loss, change and gain | 10,800 pixels | 0 |
| 187 threshold at half | 400 sets of losses | 2 by the last bin and 6 errors, both known, #984 |
| the same at 99.5% | 400 | 331 by the last bin, and 6 errors |
| 189 classes | 48,000 pixels | 0 below the top. At the top 54 of 58 (fault 2); in the other 4 there are two classes |
| 202 slope | 2,160 pixels, square ones | 0, to the rounding |
| 196 cells | 670 cells on 14 maps, sides of 4 to 10 pixels | 0, but in another order |
| 197 figures of the cells | 670 | 0 |
| 199 codes | all 8 cases | 0 |
| 200 figures | 175 on 25 maps | 0 |

The 331 are so many because the made-up distances often lie a whole number of bins apart.

The threshold of the real losses of Chik Ballapur, by the code and by the rule: 137 and 137 at 99.5%, 37 and 37 at half, for 2005 to 2015. 112 and 112, 37 and 37 for 2010 to 2020.

**Not compared:** states that are not known, `regrown` 0, `border` 0, `blank` 0 and `whole` 1, which the code does not have; cells with an odd side; districts in several parts; maps with values exactly on a line between two source pixels; blocks, as no made-up map was larger than one. Pipeline D compared the blocks on the district. **Not run:** GDAL's own Python module, OGR, Earth Engine. The densities of section 4 and 6 were made up.
