# Shapes, grids and tables: what is covered, and what it is compared with

For revision `d5cdc25d` of CoRE Stack.

## Two rules

[rule_1.md](rule_1.md) is about water bodies and shapes, [rule_2.md](rule_2.md) about grids and tables. Neither needs the other. Each section stands alone too, so a rule can be cut where it is too long for one proof: rule 1 after section 4, rule 2 after section 5.

## Covered

| No. | Catalogue entry | Lines, under `computing/` | In the rule |
|---|---|---|---|
| 335 | invalid-geometry-repair | `local_compute_helper.py:105-112`, `utils.py:338-346` | 1, sections 2 and 3 |
| 341 | watershed-area-filter | `local_compute_helper.py:1500-1516` | 1, section 3 |
| 333 | waterbody-geometry-cleanup | `utils.py:819-842` | 1, section 4, without the simpler outline |
| 334 | max-stream-order-catchment | `utils.py:867-884`, `890-916` | 1, section 4 with `centre` |
| 137 | waterbody-max-stream-order | the same, and `surface_water_bodies/swb3_local.py:69-87` | 1, section 4 with `touched` |
| 136 | waterbody-watershed-uid | `surface_water_bodies/swb2.py:36-64` | 1, section 5 |
| 140 | waterbody-villages | `surface_water_bodies/swb3.py:182-222`, `swb5.py:155-202`, `swb3_local.py:185-207` | 1, section 5 |
| 142 | census-waterbody-matching | `surface_water_bodies/swb4.py:88-173`, `swb4_local.py:83-102` | 1, section 6 |
| 143 | waterbody-pond-merge | `surface_water_bodies/merge_swb_ponds.py:241-373` | 1, section 7 |
| 119 | crop-grid-cells | `crop_grid/crop_grid.py:111-168` | 2, section 2 |
| 120 | crop-grid-cropped-fraction | `crop_grid/crop_gridXlulc.py:80-120` | 2, section 3 |
| 332 | vector-merge-of-indicators | `utils.py:447-497`, `516-572`, `582-635` | 2, section 4: the join by identifier |
| 336 | pixel-area-grid | `local_compute_helper.py:1018-1036` | 2, section 5: projected maps |
| 343 | modal-landcover | `local_compute_helper.py:1551-1569` | 2, section 6 |
| 215 | three-year-lulc-mode-with-middle-tie | `tree_health/ltp_stp/generate_ltp_stp_local.py:202-224` | 2, section 6 |
| 224 | mean-ndvi-and-modal-lulc | `plantation/site_suitability_raster.py:472-491` | 2, sections 6 and 8 |
| 239 | soil-health-land-cover-mask | `soil_health/soil_health.py:52-68`, `207-278` | 2, sections 6 and 7 |
| 83 | low-quality-mask-ndvi | `lulc/utils/cropping_frequency.py:374-379`, `misc/hls_interpolated_ndvi.py:146-150` | 2, section 8 |
| 205 | fire-metrics-per-watershed | `forest_fire/forest_fire.py:136-184` | 2, section 9 |
| 235 | profile-ranges-to-intervals | `plantation/utils/process_profile.py:130-229` | 2, section 10 |
| 11 | compute-cn1 | `hydrology_gpu/algorithms/runoff.py:278-296` | 2, section 11 |
| 12 | slope-gradient | `hydrology_gpu/downloads/dem.py:79-88` | 2, section 12 |

## Given already by a proved calculation, and not written again

| Entry | Which, and with what | How checked | What differs |
|---|---|---|---|
| 238, kml-site-area (`plantation/utils/plantation_utils.py:172-203`) | the line `area` of [native/overlaps](../../../native/overlaps/README.md), with the outline of the site as one shape. The answer is in cm², 10^8 are 1 ha | run: 200 made-up sites, within 3.5 · 10^-5 of the code | outlines that cross themselves, see faults 1. Beyond 60° it refuses. Reading the KML file is not covered |
| 340, cropping-intensity-formula (`local_compute_helper.py:1482-1497`) | [native/class_areas](../../../native/class_areas/README.md), table 118, with single, double and triple crops as classes of weight 1, 2 and 3 | run: 277 watersheds, within 5 · 10^-7 of the code | without cropped land the code gives 0, and the rule missing |
| 336, maps in degrees | [native/ground](../../../native/ground/README.md) | reading | the code uses a sphere with the radius of the equator ([#155](https://github.com/fplaunchpad/core-stack-backend/issues/155)) |
| 334 without a margin | `coarse` in section 5 of [native/near](../../../native/near/README.md) | run: a body in one pixel gives its order and catchment | no margin for small bodies, and no `touched` |
| 142, steps 1 to 3 | section 9 of native/near with 90 m, then [native/villages](../../../native/villages/README.md) | run for the first: 89.93 m is near, 90.04 m is not. Reading for the second | step 4 and 5, the columns, are in no proof. Section 6 states all five, so that they are proved as one |

The runs are in [covered.py](runs/covered.py).

## Taken as given

| Step | Why |
|---|---|
| `kx` and `ky` | proved in native/near |
| Maps of stream order, catchment, land cover, soil and fire, series of NDVI and their weights | made elsewhere |
| The area of a water body, a stored area of a watershed | `area` of section 2 or native/overlaps; the stored one comes with the layer |
| The size of a census point | step 10 of [rule C](../../pipelines/C/rule.md), native/villages |
| Pixels of a cell of the crop grid | those with their centre inside, native/outline |
| The part of a pixel in a watershed | native/overlaps |
| T, the squared tangent | sites, rule 1, section 6 |

## Left out

- `simplify(1)` of Earth Engine in 333: its method is not written down.
- The joins by place in 332 (`utils.py:447-572`). By a search of the checkout nothing calls any of the three functions of 332. So section 4 is about a join that is not in use.
- Filling dropped NDVI dates (between 83 and 224), and moving land cover and soil to one grid: other entries.
- How a library finds the edges of a repaired shape, and reading of KML, GeoJSON and rasters.

## What of the project's code runs here

All on this machine, on made-up input, one process. "Beside the rule" means beside the exact Python in `runs/rule_1.py` and `runs/rule_2.py`. These are tests, not proofs. **Whoever writes a second program should not open these two files.**

| Code | Result |
|---|---|
| `buffer(0)`, which 335 calls | `side`: 22,000 points, none differs. `make_valid` and `odd`: 2 differ, both on random shapes with a hole, not looked into. Points in two parts are not compared |
| `filter_large_watersheds` | 300 lists, none differs from `column` |
| pixels touched, of rasterio, as rasterstats is not installed | 14,848 pixels, none differs |
| `add_village_name_flag` | 750 bodies, none differs from `touch` |
| `waterbody_wbc_intersection_local` | 690 bodies, none differs from `zero`, `closest`, with `NA` read as missing. Layouts within 0.1 m of 90 m were left out |
| `gen_grids` | 40 outlines, 360 cells, none differs from `parts`, `fill` |
| `compute_mode_lulc_array` | 4,000 pixels, none differs |
| the three-year mode of `generate_ltp_stp_local.py` | all 2,744 cases, none differs |
| `_apply_lulc_mask_and_write` | 3,000 pixels, none differs |
| `generate_labels_and_ranges` | 4,000 texts of the forms that it reads, none differs |
| `compute_cn1`, with numpy for cupy | 10,001 numbers, within the rounding |
| `compute_fire_metrics`, on a small stand-in for Earth Engine | example 9.2 of rule 2 |
| `clean_geometry`, `safe_reduce_max`, on a stand-in | [faults.md](faults.md), 4 |

Not run: `merge_swb_ponds.py`, `swb2.py`, `swb4.py`, the joins of 332, `dem.py`, and the NDVI steps. They need Earth Engine, and are covered by reading only.

[examples_1.py](runs/examples_1.py) and [examples_2.py](runs/examples_2.py) check the worked examples, which were worked out from the words: 115 and 84 checks. [compare_1.py](runs/compare_1.py) and [compare_2.py](runs/compare_2.py) make the table above. They need geopandas, shapely, rasterio and pyogrio.

## Data here

| Data | Where | For |
|---|---|---|
| 2,676 water bodies, 114 watersheds of Chintamani | `native/build` | outlines, sizes |
| Land cover by year | the same | sections 3, 6 and 7 of rule 2 |

**Missing, not downloaded:** maps of stream order and catchment, the census of water bodies, a pond layer, published crop grids, soil nutrient maps, fire maps, KML files of sites. In the shapes of Chintamani hardly any crosses itself ([faults of overlaps](../overlaps/faults.md), 1), so `round` and `side` need made-up data.
