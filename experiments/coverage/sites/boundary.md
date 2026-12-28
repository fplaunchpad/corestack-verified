# Recharge, soil and sites: what is covered, and what it is compared with

For revision `d5cdc25d` of CoRE Stack.

## Two rules

[rule_1.md](rule_1.md) goes from streams, rocks, lineaments and slope to the CLART map, with the yield table beside it. [rule_2.md](rule_2.md) is about figures of some pixels: soil, nutrients and sites, with the direction of a slope and the codes of a profile. Neither needs the other. If a rule is too large for one proof, sections 3 and 7 of rule 1 and sections 2 and 7 of rule 2 stand alone.

## Covered

| No. | Catalogue entry | Lines, under `computing/` | In the rule |
|---|---|---|---|
| 157 | drainage-density (clart) | `clart/drainage_density.py:125-179` | 1, section 2 |
| 32 | drainage-density (misc) | `misc/drainage_density_local_compute.py:26-38`, `64-98` | 1, section 2 |
| 158 | attribute-rasterisation | `clart/rasterize_vector.py:11-37` | 1, section 3 |
| 159 | lithology-class | `clart/lithology.py:50-140` | 1, section 4 |
| 160 | recharge-potential | `clart/clart.py:91-164` | 1, section 5 |
| 161 | clart-class | `clart/clart.py:86-89`, `166-215` | 1, section 6 |
| 22 | aquifer-yield-lookup | `misc/aquifer_vector_local.py:30-68`, `195-215`; `misc/aquifer_vector.py:43-83`, `104-112`; `mws/well_depth.py:71-119` | 1, section 7 |
| 223 | terrain-slope-aspect, the aspect | `plantation/utils/site_properties.py:16-21`, `plantation/site_suitability_raster.py:463-469` | 2, section 2 |
| 242 | soil-property-zonal-summary | `soil_type/soil_type_local.py:35-72`, `123-185`; `scripts/generate_pan_india_soil_type.py:127-216` | 2, sections 3 and 4 |
| 240 | nutrient-zonal-statistics | `soil_health/soil_health_helper.py:67-109` | 2, sections 3 and 5 |
| 232 | site-property-summary | `plantation/utils/site_properties.py:25-70`, `117-153`, `209-211` | 2, sections 3 and 6 |
| 236 | profile-classes-to-codes | `plantation/utils/process_profile.py:44-111`, `247-318` | 2, section 7 |

## Covered already by a proved calculation, and not written again

| Entry | Where | What differs |
|---|---|---|
| 238, area of a site from KML (`plantation_utils.py:194-195`) | the line `area` of [native/overlaps](../../../native/overlaps/README.md): area of one shape on the WGS 84 ellipsoid in cm², with parts and holes. 1 ha is 10^8 cm² | The code uses EPSG:6933, which keeps areas. The rule of overlaps is within 2 · 10^-5 of it at 13.5°. Edges are straight in degrees there and on the map in the code. Latitudes beyond 60° are refused. Reading KML is not covered |
| 223, the slope | program C of [native/forest_maps](../../../native/forest_maps/README.md), entry 202 | Earth Engine measures on a sphere and asks for all four neighbours |
| 232, the mean over a site by shared area | the mean of a raster in `native/overlaps`, entry 246 | A pixel of 0 is a value there. Section 3 of rule 2 has the `zero` choice, whole pixels, classes and percentiles too |
| 232, distances and the names of aridity and direction | [native/suitability](../../../native/suitability/README.md), sections 5 and 10 of [its rule](../../pipelines/E/rule.md), entries 233 and 234 | The direction there is the name of a given angle. Here it is found from the pixels |

`native/outline` has the pixels of a watershed, `native/near` the length of a degree at a centre, `native/wells` takes the yield as an input, and `native/library` has blocks for means and most frequent codes without reviews. `native/terrain` has nothing of this group. By reading, no proof has: the length of a line in an outline, an attribute as a map, matching by words, percentiles between values, or anything of CLART.

## Taken as given

| Step | Why |
|---|---|
| Streams and their orders, lineaments, rocks, aquifers with factor and yield, soil and nutrient maps | layers made elsewhere |
| `kx`, `ky`, the area of a watershed, the pixels in it, areas shared with a site | proved elsewhere, see above |
| Maps on one grid, for sections 5 and 6 of rule 1 | Earth Engine moves density and rocks from 0.000278° and the heights to the grid of the export. Moving a map is `native/regrid` |
| The nutrient mask by land cover | entry 239 |

## Left out

- Copying of fields (names, codes and age of the chosen aquifer), and lists written as text.
- The uploaded CLART map of FES (`fes_clart_to_geoserver.py`), which calculates nothing.
- Vegetation, land cover and the final score of a site: other entries.

## Data here

| Data | Where | For |
|---|---|---|
| Heights, slope and aspect of SRTM | `native/build/pipelines/E` | aspect, limits of CLART |
| Twelve soil maps | the same | soil. Most have one or two values in Chintamani, and none has a 0 |
| 114 watersheds | `native/build/india/watersheds.json` | outlines, areas |

**Missing, not downloaded:** drainage lines, lineaments, rocks and aquifers of a state, nutrient maps, a published CLART map, published soil and drainage density layers. [#314](https://github.com/fplaunchpad/core-stack-backend/issues/314) and [#116](https://github.com/fplaunchpad/core-stack-backend/issues/116) quote published figures. Made-up data is needed for ties, limits, zeros and gaps.

## What of the project's code runs here

Single modules were loaded from the checkout with stand-ins for Django and Celery ([runs/load.py](runs/load.py)). `fiona` is not installed, so a small one on `geopandas` stands in for it. All runs are in [runs](runs) and take below 15 seconds each, with the Python that has geopandas and rasterio.

| Function | Compared with | Result |
|---|---|---|
| `_compute_drainage_density` | rule 1, section 2: 6 real watersheds, 60 made-up lines | the code gives 0.9964 to 0.9968 of the rule, which is the scale of EPSG:7755 there |
| `rasterize_vector` | section 3 with `cut` and `touched`, 150 made-up maps | no difference in 7,114 pixels. With sides exactly on lines of the grid some pixels differ |
| `generate_lithology_layer` | section 4 with `part`, 0, 0, 240 made-up rocks | no difference in aquifer, factor and class |
| `clart_layer` | sections 5 and 6, on a stand-in for Earth Engine with our reading of its documentation | no difference in 4,762 random pixels. Pixels exactly on a slope limit were left out |
| the three yield tables | section 7 | 37 texts, all equal |
| published aspect | rule 2, section 2 | median difference 0.0000045° on a sphere, 0.14° on the ellipsoid. The heights here were resampled, so single pixels differ by any amount |
| `_aggregate_values` | section 4 with `from0` and `after` | 8,000 classes equal; of 4,000 means 197 differ, all exact halves |
| `numpy.percentile`, as `nutrient_stats_for_geometries` calls it | section 5 in exact fractions | 33,000 percentiles, largest difference 3 · 10^-12 |
| `generate_labels_and_classes` | section 7 | read and run on eleven inputs |

**Only read:** `generate_vector` of 157, which has the same loop as 32; the script of soil for all India; `site_properties.py`, which others ran for the issues that are quoted.

[runs/examples.py](runs/examples.py) checks the worked examples of both rules, 180 comparisons, with [rule_1.py](runs/rule_1.py) and [rule_2.py](runs/rule_2.py). These were written by the author of the rules, so they find slips and no misreading. [runs/second.py](runs/second.py) asks the second program, [reference/sites](../../../reference/sites/README.md), for the examples on its doubts that need no range which it lacks: 27 comparisons, and all agree.
