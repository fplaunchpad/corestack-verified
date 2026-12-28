# Places and records: what is covered, and what it is compared with

For revision `d5cdc25d` of CoRE Stack.

## Two rules

[rule_1.md](rule_1.md) rests on positions and shapes, [rule_2.md](rule_2.md) on records by village or watershed. Neither needs the other. If a rule is too large for one proof, sections 7 to 9 of rule 1 (the nearest facility) and sections 7 and 8 of rule 2 stand alone.

## Covered

| No. | Catalogue entry | Lines, under `computing/` | In the rule |
|---|---|---|---|
| 130 | tehsil-watershed-selection | `terrain_descriptor/store_watersheds_for_tehsils.py:36-42`, `81-150`, `202-215` | 1, section 3 |
| 256 | first-intersecting-watershed-join | `misc/green_credit.py:45-62` and `green_credit_local_compute.py:32-54`, and the same lines for agroecological space, conflict, mining and factories | 1, section 4 |
| 350 | nrega-point-selection | `misc/nrega.py:81-94`, `nrega_local_compute.py:29-41` | 1, section 5 |
| 345 | facility-inventory | `misc/facilities/pipeline.py:273-297` | 1, section 6 |
| 344 | nearest-facility-distance | `misc/facilities/pipeline.py:300-321`, `324-409`, `478-484` | 1, sections 7 to 9 |
| 348 | village-record-join | `misc/livestocks/pipeline.py:170-182`, `481-502`, `misc/antyodaya/pipeline.py:200-222`, `600-615` | 2, section 3 |
| 346 | livestock-totals | `misc/livestocks/pipeline.py:132-152` | 2, section 4 |
| 347 | source-value-validation | `misc/livestocks/pipeline.py:155-167`, `misc/antyodaya/pipeline.py:155-197`, `utilities/pipelines/schema.py:226-285` | 2, section 5 |
| 349 | group-overview-statistics | `misc/livestocks/pipeline.py:274-296`, `misc/antyodaya/pipeline.py:374-403` | 2, section 6. No line of the code calls either function |
| 129 | zone-and-watershed-selection, what is missing | `local_compute_helper.py:1500-1516`, `lulc_X_terrain/lulc_on_plain_cluster_local.py:326-328`, `lulc_on_slope_cluster_local.py:324-326` | 2, section 7 |
| 131 | elevation-statistics, what is missing | `misc/digital_elevation_model_local.py:149-183`, `misc/digital_elevation_model.py:167-200` | 2, section 8 |

The status "computed" of facilities (`pipeline.py:836-841`) says only that some facility was found for the tehsil. Section 8 of rule 1 has a state for each village and class in its place.

## Covered already, and not written again

| Entry | Where | What differs |
|---|---|---|
| 129, the zone | [native/overlaps](../../../native/overlaps/README.md), entry 342: the zone with the largest overlap | [joins.csv](../joins.csv) calls it missing. It was proved after that line was written |
| 129, the labels above a limit of area | [native/terrain](../../../native/terrain/README.md) | area of the pixels there, a stated area here |
| 131, number and sum of the heights inside | [native/landforms](../../../native/landforms/README.md) | rule 2 adds lowest, highest and the division |
| 255, restoration-class-area | [native/class_areas](../../../native/class_areas/README.md), its "any table": four figures, one for each class 0 to 3 | see below |

**255.** A missing pixel is not class 0 there, which was the difference of `native/areas/table.ml` in `joins.csv`. The header is `0 1 -1000000 4`, then for each class `v` from 0 to 3 the numbers `1 1 1 1 0 1 v v 0`, then `W H D 1` and the areas of a pixel for each row. *open* is the land without a class, which the code does not give. The second program for that rule, with this table, gives the areas of CoRE Stack's own function on a made-up map with other codes and gaps ([runs/restoration.py](runs/restoration.py)). The proved program was not run with it, as it is not built here, and the real restoration raster is not here. Area on the ellipsoid in place of a sphere stays as a difference ([#155](https://github.com/fplaunchpad/core-stack-backend/issues/155)).

## Taken as given

| Step | Why |
|---|---|
| Outlines of tehsils, villages and watersheds, facilities with their class, works, mines and sites | layers made elsewhere |
| Terrain label, index and class of a village | proved elsewhere (labels), or the result of a statistics library |
| Reading a file: what is a number, what is a blank | the format of the source |
| Finding a tehsil by its name in the village map (`utilities/pipelines/admin.py`) | not in these entries |

## Left out

- Copying of fields, and names of columns.
- Repair of outlines that cross themselves (`buffer(0)`). The rule reads them by counting edges, as in `native/overlaps`.
- Lines as features. The layers of 256 that we know have points and polygons.
- The clip of watersheds at the tehsil, which nothing asks for by default.
- The box around the tehsil in which facilities are read.

## Data here

| Data | Where | For |
|---|---|---|
| 114 watersheds, 443 village outlines of Chintamani | `native/build/india/watersheds.json`, `native/build/pipelines/C` | shapes. The union of the villages stood for the tehsil |
| Employment works of Chintamani | `native/build/pipelines/C` | not opened: made-up points were enough |

**Missing, not downloaded:** facilities, livestock table, Mission Antyodaya, the village map with the two numbers, tehsil outlines, restoration raster, mines, sites and conflicts.

## What of the project's code runs here

Single modules were loaded from the checkout with stand-ins for Django, Celery and Earth Engine ([runs/load.py](runs/load.py)). `utilities/pipelines` is the project's own. The Python packages are geopandas 1.2.1 and pandas 3.1.2. [runs/faults.py](runs/faults.py) was also run with the versions that the project names, geopandas 0.14.1 and pandas 2.1.3, except for the part with rasters. The results of the faults are the same.

[runs/compare.py](runs/compare.py), 5 seconds:

| Function | Compared with | Result |
|---|---|---|
| `_select_microwatersheds_for_tehsil` | 1, section 3, `touch` | 300 made-up maps, no difference |
| `_compute_green_credit_for_watersheds` | 1, section 4 | 300 made-up maps: the same features have a watershed. Of 79, 8 get another one than `first`, 9 another one than `largest` |
| `_compute_nrega_for_watersheds`, `_inventory` | 1, sections 5 and 6 | 300 maps with 6 points each, none on a side: no difference |
| `representative_point`, as `_village_points` calls it | 1, section 7 | 557 real outlines, 555 equal to 10^-9 degree. The other two have corners 10^-8 degree above each other at the middle, and rounding in floating point takes another level. They differ by 0.00000002 and 0.00003 degree |
| `_nearest` | 1, section 8 | 60 villages: 4 get another facility, up to 167 m farther. For the same facility the distances agree to the rounding |
| `_derive_livestock_metrics` | 2, section 4, `quiet` = 1 | 500 villages with gaps, no difference |
| `_overview` of Antyodaya | 2, section 6, `each`, `skip`, `equal` | 200 tables, no difference |
| `filter_large_watersheds` | 2, section 7, `column` | 200 tables, no difference |

**Only read:** the Earth Engine versions of 256, 131, 129 and 350.

[runs/real.py](runs/real.py) has the counts on real outlines. [runs/examples.py](runs/examples.py) checks the worked examples, 137 comparisons, with [rule_1.py](runs/rule_1.py) and [rule_2.py](runs/rule_2.py). These were written by the author of the rules, so they find slips and no misreading. The refusals for size and range are not in them.
