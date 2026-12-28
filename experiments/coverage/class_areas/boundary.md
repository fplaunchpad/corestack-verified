# Areas of classes: what is covered

For revision `d5cdc25d` of CoRE Stack.

One rule covers the arithmetic of all ten entries. It needs four things that a plain "area of a set" does not have: tests on several maps joined by *all* or *any*, a weight for each term (only for 118), a second selection for the share, and a value for missing pixels that differs from map to map.

## How each entry fits

| No. | Entry | Lines | Fits | Where it does not |
|---|---|---|---|---|
| 31 | stream-order-area-percent | `misc/stream_order.py:285-331`, `local_compute_helper.py:1119-1231` | fully | - |
| 117 | ever-cropped-area | `cropping_intensity.py:258-297`, `cropping_intensity_local.py:101-117` | fully for the local code | Earth Engine drops a pixel with a gap in any year. That cannot be said in the table, on purpose |
| 118 | cropping-intensity | `cropping_intensity.py:299-333`, `cropping_intensity_local.py:120-144`, `local_compute_helper.py:1482-1497`, `zoi_local.py:239-259`, `zoi2.py:60-72` | with weights 1, 2, 3 | Not an area but a weighted sum, the only entry that needs weights. Zones around water bodies overlap: one run for each zone, or for each group without overlap. The merge of old and new years (issue 21) is no part of it |
| 201 | observed-afforestation-area | `afforestation_area_estimation.py:55-69` | fully, with one district as the only watershed | The gain map itself is an input. It can be had without it: 0 at the start and 1 at the end |
| 208 | fringe-loss-and-degradation-area | `forest_fringe.py:198-275` | the four areas | The area of the fringe is the area of a drawn ring and not of pixels, `mws_area_in_ha` too. The change is a mean over images that overlap, so it can be a fraction. Only a mean of exactly -1 counts, and the map has to say that |
| 211 | tree-in-shrubland-transition-area | `tree_in_grassland.py:172-238` | the 13 areas | The code 0 to 6 for each pixel (`:324-352`) is a map and not an area. Its function is not called: the call is a comment |
| 214 | tree-class-area-per-watershed | `ccd_vector.py:140-180`, `canopy_height_vector.py:141-182`, `overall_change_vector.py:109-168`, their local forms, `local_compute_helper.py:1066-1125` | fully | - |
| 241 | crop-and-tree-cover-area | `soil_health_helper.py:11-47`, `126-179` | the two sums | The entry includes the area of a pixel on the ellipsoid, which is an input here (`native/ground`) |
| 337 | categorical-class-area | `local_compute_helper.py:1062-1116`, `1177-1218` | fully | Values that are not whole are rounded first, a half to the even number. Here classes are whole |
| 338 | ever-class-union-area | `local_compute_helper.py:1267-1324` | fully | A year whose map does not reach the watershed is a map of missing values here. The code refuses maps of different size |

None of the ten was forced. With areas as an input, 337 and 338 are the rule itself, and the others are tables for it. If "the area of a pixel" counts as part of an entry, 241 and the local functions need a proof of the area as well.

For the entries that [joins.csv](../joins.csv) calls partly proved (31, 214, 241, 337), the rule has what is missing there: the percent, the codes 0 and below, the sums over classes, and lists of values. The program `native/areas/table.ml` has one map and the codes 0 to 14, so it does not cover the entries with several maps.

## Taken as given

| Step | Why |
|---|---|
| Which pixels are in a watershed | `native/outline`. Two pixels of Chintamani are inside two watersheds of the project, 0.02 ha |
| Area of a pixel, by row | `native/ground` |
| Maps on one grid | `native/regrid` |
| Most frequent class of several years | entries 206, 215, 343 |
| Context of trees and shrubs, and its most frequent value | entries 209, 210 |
| The fringe as a map | entry 207, geometry |
| Overall change, change of tree patches, density and height classes | entry 213 and layers made elsewhere |
| Stream order | a layer of India |
| Hectares and percents for display | 1 ha is 10⁸ cm², 1% is 10,000 millionths |

## Data

Used, in `native/build`: `india/2017.tif` to `2025.tif` and `watersheds.json`, `pipelines/B/crop_intensity.chik_ballapur_chintamani_intensity.json`, and `deforestation-data/run_2010/made_*.tif`. All other maps are made up.

Not here and not downloaded. Sizes are our estimates, for Chintamani:

| Data | Source | Size |
|---|---|---|
| Stream order, 30 m, and its published layer | GeoServer of CoRE Stack, `stream_order` | below 1 MB and 2 MB |
| Tree density, height and overall change, 25 m, with layers | the same, `tree_ccd_vector`, `canopy_height_vector`, `tree_overall_vector` and the rasters | below 5 MB |
| Trees in grassland and forest fringe, layers | the same, `tree_in_grassland`, `forest_fringes` | about 2 MB each |
| Soil map of nitrogen, for its grid | `data/base_layers/soil_health/soil_health_N.tif` of the server | unknown. The header is enough |
| An intensity layer made on Earth Engine, with its land cover | GeoServer, for example Tharad | about 2 MB and 50 MB |

## The project's own code, run here

All in [runs](runs). `P` is a Python with rasterio, geopandas, shapely and pyproj.

| File | What it does |
|---|---|
| `rule.py`, `tables.py` | the rule and the tables in Python. **The author of the second program should not open them** |
| `examples.py` | the examples, and 3,000 random tables: two forms of the rule agree, and filling the gaps keeps an area between `area` and `area` + `open` |
| `load.py` | stand-ins for Django, the queue and the settings |
| `P run_local.py` | the local functions, about two minutes |
| `run_gee.py` | the Earth Engine functions on a stand-in, with `.tools/venv/bin/python` |
| `P faults.py` | the runs behind [faults.md](faults.md) |

What came out, with the area of a pixel that each function uses itself:

| | Compared | Largest difference |
|---|---|---|
| 117, 118 areas, 114 watersheds, 9 years | 5,244 figures, local code | 0.02 ha, from the two pixels that lie in two watersheds |
| 118 intensity | 1,026, local code | 0.00005 |
| 337, 16 sets of classes | 1,824 areas and 1,824 percents, local code | 0.02 ha and 0.0017 percentage points, the same two pixels |
| 338, water in any of 9 years | 114, local code | 0.000002 ha |
| 241, on 10 m | 24, local code | 0.000006 ha |
| 214, 31, made-up maps | 224 and 176, local code | 0.0000002 ha, 0.00005 percentage points: the rounding of the share |
| 201, forest of 2010 and 2020 in a district | 3, local code | none: 376,790.1875 and 17,979.25 ha, share 0.047717 |
| 117, 118, 31, 208, 211, 214, made-up maps | 100, 44, 20, 52, 56, Earth Engine code on the stand-in | below 10⁻¹⁴ ha, and the rounding of the share |
| Published intensity layer | 5,130 yearly areas, 114 areas ever cropped, 1,026 intensities, on the sphere | 0.003% of the watershed, 0.004%, 0.00006. The layer comes from the local code, so this is no check of Earth Engine |

A watershed without a pixel is missing in the rule and 0.0 in the local code.

Not run: Earth Engine itself, the tasks from end to end, and any published layer of 31, 201, 208, 211, 214 or 241. `run_gee.py` has one grid and whole pixels, so it says nothing about the weights on the edge, the scales of 10, 25 and 30 m, or what Earth Engine gives for a watershed without a pixel of the class.
