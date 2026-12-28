# Overlaps: what is covered, and what it is compared with

For revision `d5cdc25d` of CoRE Stack. The rule is in [rule.md](rule.md).

## Covered

| No. | Catalogue entry | Lines | In the rule |
|---|---|---|---|
| 23 | watershed-specific-yield-whole-area | `computing/misc/aquifer_vector.py:118-155`, `aquifer_vector_local.py:256-302`, `computing/mws/well_depth.py:121-139` | section 7, over the whole watershed |
| 24 | watershed-specific-yield-known-part | `aquifer_vector_local.py:319-377`, `computing/mws/generate_hydrology_local.py:1503-1508` | section 7, over the known part |
| 25 | aquifer-composition | `aquifer_vector.py:157-217`, `aquifer_vector_local.py:143-192` | section 8 |
| 26 | soge-largest-overlap | `computing/misc/soge_vector.py:51-122`, `soge_vector_local_compute.py:32-139` | section 9 |
| 245 | aez-zone-overlap-selection | `computing/farm_boundaries/et_intersection.py:327-380` | section 10, list |
| 246 | exact-overlap-weighted-mean | `et_intersection.py:473-553` | section 11 |
| 250 | farm-cropping-intensity | `et_intersection.py:610-724`, `computing/farm_boundaries/lulc_intersection.py:119-190`, `computing/local_compute_helper.py:1482-1497` | section 12 |
| 342 | agroecological-zone-choice | `local_compute_helper.py:1519-1548` | section 10, largest |
| 287 | mws-village-overlap, the overlap | `stats_generator/utils.py:2297-2325` | sections 5 and 13 |

Sections 2 to 6 are the core, and all nine use it. If the pipeline is too large, sections 11 and 12 can go last: they need the grid, but nothing else needs them.

## Taken as given

| Step | Why |
|---|---|
| From the text of a yield to a number | entry 22 |
| Land cover, and the rasters of evapotranspiration | classifiers and models made elsewhere |
| The sources: aquifers, blocks, zones | layers of India |
| Outlines of farms, already cut at the tehsil | entries on farm boundaries |
| `K_j`, the area of a cell | the same area as in `native/ground`, for a cell of 0.001 by 0.01 degree. This is within the size that it takes |

## Left out

- Rasters of two zones laid on top of each other (`et_intersection.py:385-455`), and what is made of the farm means: correction, dryness, drought.
- Well depth itself, and the attributes that are copied from the largest polygon.
- Closing hairline gaps in the tehsil (`tehsil_boundary.py:80-85`).
- The first zone that a tehsil touches, on Earth Engine ([#145](https://github.com/fplaunchpad/core-stack-backend/issues/145)).
- People and shares of villages: `native/villages`.

## Data here

| Data | Where | For |
|---|---|---|
| 114 watersheds, 57,022 corners, 21 holes, up to 3 parts | `native/build/india/watersheds.json` | `W` |
| 443 village shapes, 14,236 corners, some of them the same | `native/build/pipelines/C/panchayat_boundaries.chik_ballapur_chintamani.json` | a real layer, also in place of aquifers and blocks |
| Land cover of nine years | `native/build/india/2017.tif` to `2025.tif` | intensity of made-up farms |

The corners in `watersheds.json` have 8 decimals. Those in `layer.zip` are the originals.

## Data that is missing, not downloaded

We asked no server, so the sizes are not known.

| Data | Source, from `computing/config.yaml` | What it would show |
|---|---|---|
| Aquifers | `s3://corestack-datasets/base_layers/static_layers/aquifer/aquifer.geojson` (line 19) | polygons that overlap or cross themselves, blank names, rocks outside the list |
| Agroecological zones | `s3://corestack-datasets/base_layers/AEZs/Agro_Ecological_Regions.shp` (line 227), see [#843](https://github.com/fplaunchpad/core-stack-backend/issues/843) | whether one code has several polygons, and how long the edges are |
| Extraction stage | `s3://corestack-datasets/base_layers/static_layers/soge/soge.geojson` (line 42), and the files `gwra_<year>.geojson` in `base_layers/SOGE` that the local code reads, for which no source is given | blocks in several polygons |
| Published layers of both | GeoServer, workspaces `aquifer` and `soge`, for Chintamani | a comparison of figures. The issues say that they exist |
| Farms of a tehsil | `farm_boundaries/<state>/<district>/<block>/farms/static.parquet` on the server | real farms |
| Monthly evapotranspiration of a zone | `ARCHIVE_DATA_DIR` on the server | real means |

## What of the project's code runs here

We took single functions out of their files and ran them with stand-ins for Django and the file paths ([project.py](runs/project.py)). [compare.py](runs/compare.py) has the comparison.

| Function | Compared on | Result |
|---|---|---|
| `_compute_aquifer_properties_for_watersheds` | every 4th watershed (29), villages with made-up rocks and yields | yield within 4.9 · 10^-7, class equal on 29 |
| `compute_watershed_specific_yield` | the same | yield within 5.5 · 10^-7, known share within 1.2 · 10^-6. Both empty for the one without a known part |
| `_compute_soge_for_watersheds` | the same | same largest polygon on 29, share within 1.1 · 10^-6 (without a stored area) |
| `compute_farm_cropping_intensity` of `et_intersection.py` | 60 made-up farms on the real land cover, 9 years | within 5.0 · 10^-5, the rounding |
| `_extract_farm_zonal_means` | the same farms, two bands, one with gaps | within 5.0 · 10^-5, the rounding |
| `resolve_aez_code`, `_get_aez_zones`, `validate_geometry`, the copy in `lulc_intersection.py` | made-up shapes | for [faults.md](faults.md) |

A yield within half a millionth is the rounding of the rule.

The exact area itself ([real.py](runs/real.py), [more.py](runs/more.py)):

- All 1,130 pairs of watershed and village shape that touch: Shapely and the exact area agree on which have a shared area. The shares are at most 1.8 · 10^-13 apart.
- A second exact method, which adds up the areas below the edges and cuts nothing, gives the same fractions on all 97 pairs tried.
- 300 random pairs, about half of the shapes with crossing sides: equal to Shapely after `make_valid` to 4.2 · 10^-13 of 0.001 square degrees.

All code for Earth Engine was only read. `create_excel_mws_inters_villages` was read, and its overlap was worked out again with Shapely in degrees.

## Runs

With a Python that has Shapely, GeoPandas, pyproj and rasterio, from the root of the repository: `python experiments/coverage/overlaps/runs/examples.py` (1 s), `faults.py` (10 s), `more.py` (30 s), `compare.py` (1 min), `real.py` (3.5 min). `shared.py` is the exact area, `rule.py` the rest of the rule. Used here: Shapely 2.2.0 with GEOS 3.14.1.
