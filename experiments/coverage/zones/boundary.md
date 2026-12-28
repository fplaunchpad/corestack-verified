# Zones: what is covered, and what it is compared with

For revision `d5cdc25d` of CoRE Stack.

## Two pipelines

Water bodies, their area and their centre lead to the zone of influence. That is one line from maps to figures: [rule_1.md](rule_1.md). The other entries take a finished water body or a point and compare it with something else: lines, rasters, seasons, watersheds. None of them gives anything to the zone: [rule_2.md](rule_2.md).

They meet in two places, and neither needs the inside of the other. The outlines of rule 1 are the input of rule 2. In a project, the watersheds of rule 2 (section 9) are the area of interest of rule 1 (section 3). Both use the same flat map and the same formula for the centre, written out in each.

By size, rule 1 is like `native/terrain`. Rule 2 is seven short rules on one geometry. If it is too large, sections 5 and 6 can go first: they have no geometry.

## Covered

| No. | Catalogue entry | Lines | In the rule |
|---|---|---|---|
| 132 | waterbody-polygons-from-lulc | `computing/surface_water_bodies/swb1.py:63-112` | 1, section 3 |
| 29 | mws-centroid | `computing/mws/mws_centroid.py:41-54`, `mws_centroid_local_compute.py:23-44` | 1, section 4 |
| 145 | waterbody-area-choice | `waterrejuvenation/utils.py:744-755`, `computing/zoi_layers/zoi_local.py:179-190` | 1, section 5 |
| 144 | zoi-radius | `zoi1.py:88-125`, `zoi_local.py:193-199`, `waterrejuvenation/utils.py:758-784` | 1, section 6 |
| 146 | zoi-ring-and-area | `zoi1.py:128-153`, `zoi_local.py:213-236`, `waterrejuvenation/utils.py:340-369`, `410-413` | 1, section 7 |
| 147 | hydrological-year-window | `computing/zoi_layers/zoi.py:11-54` | 1, section 8 |
| 138 | waterbody-on-drainage | `waterrejuvenation/utils.py:824-844`, `swb3_local.py:90-102` | 2, section 3 |
| 139 | waterbody-type | `swb3.py:47-154`, `swb5.py:33-131`, `swb3_local.py:105-168` | 2, section 4 |
| 30 | swb-max-catchment-and-stream-order | `computing/catchment_area/catchmentarea.py:25-49`; the functions in use are `computing/utils.py:867-916` and `swb3_local.py:69-87` | 2, section 5 |
| 150 | waterbody-wettest-year | `computing/water_rejuvenation/water_rejuventation.py:259-306`, `388-390` | 2, section 6 |
| 151 | farthest-boundary-point | same file, `331-373` | 2, section 7 |
| 153 | nearest-water-pixel | same file, `53-141`; the function in use is `waterrejuvenation/utils.py:186-242`; `utilities/gee_utils.py:1004-1011` | 2, section 8 |
| 154 | watersheds-near-point | `water_rejuventation.py:144-152` | 2, section 9 |

Entries 150, 151 and the old function of 153 are in code that nothing calls ([#893](https://github.com/fplaunchpad/core-stack-backend/issues/893)). They could go last.

## Taken as given

| Step | Why |
|---|---|
| Land cover of each year | a classifier in Earth Engine |
| Which pixels are in the area of interest | proved in `native/outline` |
| Area of a pixel | proved in `native/ground` |
| Stream order, catchment, drainage lines, rivers, canals | layers of India made elsewhere. Rule 2 only checks whether order and catchment fit together |
| Shares of the seasons | proved in pipeline A |

## Left out

- Identifiers of zones and bodies (`UID`, `wb_id`, `MWS_UID`), and copying the other fields.
- Drawing the circle with corners. A program that needs a drawn circle has to choose them. Which pixels lie in the zone needs none.
- Cutting bodies at the border of a tehsil (`clip_swb_local.py`), and cleaning a shape before the maximum is taken (`computing/utils.py:819-842`, entry waterbody-geometry-cleanup).
- Villages in a body (pipeline C), and cropping and NDVI in a zone.
- Whether the constants of the radius are right. The code gives no source for them.

## Data here

| Data | Where | For |
|---|---|---|
| Land cover of nine years, 10 m | `native/build/india/2017.tif` to `2025.tif` | bodies, nearest water |
| 114 watersheds | `native/build/india/watersheds.json`, `layer.zip` | centres, watersheds near a point |
| 2,676 published water bodies with area, seasons, type, flag, order and catchment | `native/build/pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json` | area, radius, zone, best year, farthest corner |
| Streams of 30 m | `native/build/pipelines/E/distToDrainage.tif` | a rough check of the drainage flag only. Its orders are not those of the published bodies |

Made-up data is needed for years without data, ties, distances at the limit, holes, broken rings, rivers without names and bodies above 103 ha.

## Data that is missing, not downloaded

| Data | Source | Size |
|---|---|---|
| Rivers and canals | `projects/ext-datasets/assets/datasets/River_pan_india`, `Canal_pan_india` | not known. Cut to Chintamani, probably below 1 MB |
| Drainage lines | `projects/corestack-datasets/assets/datasets/drainage-line/pan_india_drainage_lines`; the GeoServer may have a layer for the tehsil | not known, a few MB for a tehsil by our guess |
| Stream order and catchment, 30 m | `projects/corestack-datasets/assets/datasets/Stream_Order_Raster_India`, `projects/ext-datasets/assets/datasets/catchment_area_singleflow` | 2190 by 1782 pixels each for the box of Chintamani, 4 to 16 MB before compression |
| Published zones and centres of watersheds | GeoServer, `swb:waterbodies_zoi_chik_ballapur_chintamani`, workspace `mws_centroid` | we have not looked whether they exist; a few MB |

## What of the project's code runs here

We took single functions out of their files and ran them, without Django and Earth Engine.

| Function | Compared with | Result |
|---|---|---|
| `_compute_mws_centroids` | rule 1, section 4, 114 watersheds | at most 2 · 10^-13 degrees apart |
| `compute_zoi_radius_m` | the function with 60 digits, 2,676 bodies and 20,000 random areas | at most 10^-12 m apart |
| `build_zoi_rings` | rule 1 with `second`, 2,676 bodies | radius within 0.51 mm, the rounding to millimetres; 22 areas of zones differ by 0.01 ha |
| the same circles | corners measured on the ellipsoid | up to 1.05 m inside the radius, from the scale of the UTM zone |
| `_resolve_zoi_time_window` | rule 1, section 8 | read and run on ten windows |
| `add_waterbody_type_flag`, `add_on_drainage_flag` of `swb3_local.py` | rule 2 | made-up lines only |
| `_clip_gdf` | | made-up bodies, for [faults.md](faults.md) |

Section 3 against the published layer: of 2,675 bodies whose inner point is in a region of wet pixels, 2,650 have the same area to 0.1% and the same centre to 0.1 m. The other 25 all touch the border of the tehsil. There the published shape is cut along the line, and the rule takes whole pixels. Their centres are at most 15.3 m apart.

3,000 random points near the edge of a zone: rule 1 and the geodesic on the ellipsoid agree on all. 3,000 random shapes and lines: touching and distance agree with Shapely, for rule 2.

`add_max_stream_order_and_catchment` needs `rasterstats`, which is not installed. All functions for Earth Engine were only read.
