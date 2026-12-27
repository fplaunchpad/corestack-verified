# Pipeline A: what is covered, and what it is compared with

For revision `d5cdc25d` of CoRE Stack. The rule is in [rule.md](rule.md).

## Covered

| Catalogue entry | Lines | Step of the rule | Left out |
|---|---|---|---|
| waterbody-area-and-season | `computing/surface_water_bodies/swb1.py:114-144`, `159-203`, `229-263` | 1 to 4 | the shares of other classes inside a body (`is_all_classes`, lines 148 to 226 and 264 to 299), made only when asked for |
| waterbody-size-category | `swb1.py:235-251` | 5 | `category_ha` in the published layer, which no code here makes |
| area-ored-reconstruction | `area_utils.py:27-46`, `49-94` and `stats_generator/utils.py:2594-2616` | section 4 | the area of the shape as a last resort, on Earth Engine only |
| waterbody-area-split | `stats_generator/utils.py:2594-2616`, `2637-2692` | 6 and 7 | reading the watershed numbers out of a text (`2625-2635`) |
| seasonal-water-share-of-total | `stats_generator/mws_indicators.py:119-153` | 8a | |
| seasonal-water-to-cropped-percent | `mws_indicators.py:42-116` | 8b | |
| mean-seasonal-water-and-rabi-ratio | `mws_indicators.py:553-618` | 8c and 8d | |

The union of the years (`swb1.py:91-95`) is in step 3. The catalogue has it in no entry of this list.

## Taken as given

| Step | Why |
|---|---|
| Land cover for each year | it comes from a classifier on satellite images, in Earth Engine. The plan takes such steps as given |
| Which pixels form one body (`swb1.py:97-112`) | Earth Engine makes the shapes. In the published layer a body is a group of wet pixels that touch by a side or a corner. Checked for Chintamani: 2,672 of 2,676 bodies lie in one such group, and each group that is covered has one body. The other four have two groups each |
| Leaving out single pixels | the published layer has no body for the 681 groups of one pixel in Chintamani. No code in the checkout does this. The caller gives only the pixels of the bodies |
| Cutting bodies at the edge of the tehsil (`clip_swb_local.py:64-73`) | overlap of polygons |
| Which watersheds a body touches (`swb2.py:36-40`, and `mws_uid_list` in the layer) | overlap of polygons |
| Which watershed holds a pixel, needed for `split` = 1 | the centre of the pixel, as in `native/areas` |
| Area of a pixel on the ground | a formula of its row, in floating point, as in `native/areas` |
| Areas of cropped land | sums over classes 8 to 11 in a watershed |

## Not covered, though near

- Trends of water areas (`mws_indicators.py:628-640`, `dpr/gen_mws_report.py:2617`). Trends are in pipeline B.
- The sentences and tables of the watershed and tehsil reports (`dpr/gen_mws_report.py:2484-2800`, `dpr/gen_tehsil_report.py:1768-1808` and `2859-2942`, `dpr/gen_multi_mws_report.py:581-640`). They read the same sheet, and some have limits of their own, such as 30% in rabi.
- Whether a body is on a drainage line, its type, census data and villages. Joins are in pipeline C.
- The class of a pixel from its months. `spec/Envspec/Water.lean` states it. Here it is part of the land cover.

`Water.lean` also states the areas by season, the extent, the shares of the extent, and the mean share of a year. It has no missing data, no size classes, no division among watersheds, no cropped land and no rounding.

## Data for the comparison

| Data | Where | State |
|---|---|---|
| Land cover, 2017 to 2025 | `native/build/india/2017.tif` to `2025.tif` | here. No pixel has data in one year and none in another, so missing data can be tested only with made-up maps |
| Watersheds with cropped areas, 114 | `native/build/india/watersheds.json` | here |
| The same maps in one file | `native/build/whole/data` | here, not used for this draft |
| Published water bodies of Chintamani, 2,676 | layer `swb:surface_waterbodies_chik_ballapur_chintamani`. An earlier search left a copy in the session's scratchpad, `hunt/water/swb_chik_ballapur_chintamani.json` | **has to be copied into `native/build/`**, since the scratchpad can be cleared. SHA-256 begins with `49bd8f3f8206e91f` |

Needed from the layer: the shape, `area_ored`, `total_area`, `category_sq_m`, `mws_uid_list`, `UID`, and for each year from `17-18` to `25-26` the properties `area_`, `k_`, `kr_` and `krz_`. The copy has all of these, for every body.

Only the published figures of the bodies can be compared directly. For the watersheds we do not have the published sheet or indicators, so the project's code has to calculate them from the layer.

## Which code runs here

| Code | Runs locally | How |
|---|---|---|
| `swb1.py`, `swb2.py`, `gee_area_ored` | no, Earth Engine only | the published layer stands in for it. The revision and settings that made the layer are not known: it has ground areas and the last year, and `swb1.py` has neither |
| `add_area_ored_to_gdf` | yes, pandas | the module imports `ee`, which `.tools/venv` has |
| `_swb_ored_area`, `create_excel_for_swb`, `create_excel_crop_inten` | yes, pandas | take the functions out of the file, and catch the table that they give to `to_excel` |
| `compute_avg_season_water_to_cropped_percent`, `compute_avg_season_surface_water_percent` | yes, pandas | the same. They take the rows of one watershed |
| `mws_indicators.py:553-618` | not alone | it is inside a long function that reads the workbook. It is two means and a quotient, and the comparison has to say that it restates them |

**Rounding.** `create_excel_for_swb` rounds to 0.01 ha before the figures are made. For a comparison of the rule, replace `DataFrame.round` by a function that changes nothing. With the rounding, shares of water in Chintamani differ by up to 0.85 percentage points in rabi and 1.38 in zaid, and shares of cropped land by up to 0.06.

## What a trial gave

Run on 27 December 2026, in Python in the scratchpad, on Chintamani. This is a test of the words, not a verification.

- **Bodies, steps 2 to 4.** The extents and all 27 season areas agree with the published layer for 2,652 of 2,676 bodies, within 0.1% of the extent, or 0.1 m² for a small body. In the other 24 the layer has a larger extent than the pixels inside its shape. 22 of them list a watershed outside the tehsil, so the shape was cut and the areas are those of the whole body. The other two, `5850180` and `5850006`, list only watersheds of the tehsil, and we do not know why they are smaller.
- **Size class.** The same for all 2,652.
- **Watersheds, steps 6 to 8, `split`, `base` and `bare` = 0.** 93 of the 114 watersheds have no such cut body. For all 93, the six shares differ from the code by at most 0.0001 percentage points, which is the last digit, with its early rounding switched off. The ratio differs by at most 0.0004, since the code divides rounded means. The mean areas agree to 0.0000003 ha.

For the other 21 watersheds compare from the layer (section 4), where the areas of the whole body are known.

**Not tried:** section 4 as a whole, `split` = 1 against another program, `gaps`, `bare`, and any tehsil but Chintamani. A second layer, for Jamner, lies beside the first, but we have no land cover for it.
