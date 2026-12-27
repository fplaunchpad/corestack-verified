# Pipeline C: what is covered, and what it is compared with

For revision `d5cdc25d` of CoRE Stack. The rule is in [rule.md](rule.md). `utils.py` is `stats_generator/utils.py`, and the `swb` files are in `computing/surface_water_bodies/`.

## Covered

| Catalogue entry | Lines | Step of the rule | Left out |
|---|---|---|---|
| mws-village-overlap | `utils.py:2297-2340` | 1 | the overlap itself |
| village-demographics-percent | `utils.py:3290-3358`, `dpr/gen_village_report.py:309-323` | 2, 3 | number of households, men and women |
| village-sc-st-share | `stats_generator/village_indicators.py:105-116` | 3 | defaults for livestock and facilities (`119-129`) |
| nrega-works-counting | `utils.py:2703-2791`, `2807-2873`, `2970-2991` | 6, 7 | reading dates and texts, see appendix A of the rule |
| nrega-share-by-category | `village_indicators.py:87-102`, `stats_generator/mws_indicators.py:871-899`, `dpr/gen_tehsil_report.py:2532-2583`, `2645-2658`, `dpr/gen_mws_report.py:4180-4320` | 8 | which villages are marked for a low watershed (`gen_tehsil_report.py:2585-2625`) |
| waterbody-villages | `swb3_local.py:185-207`, `swb3.py:182-222`, `swb5.py:155-202` | 9 | the text of the names |
| waterbody-watershed-uid | `swb2.py:36-64` | 9 | the text of the identifier. The rule rejects one made from a position in a list |
| census-area-fallback | `swb4_local.py:31-41`, `swb4.py:64-85` | 10 | |
| census-waterbody-matching | `swb4_local.py:88-103`, `swb4.py:88-159` | 11, 12 | copying the census columns to the body |

People of a watershed (steps 4 and 5) are in no entry. The code has no such total. It is here because the reports put figures of villages beside the share of the area, and because only a total can be kept or lost.

**Left out: waterbody-pond-merge** (`merge_swb_ponds.py:241-373`). Its result is a union of shapes, its input layer is not in our data, and nothing reads what it makes ([#894](https://github.com/fplaunchpad/core-stack-backend/issues/894)).

**If this is too large for one pipeline**, leave out part D first. It has no input data here, and shares nothing with the other parts but the idea of a table of pairs. Parts A to C depend on each other less by their numbers than by their keys: only step 4 uses results of A and B together.

## Taken as given

| Step | Why |
|---|---|
| Areas of overlap, merged for the parts of a village | overlap of polygons. The plan takes these as given. Section 2 of the rule says what it relies on |
| Which watershed and villages hold a work | a point in a polygon. A point on a border lies in none, with `within` |
| Which watersheds and villages a body touches | overlap of polygons. The code also counts a shared border |
| Which bodies come within 90 m of a census point | distance between shapes |
| Area of a body | pipeline A |
| Year and category of a work | reading of texts, appendix A of the rule |
| Whether a village has one row for the whole and others for parts | the layer does not say. `parts` states what the caller believes |

## Not covered, though near

- The type of a water body, river or canal: the layers are missing.
- Dividing the area of a body among watersheds: pipeline A.
- Livestock, distances to facilities, and village survey scores. `mws_indicators.py:1057-1125` takes the largest or the first over all villages that touch.
- How many works a tehsil has, and which of them are the same work twice.

## Data for the comparison

| Data | Where | State |
|---|---|---|
| Watersheds, 114 | `native/build/india/watersheds.json` | here, all numbers differ |
| Villages, 443 rows | `native/build/pipelines/C/panchayat_boundaries...` | here. 338 villages: 331 with one row, 6 with two, the town with 32. 68 more rows have the number 0 |
| Works, 84,891 | `native/build/pipelines/C/nrega_assets...` | here. The features have no shape: the point is in `lon` and `lat`. 23,923 lie in a watershed |
| Water bodies, 2,676 | `native/build/pipelines/A/swb...` | here. Their watersheds are in `mws_uid_list`, separated by `\|`. `MWS_UID` is empty |
| Census of water bodies | nowhere | **missing.** The layer has the result: 212 bodies with a census record. The points that lost, and those near no body, are not known |

- Watersheds outside the tehsil are named in `mws_uid_list` for 24 bodies, 18 different ones. A comparison has to leave them out.
- `intersecting_villages` in the layer comes from another village layer, for all of India. The names agree with our village layer for 1,754 of 2,676 bodies. So compare with the project's code run on our layer, and not with the published names.

## Which code runs here

Take the functions out of the file, and catch the table that they give to `to_excel`. The Python with geopandas is needed.

| Code | Runs locally | How |
|---|---|---|
| `create_excel_mws_inters_villages` | yes | with a `layer_source` that returns the village layer. Areas are in square degrees there. The shares agree with those from UTM 43N within 0.02 points, apart from six pairs with split villages |
| `create_excel_for_village_boun` | yes | as it is |
| `create_excel_for_nrega_assets` | yes | the features need a point from `lon` and `lat` |
| `fetch_village_asset_count`, `create_excel_village_nrega_assets` | yes | the same, and a `layer_source` |
| `add_village_name_flag` of `swb3_local.py` | yes | with the village layer in place of `_load_reference`. The name field is `vill_name` |
| `waterbody_wbc_intersection_local` of `swb4_local.py` | yes, on made-up points | with a function in place of `read_vector_in_bounds` |
| `calculate_demographics` | yes | takes the properties of one row |
| `swb2.py`, `swb3.py`, `swb4.py`, `swb5.py` | no, Earth Engine only | |
| parts of `gen_mws_report.py`, `gen_tehsil_report.py`, `mws_indicators.py` | not alone | they are inside long functions that read a workbook. A comparison would restate them |

**Where the code has to differ from the rule**: split villages in step 1 (6 pairs), counts of 7 villages with `parts` = 0 (none with 1), category 2 in the watersheds, the last year in the watersheds, works of the town, names in place of numbers in step 9, ties in 11 and 12.

## What a trial gave

Run on 27 December 2026, in plain Python in the scratchpad, on Chintamani. This is a test of the words, not a verification. All examples of the rule with tables were run as well, apart from 2, 11, 12, 17 and 18, which are worked by hand. The checks for refusal were not written. Areas were taken in UTM 43N.

| | |
|---|---|
| Pairs of watershed and village | 876. A 877th is below half a square metre |
| Slack needed | 2 m² |
| Watersheds that meet no village, villages that meet no watershed | 1 and 0 |
| Watersheds with `double` above rounding | 1: `2_31566`, 7.7 ha |
| People, literate, SC, ST with `parts` = 0 | 298,289, 193,370, 73,074, 31,575 |
| The same with `parts` = 1 | 378,620, 252,820, 85,316, 35,870, as the code gives |
| `carry` = 0 | 295,735.53 people in watersheds, 2,553.47 in the rest |
| `carry` = 1 and 2 | 955,840 and 298,289 people in watersheds |

Works for 2005 to 2025, `unknown` = 0. No work is undated or in another year.

| | outside | counted | categories 0 to 7 |
|---|---:|---:|---|
| Watersheds | 60,968 | 23,923 | 2,056, 4,993, 1,013, 2,813, 2,150, 17, 2,468, 8,413 |
| Villages, `shared` = 0 | 67,675 | 17,216 | 1,274, 3,316, 663, 1,774, 1,664, 16, 2,046, 6,463 |

With `shared` = 1 the table of villages adds up to 17,224. 41 watersheds are low, and 7 of them have no work. For watersheds, categories 1 and 3 to 7 agree with the code.

**Not tried:** another tehsil, a second program, and step 11 against real census points.
