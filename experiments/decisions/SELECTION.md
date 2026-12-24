# Selection

## Rule (written before any commit was looked at)

1. Walk back from `origin/dev` with `git log --no-merges origin/dev`, in git's default order, restricted to
   commits that touch `*.py` outside tests, migrations and settings. All Python directories count, since the
   brief says "or similar".
2. A commit is *considered* when its diff touches code that produces numbers. Commits whose diff
   is plainly only plumbing are listed in bulk with the reason "no numeric calculation changed".
3. A considered commit qualifies when all hold:
   (a) it alters results because of a decision about meaning (denominator, missing data, time window, unit,
       threshold, double counting, class boundary), not a crash, speed, naming or plumbing;
   (b) the intended behaviour after the change is clear from the commit, its tests, comments or documents;
   (c) the calculation can be described in under a page without code.
4. Skipped as already used: SCS-CN runoff, well depth and aquifer yield, cropping intensity, surface water by
   season, the drought rules and calendar, and the cases in `reference/defects/README.md`.
5. Take the first 5 that qualify in that order. If one decision is spread over consecutive commits to the same
   calculation, they form one case, placed at the newest. A later duplicate of a case (same change on another
   branch) is not a new case.
6. If fewer than 5 qualify, report that; do not relax the rule.

## Result

Tip `800ff992` (24 December 2026). The walk covered 51 non-merge commits that touch Python, from `3c6e0a1b` to `8504cccc`, and stopped at the fifth case.

| Case | Commit | Before | Decisions |
|---|---|---|---|
| groundwater_block_figures | `ddb1cc50` | `acd58a75` | 5 (2 strong) |
| land_cover_areas | `c7d8c577` | `e5297dee` | 2 |
| structure_site_check | `b77359cc` | `b1f46701` | 14 (7 of kind, 7 of value) |
| fire_and_mining_figures | `a2b2d469` | `ec915bb8` | 7 |
| seasonal_report_figures | `8504cccc` | `d390d15f` | 4 (1 weak) |

## Commits considered, in walk order

| | Commit | Result and reason |
|---|---|---|
| 1 | `3c6e0a1b` geocoder endpoints | skip, new lookup service |
| 2 | `ddb1cc50` add more cols and update unit | **case 1**, unit and missing data |
| 3 | `e05fad4c` token check, report maps | skip, no calculation |
| 4 | `1526bc93` lulc-vector fixes | skip, order of sheets and guards against a crash |
| 5 | `8cabbffb` revamped tehsil report | skip, new report from another service, no earlier calculation to compare |
| 6 | `2d117976` public API renames, batch lookups | skip, plumbing |
| 7 | `4172f369` update six tests | skip, tests only |
| 8 | `ecd9b854` upload names | skip, input validation |
| 9 | `20d33fde` upload names, GDAL | skip, input validation |
| 10 | `19d9e0ff` basin and batch APIs | skip, new feature, no earlier calculation |
| 11 | `e9d3a17c` hydrology speed | skip, speed |
| 12 | `56c2b6c0` STAC output directory | skip, paths |
| 13 | `00328156` STAC output directory | skip, paths |
| 14 | `42790c85` central data directory | skip, paths |
| 15 | `ccf698bf` LULC v4 temporal correction | skip, already used (defect case 8) |
| 16 | `d339b68f` runoff, aquifer yield | skip, already used (runoff, well depth, defect cases) |
| 17 | `02a33c38` public API cleanup | skip, names, documents and a new nearest-waterbody lookup |
| 18 | `92f1c7fe` band renamed | skip, names, and hazard class areas already used |
| 19 | `fd2ecd10` hazard timeseries final | skip, already used (hazard class areas) |
| 20 | `091d4d6b` hazard updates | skip, already used (hazard class areas) |
| 21 | `08ae8147` STAC generation | skip, plumbing |
| 22 | `6dc6d6cb` STAC sync | skip, plumbing |
| 23 | `a211f6c6` removed false checkers | skip, plumbing |
| 24 | `c2005e05` GeoServer gate | skip, plumbing |
| 25 | `c7d8c577` combined 6 and 13 | **case 2**, class meaning |
| 26 to 32 | `747366d4`, `971a2979`, `1701a896`, `520b58d9`, `975552d0`, `c9558493`, `00b9c0a9` | skip, tests only |
| 33 | `34ac38e8` created_by | skip, no calculation |
| 34 | `f2ee1a58` permission check | skip, no calculation |
| 35 | `863fd823` update tests | skip, tests only |
| 36 | `c7659485` remove plantation from documents | skip, documents only |
| 37 | `7ad3f016` removed welldepth | skip, drops a column, and well depth already used |
| 38 | `1382636e` compact API outputs | skip. The new tehsil totals have no earlier version. The change of years in the land cover sheet appears to be defect case 7 |
| 39 | `200c00b9` layer syncing | skip, plumbing |
| 40 | `e5297dee` hazard timeseries | skip, new layer, hazard class areas already used |
| 41 | `6825b7f6` local layer errors | skip, plumbing |
| 42 | `f3386a01` api fixes | skip, paths, names and documents |
| 43 | `5f929761` NDVI metadata | skip, metadata |
| 44 | `4d8989d9` NDVI to LULC v4 | skip, see doubt 1 |
| 45 | `f3946df0` fixed imports | skip, plumbing |
| 46 | `790205d0` local layer server | skip, plumbing |
| 47 | `b77359cc` rule ranges | **case 3**, thresholds and class boundaries |
| 48 | `0d445e00` fallback for watershed lookup | skip, a second source for a lookup |
| 49 | `a2b2d469` zero defaults for fire and mining | **case 4**, missing data |
| 50 | `42174612` drop placeholder rows | skip, see doubt 2 |
| 51 | `8504cccc` latest populated year | **case 5**, time window and missing data |

I read the full calculation changes of the likely commits. For the API, path and STAC commits (1, 6, 10, 12 to 14, 21 to 24, 41, 42) I went by title, file list and, for six of them, a search of the changed lines for arithmetic. For test-only commits I went by title and file list.

## Doubts

1. `4d8989d9` moves the NDVI series to a new land cover product and adds plantation to its tree mask. I read it as following a new input, not a separate decision. If it counts, it comes before `b77359cc` and case 5 drops out. It would repeat the decision of case 2.
2. `42174612` drops blank rows from lists of conflicts, factories and mines in a report. It is about missing data, but gives names, not a number. If it counts, it replaces case 5.
3. Case 1: the commit gives no reason. The unit change alters a label and not the numbers, and the data dictionary at the tip still says bcm. The -9999 code is commented out, not removed. Only two decisions are strong.
4. Case 2 has two decisions, which are close to one. It can hardly separate the two methods. Other files at the old revision already treat plantation as trees.
5. Case 3 gives a category, not a number, and lives under `moderation/`. Its value decisions cannot be derived by either method. Five of 24 structures were chosen so that the description fits on a page, after the change was seen. Do not pool its 14 decisions with the rest without weighting.
6. Case 4 sits in a commit that is mostly error handling. The fire README partly states D1.
7. The decisions were listed by one agent who knew the changes. A second person should check the lists before scoring. Pooled counts are dominated by case 3.
8. The clone holds the later code. Describers, writers and reviewers should get exported files at the old revision, not the clone. Commit titles alone give away cases 2, 4 and 5. `SELECTION.md` and `sealed/` must be kept from them.
9. All five commits come from one team in four weeks, by three authors. Cases 4 and 5 share an author and a theme (zero against missing).

## Checks

`sealed/check/check.py` runs the old and new functions on every example, with output in `output.txt`. GeoPandas and rasterio are not installed, so cases 1 and 2 use small stand-ins for the overlay and the raster read.
