# The indicators of a watershed and a village: what is covered

For revision `d5cdc25d` of CoRE Stack. Paths are below `stats_generator/` unless said; `mws` is `mws_indicators.py`.

## Two rules

[rule_1.md](rule_1.md) has the figures of a watershed from its own lines, [rule_2.md](rule_2.md) those over villages, features or the whole tehsil. Each is meant for one proof. They share the rule for missing values, which stands in both in the same words. Reading and writing the marks (259) is in rule 1 only.

| No. | Entry | Lines | In the rule | Where the definition comes from |
|---|---|---|---|---|
| 259 | missing-value-sentinels | `mws:156-178`, `village_indicators.py:432-439` | 1, section 2 | ours; the code has several |
| 273 | cropping-degradation-area | `mws:938-971`, `dpr/gen_tehsil_report.py:1999-2046`, `2998-3039` | 1, section 3 | data dictionary for the area; the limit of 30 ha only in the code |
| 274 | tree-cover-change-indicators | `mws:1006-1038` | 1, section 4 | only the code |
| 276 | class-code-lookup | `mws:1174-1200`, `1551-1564`, `utils.py:1756-1765`, `2442-2461`, `kyl_legends.py` | 1, section 5 | tables in the code. The names of drainage and texture are those of the soil layer |
| 279 | mean-landcover-percent | `mws:1378-1452` | 1, section 6 | only the code |
| 280 | upstream-count-and-fire | `mws:1597-1616`, `1700-1714`, `utils.py:702-743` | 1, section 7 | data dictionary |
| 281 | low-nutrient-area | `mws:1716-1784` | 1, section 8 | only the code; no source for the limits |
| 284 | mean-tree-cover-area | `utils.py:803-823`, `1888-1934` | 1, section 9 | only the code |
| 286 | stream-length-total | `utils.py:1130-1159` | 1, section 10 | only the code. The data dictionary calls it a list and not a sum |
| 290 | cropping-intensity-sheet | `utils.py:3052-3060` | 1, section 11 | code and its test, `tests.py:14` |
| 291 | drought-label-counts | `utils.py:3101-3107` | 1, section 12 | data dictionary |
| 275 | village-to-mws-distance-score | `mws:1061-1127`, `1684-1698` | 2, section 3 | only the code |
| 277 | presence-flags | `mws:1204-1261`, `1342-1375`, `dpr/gen_tehsil_report.py:1170-1178`, `2322-2361` | 2, section 4 | data dictionary |
| 278 | relief-and-relative-elevation | `mws:1303-1339`, `dpr/gen_mws_report.py:3459-3471` | 2, section 5 | data dictionary |
| 293 | village-gp-assignment | `utils.py:3401-3492` | 2, section 6 | the comment of the function |

## What is proved already

- **Missing values.** [native/indicators](../../../native/indicators/README.md) has the same `M`, and means that leave missing years out. It gives no reason and has no lines, so it does not tell "no layer" from "no line" or "blank".
- **291.** [`drought_weeks.ml`](../../../native/library/uses/drought_weeks.ml) proves the count of one digit in a text. It is an example of the library without a rule or reviews, and an empty text gives 0 there. Section 12 differs for the empty list and counts the other labels. The weeks of classes 2 and 3 are inside [native/indicators](../../../native/indicators/README.md).
- **273, 274, 284.** The areas of change are inputs here. How they are made is in [native/change](../../../native/change/README.md) and [native/trees](../../../native/trees/README.md).
- **290.** The area that was ever cropped is an input. [native/crops](../../../native/crops/README.md) and [native/class_areas](../../../native/class_areas/README.md) make it from maps.
- **275, 293.** [native/villages](../../../native/villages/README.md) joins villages and watersheds by area. It has neither distances nor gram panchayats.

No entry of the group was left out because it is proved.

## Left out

| Part | Why |
|---|---|
| How the workbook is written and read, names of sheets and columns | files. The rule starts from layers with lines |
| Text identifiers such as `12_177343` to the numbers 1 to `W` | a list that the caller has |
| Area of the watersheds with mines (`gen_tehsil_report.py:2337`) | a sum of areas; the code sums the wrong column ([#453](https://github.com/fplaunchpad/core-stack-backend/issues/453)) |
| The report's intensity of 0, 0.5 or 1 for low yield | half of each of the two parts of the flag |
| The first site of 277 in the tehsil report, any sheet by name | the same flag |
| Names of villages and gram panchayats (293) | copied from the line of the source |
| Fire power, soil pH, the medians of the nutrients | copied, no calculation |

## Comparison

- [runs/rule.py](runs/rule.py) has both rules in exact Python. [runs/examples.py](runs/examples.py) checks it against the answers in the rules, which were worked out by hand: 76 checks, no difference. This tests the examples and proves nothing. The refusals are not in this program.
- [runs/compare.py](runs/compare.py) runs CoRE Stack's own functions on 400 made-up watersheds without missing values, for 273, 278 to 281, 284, 286 and 291. With the arguments of the code, all but one figure agree to the last decimal that the code writes. The one is the share of shrubs, which the code rounds twice: 34 differ, by up to 0.08 percentage points, in small watersheds.
- 274, 275, 276, 277, 290 and 293 were run on single cases only, in [runs/code_runs.py](runs/code_runs.py) and [runs/code_villages.py](runs/code_villages.py).
- All runs need a folder for their files as argument, and `native/build/pipelines/B-scout/harness.py`, which has the stand-ins for Django and is not in git.
- Real layers that are here, all of Chintamani, in `native/build/pipelines`: `B/crop_intensity...` (290, and the cropped share of 279), `B/drought...` (291), `C/panchayat_boundaries...` (our villages of 293). Not here: soil health, heights, change of land cover, facilities, livestock, connectivity, drainage, mines, and the table of villages and gram panchayats for India.
