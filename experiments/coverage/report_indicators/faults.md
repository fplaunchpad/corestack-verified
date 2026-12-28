# The indicators of a watershed and a village: what looks wrong in CoRE Stack

Revision `d5cdc25d`. "New" means found neither in `reference/findings/findings.csv` nor in the issues of our fork on 28 December 2026, searched by words. Paths are below `stats_generator/` unless said. All runs are of the project's own functions on made-up input, in [runs/code_runs.py](runs/code_runs.py) and [runs/code_villages.py](runs/code_villages.py). None was seen in published data, as the layers are not here. Reported so far: 1 ([#1015](https://github.com/fplaunchpad/core-stack-backend/issues/1015)), and 2 and 3 ([#1014](https://github.com/fplaunchpad/core-stack-backend/issues/1014), with a fix in #1017).

## New

**12. The cropped share is that of land cropped in any year** ([#1022](https://github.com/fplaunchpad/core-stack-backend/issues/1022)). `mws_indicators.py:1437-1454` divides the area ever cropped by that of the watershed, and the public API calls it the share that is cropped. Found by a reviewer of the proof, and worked out again from the published layer of Chintamani: 76.4% of the tehsil, 55.7% in the mean year, 61.9% if each watershed had its best year.

**1. A watershed without an aquifer is alluvial.** `utils.py:1762-1765` writes `Alluvium` for every class but `Hard-Rock`. The local aquifer layer has the class `No Data` where no aquifer is mapped (`computing/misc/aquifer_vector_local.py:123`).

```
class in the layer   No Data    blank      absent
in the workbook      Alluvium   Alluvium   Alluvium
in the filters       1, alluvial
```

The report chooses its text on groundwater by this class (`dpr/gen_mws_report.py:3836`). *Tried to refute.* The Earth Engine layer has `Hard-Rock` for such a watershed, so it is wrong there in another way. #383 and #400 are about how the class is chosen, not about this.

**2. One watershed without trees makes the filter file invalid.** `utils.py:1928-1934` divides by the mean tree cover without a check. With tree cover 0 0 0 and 5 ha of degradation the workbook has `inf`, and the JSON file has

```
"reduction_canopy_density_height": Infinity
```

This is not JSON. `JSON.parse` in a browser stops at it, so the filters of the whole tehsil are lost. *Tried to refute.* Without degradation the result is 0 / 0, which becomes -9999, so it needs a watershed with canopy loss and no trees in 2017 to 2019. The two come from different maps. The public API replaces `inf` when it reads the file (`public_api/views.py:876`), the download does not.

**3. A blank year of tree cover counts as 0 ha.** `utils.py:813-814` and `1903-1904`: `(row[i] or 0)`, and the sum is divided by 3 whatever is there.

```
trees 2017, 2018, 2019   mean given   right   loss of 5 ha given   right
30, blank, 90            40           60      12.5 %               8.33 %
30, 60, no column        30           45      16.67 %              11.11 %
```

*Tried to refute.* A missing column is logged as a warning, and the result is written all the same.

**4. The tehsil report finds mines in every watershed when the layer is missing.** `dpr/gen_tehsil_report.py:2322-2333` takes every line of the sheet. With `compute=local` a missing layer gives one blank line for each watershed. With two of them `get_mining_presence_data` marks both watersheds, and gives an area and no sector. *Tried to refute.* #76 says that mining is not affected, which holds for `mws_indicators.py`, where blank lines are dropped. This is best a comment there. The blank lines were made by hand, and `_write_blank_sheets` was read and not run.

**5. A village without a number can bring in gram panchayats from anywhere.** `utils.py:3425-3445` matches our villages with the table of India by number, also when both have none or both have 0. One outline without a number, and a line without a number in GP 77:

```
ours: 101 Asha, no number        added: Lost (GP 77), Other (GP 77)
```

*Tried to refute.* In the published layer of Chintamani 68 of 443 outlines have the number 0. Whether the table has a line with 0 or a blank we do not know, as we do not have it. If not, these outlines only come out as `Unknown`. The sheet also has the GP as `9.0` and not `9`, and sorts it as text.

**6. One watershed without a list of stream lengths stops the sheet of the tehsil.** `utils.py:1149` reads the text of the list without a check. An absent property raises `SyntaxError`, a null `ValueError`. Then no watershed has a drainage density. *Tried to refute.* `drainage_density_local_compute.py:74` skips a watershed with an area of 0 and leaves a null, so it can happen. It should be rare.

## Small, or needs an answer first

**7. A headwater can lose its count.** An empty text for the watersheds upstream becomes `unknown` in the workbook (`utils.py:1550`), and the count is then -9999 and not 0 (`mws_indicators.py:1608`). With `[]` it is 0. We do not know which of the two the layer has.

**8. Two marks in one table.** A blank distance to a school is -9999 in the village filters, and any other blank distance is -1 (`village_indicators.py:53`: the first one skips `safe_val`).

**9. A blank part lowers the area where cropping got worse.** 1, blank, 3, 4, 5 ha gives 13. #587 has the case that all are blank, which gives 0.

**10. The three distances to a bank** are taken as the farthest of the known ones (`mws_indicators.py:1069-1077`). A village with 1 km to an agent and no other distance has 1 km, one with 1, 2 and 3 km has 3 km. #311 asks about the choice of the village, not about this.

**11. A tehsil with a mean height of exactly 0 m** has relative heights of 0 throughout (`mws_indicators.py:1318`): 3 m and -3 m give 0 and 0. Hardly ever.

## Known, and seen again

| Issue | What |
|---|---|
| [#39](https://github.com/fplaunchpad/core-stack-backend/issues/39) | a season without labels has 0 weeks in every class |
| [#76](https://github.com/fplaunchpad/core-stack-backend/issues/76) | blank lines give conflicts, canals, rivers, factories, green credit |
| [#435](https://github.com/fplaunchpad/core-stack-backend/issues/435) | -9999 for missing |
| [#445](https://github.com/fplaunchpad/core-stack-backend/issues/445) | no layer of fires or mines gives 0 |
| [#581](https://github.com/fplaunchpad/core-stack-backend/issues/581) | `Sand` has no code |
| [#587](https://github.com/fplaunchpad/core-stack-backend/issues/587) | a watershed that is not in the sheet of heights is at 0 m |
| [#589](https://github.com/fplaunchpad/core-stack-backend/issues/589) | cropped area 0 when the layer ends in another year |

[#138](https://github.com/fplaunchpad/core-stack-backend/issues/138), [#226](https://github.com/fplaunchpad/core-stack-backend/issues/226), [#311](https://github.com/fplaunchpad/core-stack-backend/issues/311), [#453](https://github.com/fplaunchpad/core-stack-backend/issues/453) and [#763](https://github.com/fplaunchpad/core-stack-backend/issues/763) concern these figures too and were not run.

## Looked wrong, and is not

- *Self help groups are lost when the sheet has a village without a number.* The numbers are then read as 101.0 and do not match. But the writer drops such villages first (`utils.py:1044-1049`).
- *-1 in a label counts as a mild week* (`utils.py:3103`). True in a run, but the published labels of Chintamani have only 0 to 3.
- *A blank number of fires is 0.* The team's test asks for it.
