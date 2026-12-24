# SEALED: groundwater_block_figures

Commit `ddb1cc507dced22ca3a59fa7008d55a218cbe671`, 23 December 2026, 15:26 IST, "add more cols and update unit". Before: `acd58a75`.
Files: `computing/misc/soge_vector_local_compute.py`, `stats_generator/utils.py`.

## Calculation
For each year, every micro-watershed is overlaid on the groundwater assessment units. It takes all its figures from the one unit with the largest overlap. The workbook merges the years on the micro-watershed id.

## Decisions settled by the change
| | Decision | Evidence | Old code | Strength |
|---|---|---|---|---|
| D1 | The six volumes (irrigation, domestic and industrial, and total extraction, recharge, natural discharge, availability) are in hectare-metres, not billion cubic metres | Title "update unit". Six columns renamed from `_in_bcm` to `_in_ham` in `build_soge_df`, values passed through unchanged | Same values labelled `_in_bcm`, 100,000 times too large if the label is believed | strong |
| D2 | A micro-watershed that meets no assessment unit has missing numeric figures, not a number | The block that filled `-9999` in ten columns is commented out | `-9999` in every numeric figure, which entered the sheet as a value | strong for behaviour, no stated reason |
| D3 | The result names the assessment unit (state, district, block, tehsil) that the figures came from | The four columns are restored in `target_cols` and no longer dropped. The sheet gains state, district and block | Dropped the names, so the source unit could not be seen | medium |
| D4 | The size (`st_area`, `st_length`) of the assessment unit is reported beside the area of the micro-watershed | New column mapping and sheet columns | Not reported | medium, the units of these two are not stated |
| D5 | With several years merged, the unit's names and size appear once, taken from the earliest year | The columns are dropped from every later year in `create_excel_for_soge` | Not applicable | weak, may be only a way to avoid duplicate columns |

Not changed: largest overlap wins, no area weighting, class "No Data" and overlap 0 when no unit is met, rounding to 2 decimals.

## Example (ran, `check/output.txt`)
Micro-watershed 1_1 lies in unit A (total extraction 4100), 1_2 mostly in unit B (7380), 1_3 in none.
* Old: `total_extraction_in_bcm_2024` = 4100, 7380, -9999. Mean 493.67.
* New: `total_extraction_in_ham_2024` = 4100, 7380, blank. Mean 5740.

4100 ha-m is 0.041 BCM. The overlay was replaced by a stand-in with given overlap areas. The rest is the real code.

## The description must not give away
* That the unit label is doubtful or that hectare-metres are possible. State the unit as the old code gives it.
* That -9999 is a problem. It may be stated as a plain fact, as the old code does it.
* That the source unit is lost, or that its names or size could be reported.
