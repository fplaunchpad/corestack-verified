# SEALED: seasonal_report_figures

Commit `8504cccc3eb4691dd911ce8ddc34186e26a4478c`, 28 November 2026, 12:10 IST, "skip unpopulated trailing zero columns in MWS report get_latest_col_val". Before: `d390d15f`.
File: `dpr/gen_mws_report.py`.

## Calculation
For each figure in the seasonal table, take the value of one micro-watershed in the latest yearly column whose name starts with a given prefix. Cropped area by season adds up such values.

## Decisions settled by the change
| | Decision | Evidence | Old code | Strength |
|---|---|---|---|---|
| D1 | The latest year is the most recent year that has data, however far back, not the most recent column | Title, comment "Skip unpopulated trailing year columns", loop | Always the last column | strong |
| D2 | A year that is zero or blank for every micro-watershed has no data. It is not a real zero | Comment "all-zero/NaN across the entire sheet" | Zero shown as the value | strong |
| D3 | Whether a year has data is decided over the whole tehsil. A zero for one micro-watershed in a year with data is a real zero | Comment "preserving genuine 0.0 values for an individual MWS in a populated year" | No such test | strong |
| D4 | If no year has data, the last column is used, so the figure is 0 | `selected_col = cols[0]` as the default | Same result | weak, may be only a safe default |

Not changed: a blank for one micro-watershed in the chosen year is shown as 0, without going back. The year is chosen for each figure separately, so one table can mix years. The report does not show the year.

## Example (ran, `check/output.txt`)
Rabi runoff in mm for 2022-23, 2023-24 and 2024-25.

| | 2022-23 | 2023-24 | 2024-25 | Old | New |
|---|---|---|---|---|---|
| 1_1 | 30 | 40 | 0 | 0 | 40 |
| 1_2 | 10 | 0 | 0 | 0 | 0 |
| 1_3 | 7 | blank | blank | 0 | 0 |

The function ran unchanged in both versions.

## The description must not give away
* That the last column can be empty or unfinished.
* That zero can stand for no data.
* That columns of different figures can end in different years.
