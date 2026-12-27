# Pipeline B: what looks wrong in CoRE Stack

Revision `d5cdc25d`. The runs use the project's own functions on the published layers for Chintamani, with stand-ins for Django and the settings (`native/build/pipelines/B-scout/`). "New" means that we found it neither in `reference/findings/findings.csv` nor in the issues of our fork. Nothing was posted.

## New

**1. NDVI trends are tested as if the dates were independent.** `stats_generator/utils.py:863`, new. The test runs on all 209 dates, two weeks apart. The correlation of a value with the one before is between 0.32 and 0.62 in all 228 series. The test assumes none, and finds too many trends. Watersheds that are *increasing*, of 114:

| | Crops | Trees |
|---|---|---|
| As the code does | 110 | 112 |
| Yearly means, 8 values | 17 | 14 |
| Correction of Hamed and Rao, same library | 83 | 83 |
| Correction of Yue and Wang, same library | 113 | 113 |
| Seasonal test, same library | 113 | 113 |

*Tried to refute.* The seasons are not the cause, as the seasonal test gives the same picture. The NDVI is higher in the later years: the mean over all watersheds is 0.29 to 0.32 for crops in the first three years and 0.35 to 0.42 in the next five. So there may well be a rise. The two corrections do not agree: one leaves 83 increasing, the other finds more than the code does. This is a question about the method, not an error in the code. Eight yearly means also miss real trends.

**2. A missing year lowers the average rain and runoff.** `stats_generator/mws_indicators.py:318-324` and `857-862`. New as a finding, the catalogue has it as a question. The year is left out of the sum and counted in the divisor. With rain and runoff of 2021-22 removed from `3_3360`, `avg_precipitation` falls from 796.89 to 633.58 mm. The mean of the seven years left is 724.09. `kharif_annual_rainfall_ratio` rises from 0.57 to 0.72. The API describes the mean "over the available years", and `mean_annual_delta_g_mm` is calculated that way (`1654`).

*Tried to refute.* A year that all watersheds lack has no column, and then the mean is right. It takes one watershed with a gap that others do not have. The published layer for Chintamani has no gap, and we checked no other. Issue 401 is about the averages in the report, and issues 74 and 587 are about zeros in the sheets.

**3. One missing onset removes the drought category.** `utils.py:3111` with `mws_indicators.py:725` and `783`, new. If the property `monsoon_onset_2021` is absent, the sheet has the text "0", and `pd.to_datetime("0")` fails. The drought weeks are read in the same `try`, so `monsoon_onset_day_range` and also `drought_category` become -9999. The run on `3_3360` gives -9999 for both, before 22 and 0.

*Tried to refute.* A null onset is an empty cell and is skipped: the range is then 21 and the category stays 0. Only an absent property does this. No feature in Chintamani lacks it, so we have not seen it in real data.

**4. The kharif share can compare different years.** `mws_indicators.py:456-488`, new, near issue 74. The numerator has the years of the seasonal sheet, the denominator those of the annual sheet. The published 14-day layer goes to June 2026, the annual one to June 2025. If the stored end year of the 14-day layer is 2025, the numerator is a mean of nine years and the denominator of eight. The share for `3_3360` is then 0.62 and not 0.57, and the mean over the 114 watersheds 0.62 and not 0.57.

*Tried to refute.* With an end year of 2024 the years are the same. We do not know which is stored.

**5. One missing year removes the trend of groundwater.** `mws_indicators.py:680-691`, new, small. `dropna()` drops the row of the watershed and not the year. With one `G` null, `trend_g` is -9999, while `trend_annual_rainfall` is tested on the other seven years. No data in Chintamani does this.

**6. NDVI layers have six other watersheds.** Published data, new. `2_30796`, `2_33388`, `2_33826`, `3_5157`, `3_5816` and `3_7839` are in the other three layers and not in the crop and tree NDVI. `2_31090`, `3_3881`, `3_5597`, `3_7455`, `3_7697` and `3_8046` are only in NDVI. The six have no `tree_trend` or `crop_trend`. The layers may come from two versions of the watershed boundaries. We did not look at the shapes.

## Correction to one of our own issues

**7. Issue 593 says that the onset range is right in Chintamani. In the layer that we have, it is a day off in 12 of 114 watersheds.** For `2_28284` the earliest onset is 30 May 2024 and the latest 16 June 2017. That is 17 days, and the project's code gives 16 (`mws_indicators.py:725`). 2024 is a leap year. The layer may have changed since the issue was written, which we did not check.

## Known, seen again

| Fault | Line | Issue | Here |
|---|---|---|---|
| Last three years left out of the trend of cropping intensity | `mws_indicators.py:363` | 16, PR 41 | The report uses all nine, and the two disagree in two watersheds: `2_29834` is increasing over nine years only, `3_4188` over six only |
| Missing cropping data is 0 | `utils.py:3037`, `mws_indicators.py:343` | 17, 587 | With 2021 null in `3_3360`: mean intensity 1.14 instead of 1.33, and the slope changes its sign |
| A year without labels is a year without drought | `utils.py:3102` | 39 | category unchanged at 0 |
| `G` is the change of the year and not a total | published layer | 42 | true in all 912 cases. With a total, 45 watersheds are decreasing and 1 increasing, instead of none |
| "No trend" is told as a worsening | `gen_mws_report.py:3082` | 50 | `3_3360`: "No trend", and "the rate of extraction of groundwater has increased" |
| No NDVI is told as "No trend" | `utils.py:858` | 587 | read |
| 5 weeks, or more than 5 | `gen_multi_mws_report.py:1103` | 218 | read |
| Onset range of the report runs backwards | `gen_mws_report.py:189` | 403 | [06-16, 06-02] for `3_3360` |
| Average rain of the report counts a year without rain data | `gen_mws_report.py:3125` | 401 | 708.35 mm for `3_3360` |

## Looked at and not a fault

- **`max_drought_weeks` adds the maxima of two different years** (`mws_indicators.py:743`). In 12 of 114 watersheds no year had as many weeks. `3_6403` gets 8, with 4 moderate weeks in 2018 and 4 severe ones in 2023. The API describes exactly this sum, so it is what was intended. The name suggests something else.
- **The normal approximation for eight or nine years.** Without ties it gives the same answers as the exact distribution. With ties it is slightly stricter ([rule.md](rule.md), 3b).
- **-1 for an unknown label and for decreasing** (`mws_indicators.py:326`). The library returns only the three labels, so the fallback is never used.
- **Rounding to two decimals before the test.** It makes ties in 40 of 114 series of cropping intensity. No label changes.
- **The report names the smallest and the largest intensity as "from" and "to"** (`gen_mws_report.py:2096`). For `2_29834` it says "increased from 0.87 to 1.42". The last year has 1.38. The wording is loose, and the figures are from the data.
