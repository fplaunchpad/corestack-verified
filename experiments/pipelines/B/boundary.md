# Pipeline B: what is covered, and what it is compared with

For revision `d5cdc25d` of CoRE Stack. The rule is in [rule.md](rule.md).

## Covered

| Catalogue entry | Lines | Step of the rule | Left out |
|---|---|---|---|
| mann-kendall-trend-code | `stats_generator/mws_indicators.py:315-326`, `360-377`, `676-707`, `utils.py:846-883`, `dpr/gen_mws_report.py:2083`, `3078` | 3b, 2, 8 | the trend of water areas (`mws_indicators.py:634`, `gen_mws_report.py:2619`) and of the number of water bodies: the same tool on other lists. The tehsil report and the report for several watersheds |
| sens-slope | `mws_indicators.py:366-374`, `utils.py:863-866` | 3c, 2, 8 | slopes of water areas (`655-674`), and the slope of `G`, which is calculated and not used |
| mean-annual-precipitation | `mws_indicators.py:315-326` | 1, 2 | |
| mean-cropping-intensity | `mws_indicators.py:340-357`, `gen_mws_report.py:2085` | 1 | the limit of 1.5 for a sentence in the report |
| mean-crop-class-percent | `mws_indicators.py:380-442` | 4 | |
| kharif-to-annual-rainfall-ratio | `mws_indicators.py:456-488` | 3 | |
| monsoon-onset-range | `mws_indicators.py:721-741`, `gen_mws_report.py:155-192` | 7 | the choice of the good rainfall years in the report |
| drought-year-rule | `mws_indicators.py:759-786`, `gen_mws_report.py:3101-3112` | 5 | the lists of drought years, and comparisons of figures between them and the others |
| max-drought-weeks | `mws_indicators.py:743-757`, `788-803` | 5 | |
| dry-spell-mean-and-max | `mws_indicators.py:809-844` | 6 | the sentence of the report that lists them |
| mean-runoff-and-deltag | `mws_indicators.py:857-862`, `1650-1659` | 1 | |
| ndvi-trend-summary | `utils.py:846-883` | 8 | `gen_mws_report.py:2968`, which asks for a sheet that the workbook does not have (issue 928) |

Water areas belong to pipeline A. The two tools in 3b and 3c would serve them unchanged.

## Taken as given

| Step | Why |
|---|---|
| Rain, runoff and storage of a year | the first pipeline |
| Rain of kharif | a sum of the published 14-day periods. How a period that crosses 1 July is divided is open (issue 70) |
| Cropped areas, farmland, cropping intensity | the first pipeline and the change of land cover have the areas. In the published layer the intensity is (one + 2 × two + 3 × three) / farmland in all 1,026 cases, to within 0.00005 |
| Drought class of a week, dry spells, onset | the first pipeline |
| NDVI | satellite images in Earth Engine |
| 5% on both sides is 1.959963984540054 | a value of the normal distribution. The rule takes its square as an argument |
| That this test suits the question | the values are assumed to be independent. That is a judgement, see `level` and `by` |

## Data

In `native/build/pipelines/B/`, for 114 watersheds each. Every feature has every property, and no value is null except in the rainfall deviations, which are not used here. **So the published data tests no missing value. These have to be made up.**

| File | Gives |
|---|---|
| `mws_layers.deltaG_well_depth_...json` | rain, runoff, storage, `G`, 2017-18 to 2024-25, 8 years, as text inside each property |
| `crop_intensity....json` | areas and intensity, 2017 to 2025, 9 years. Farmland is `total_cropable_area_ever_hydroyear_2017_2025` |
| `drought....json` | labels, `dryspell_length`, `monsoon_onset`, 2017 to 2025, 9 years |
| `ndvi_timeseries....crop.json`, `..._tree.json` | 209 dates from 2017-07-01 to 2025-06-21: 27 in the first year and 26 in each of the others |
| `native/build/inputs/published_fortnight.bin` | rain in 234 periods, for `kharif` |

- **The number of years differs.** Rain has 8 and cropping 9. With `n` = 9 the last year of rain is missing.
- **Six watersheds have no NDVI**: `2_30796`, `2_33388`, `2_33826`, `3_5157`, `3_5816`, `3_7839`. The two NDVI layers have six others in their place.
- `native/build/inputs/rain_day.bin` is another rain product and does not give the published rain.

## The project's own code, run here

All of it runs. pymannkendall 1.4.3, pandas, scipy and openpyxl are in `.tools/venv`. The version is not pinned in `installation/environment.yml`, so the server may have another one.

`native/build/pipelines/B-scout/` (git-ignored) has the runs:

| File | What it does |
|---|---|
| `harness.py` | makes the workbook with the project's functions from the published layers, and calls `generate_mws_data_for_kyl_filters` and the functions of the watershed report, with stand-ins for Django, settings and the request for the drought years |
| `run1.py`, `run2.py`, `run3.py` | the indicators for Chintamani, made-up gaps, other tests for NDVI, and the whole-number test against the library |
| `critical.py` | the exact distributions, and what the rounding of the limit can change |
| `rule.py`, `examples2.py` | the rule in exact Python, the examples in rule.md, and the differences from the project |

The author of the second program should not open `rule.py`.

What came out:

- The whole-number test agrees with the library on 60,000 random series of 2 to 12 values with ties, and on the 228 published NDVI series, as given and rounded to millionths. The random test counts fewer than five values as no trend, as the library does.
- With the arguments of the code, the labels, the drought figures and the dry spells agree for all 114 watersheds. Two differ on purpose or by a known fault: `onset_range` in 12 (leap year), and `drought_weeks` in 12 if `peak` = 1.
- Largest differences, from the rounding of the workbook: 0.003 mm for rain, 0.0038 for runoff, 0.0035 for storage, 0.0031 for the mean intensity, 0.0059 for its slope, 0.001 percentage points for the crops. None for the kharif share, over the same eight years. NDVI slopes differ from the library's by up to 0.00000003, since the values are rounded to millionths.

Not run: the server, Earth Engine, the tehsil report and the report for several watersheds. We do not know the years that the server has stored for each layer, and `fetch_drought_layer_years` and the kharif share depend on them.
