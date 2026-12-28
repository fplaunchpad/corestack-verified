# Indicators with trends: a second program, the library, and the project's code

CoRE Stack turns the yearly figures of a watershed into means, trends with a slope, shares and drought figures. `second.py` is the rule in [`experiments/pipelines/B/rule.md`](../../experiments/pipelines/B/rule.md) in whole numbers of any size, written from its words before anything else about the pipeline was opened. 27 December 2026; project code at d5cdc25d. Everything here is a test, not a proof.

## Results

| `second.py` against | Result |
|---|---|
| The worked examples of the rule | 33 checks, all equal |
| pymannkendall 1.4.3, 60,000 random series of 2 to 100 values, 36,995 with ties and 14,996 with gaps | same trend, and the same slope after rounding |
| pymannkendall, 1,710 series of the published layers (yearly figures, running totals, NDVI by date and by year) | the same |
| pymannkendall on the 228 NDVI series as published, not rounded to millionths | same trend |
| The project's indicators and report, on the published layers, 114 watersheds | every trend equal, figures within the rounding of the workbook. `monsoon_onset_day_range` is a day off in 12 |
| The same with years taken out at random, 228 watersheds | many differ, all as stated below |
| `cases.py`: a third calculation with fractions, 6,031 inputs | no difference, for three seeds. 67 branches, each reached |
| 121 refusals of 38 kinds, each with a neighbour that is just allowed | each refused for its own reason, each neighbour accepted |
| The input files against the raw layers, 171,230 numbers | none wrong |
| 58 planted mistakes | each caught |

For fewer than five values the rule gives a missing trend and the library "no trend". That is a CHOICE of the rule and is counted apart.

**Figures in the rule.** For Chintamani these came out as `rule.md` and `faults.md` say: NDVI increasing in 110 (crops) and 112 (trees) watersheds from all dates, 17 and 14 from yearly means; groundwater without a trend in all 114, or 45 decreasing and 1 increasing from the running total; 2 other trends of cropping with `drop` = 0; 12 watersheds with fewer weeks of drought with `peak` = 1, by up to 5; two equal years of cropping intensity in 40 after the workbook.

**Largest differences on complete data**, all from the rounding of the workbook to two decimals: rain 0.003 mm, runoff 0.0038, storage 0.0035, cropping intensity 0.0031, its slope 0.0059 a year, land shares 0.001 percentage points, kharif share 0.00005. `published.py` works out how far each figure may be off and allows no more.

## What the project does with missing years

The published layers have no gaps, so these are made up. `as_code` in `published.py` states the handling, and the project's figures then agree. Most of this is [#980](https://github.com/fplaunchpad/core-stack-backend/issues/980).

| Figure | The project | The rule |
|---|---|---|
| Mean of rain and runoff | the year counts in the divisor | left out |
| Kharif share | sum of kharif over sum of rain, each over the years that it has | the same years for both |
| Cropping intensity, its trend and slope, land shares | the year is 0 | left out, and the slope keeps the distance |
| Trend of groundwater | -9999 after one gap. The report leaves the year out | left out |
| Drought | a year without labels is a year without drought | not known |
| Mean dry spell | the year is 0 | left out |
| Longest dry spell | a null is left out, an absent property is 0 | left out |
| Onset | a null is left out. An absent property gives -9999 for the range and for the drought category | left out |
| Slope of NDVI | the gap is closed | the slope keeps the distance |
| Trend of fewer than five values | no trend | missing |

**One year of rain is also too few.** #980 says that no file is written for the tehsil if a watershed has no rain in any year. The same happens if it has one year: with one value, `original_test` divides by n(n - 1) / 2 = 0 (`mws_indicators.py:325`, outside any `try` of its own). With two years the file is written.

**Later seasons.** If the seasonal sheet goes to 2025-26 and the annual one to 2024-25, the kharif share of `2_28284` is 0.61 and not 0.56, as item 4 of `faults.md` describes for another watershed.

## What this cannot show

- `second.py`, the third calculation in `cases.py` and `as_code` have one author and one reading of the rule. If the reading is wrong, all three are. Only the trend and the slope have a check by a program that someone else wrote for the same purpose, and the project's code for the arguments that it uses. Nothing outside checks `level` = 1, `sure`, `peak` = 1, `least` above 1, `dates` or the refusals.
- The rule itself was fitted to the project's code. Agreement shows that the words describe the code, not that the method is right.
- `G` equals `DeltaG` in the published layer, so the data does not show which of the two is tested.
- The gaps are made up. We have not seen how a real gap looks in a layer.
- Not run: the server, Earth Engine, the other reports. The years stored for each layer are not known. Django, the settings, `computing` and `utilities` have stand-ins.
- The library on the server may have another version.

## Where the words left room

- **An onset in a file.** The rule says month and day. The files have 100 × month + day, as in the results.
- **The ninth year.** `n` is 9 and the last year of rain, runoff and storage is missing. The 14-day layer has the kharif rain of that year, so it is given. The rule leaves it out, since its rain is missing.
- **Watersheds in only one kind of layer.** The rule is silent. Six have no NDVI, so `k` = 0. Six have only NDVI and get everything else as missing, so there are 120 watersheds.
- **`least` above `n`** is allowed and gives missing results.
- **An argument that is `M`** is outside its range and refused.
- **Order of the refusals.** The rule gives none. If two things are wrong, the reason is the first in the order of the code.

For a program with 63-bit integers: `1,000,000 × s` in step 4 can reach 10^22, and does not fit. The products of the trend test reach 2 × 10^18 for 260 dates and fit.

## Files and running

| | |
|---|---|
| `second.py` | the rule, its examples, and the text format of inputs and results |
| `inputs.py`, `check_inputs.py` | make the inputs of Chintamani, and check them with other code |
| `cases.py` | random inputs, limits and refusals. Also writes them with their results, for another program |
| `published.py` | the library, the project's functions and the published layers |
| `against_proof.py` | compares `second.py` with the proved program of [native/indicators](../../native/indicators/README.md): 9,693 inputs agree in every result |
| `breaks.py` | the planted mistakes |

```
P=.tools/venv/bin/python; L=native/build/pipelines/B; N=native/build/inputs; D=native/build/indicators-data
$P -B reference/indicators/second.py
$P -B reference/indicators/inputs.py $L $N/published_fortnight.bin $D
$P -B reference/indicators/check_inputs.py $L $N/raw/dgf.json $D
$P -B reference/indicators/cases.py 6000 1 $D
$P -B reference/indicators/published.py .tools/core-stack-backend $L $N/raw/dgf.json $D
$P -B reference/indicators/breaks.py .tools/core-stack-backend $L $N/published_fortnight.bin $N/raw/dgf.json $D
```

`published.py` takes about a minute. `breaks.py` takes about four; with `second.py`, `inputs.py` or `published.py` as a last word it tries the mistakes in that file only.
