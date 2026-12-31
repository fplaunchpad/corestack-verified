# Drought indices of a watershed

From daily rain and satellite images to the inputs of `../drought`: rain and normal rain of 25 weeks, and VCI, MAI and the side of SPI for 22 windows. The rule in words is `rule.md`.

`season_of` (`indices_season.ml`) takes the records of one watershed and season and gives a `Drought_spec.season`.

## What is proved

By Vox, for every input within the limits below:

- **An answer for every good input.** `season_of` is total. It refuses exactly when `good` is false: years, number and size of the images, places of pixels and cells, range of the other numbers. Otherwise it gives a season.
- **Equal to the definition.** Each number is the one that `indices_spec.ml` defines from the images, in whole numbers and exact fractions.
- **VCI is the exact mean, rounded down.** The program adds the conditions as fractions, so a mean of exactly 40% is 4000.
- **What the season holds** (`season_has`). Place k of `rain` and of `normal` is week 19 + k, each in its own array. Onset, sown area and usual area are those of the input.
- **Levels** (`vci_level_of`, `mai_level_of`, `spi_side_of`). The level that `../drought` gives to a VCI is that of the exact mean, and to an MAI that of the exact quotient, in every window. It finds SPI under -1.5 exactly for the verdict `Low`.
- **Laws** (`indices_laws.ml`). A window has 28 days and the composites hold each once. No condition when the lowest and highest value are equal. The highest year has condition 1 and the lowest 0. Nothing is cut off when cloudy years count. ET of at most PET gives at most 100%. Rounding can change a dry week only when twice the rain is within 1 micrometre of the normal. The SPI verdict holds for every G within the bounds.
- **SPI** (`spi_is_supported`, from `../gamma`). Nothing about the gamma distribution is given. The program works out bounds of G for each window from the same record, with a certificate. The law says for every window what its verdict rests on: bounds that a valid certificate for the rain of the past years supports, and the inequality that makes H lie under or over N(-1.5) with them. A window is open only when it has rain and these bounds leave room on both sides.

By Lean, over the real numbers (`lean/`):

- `Spi.lean`: the definition of SPI with the gamma and normal distributions of Mathlib, and H cut to 0.000001 and 0.999999. Every total has exactly one SPI. It is under -1.5 exactly when H < N(-1.5), and 0.066807201 < N(-1.5) < 0.066807202. The two comparisons of the program are right when the bounds of G are. That a valid certificate gives right bounds is proved in `../gamma/lean/Answer.lean`, so that together "low" means SPI < -1.5, and "not low" means that it is not. The gap that the shape divides by is above 0 exactly when the wet years are not all alike. The unit of rain does not matter, so sums over pixels do as well as means.
- `Weeks.lean`: the formula for the first day of a week is the calendar of `spec/Envspec/Weeks.lean`.

[lean/Said.txt](lean/Said.txt) has what the theorems and the translated definitions say as Lean has read them, without notations and with the full names. It was read beside the files that it comes from, and `lean/check.py` refuses any other text.

The definitions in Lean and in Vox are joined by reading. No program checks that they say the same.

## What is given and not proved

- **That every window with rain is decided.** The contract allows "open". `real.py` stops when one of the 22,572 real windows is open, or has another side than by the G of scipy, which is used for nothing else.
- **That a gamma distribution is right for rain.** It is part of the definition.
- **Raw data.** MOD09A1 surface reflectance, MOD16A2GF evapotranspiration (the output of a NASA model) and CHIRPS rain begin outside.
- **Index and clear state of an image.** `index_of` and `is_clear` are proved, but our files hold what Earth Engine made of the bands. They have run only on made-up numbers.
- **Onset, sown area and usual sown area** pass through.

Trusted: Vox with Z3, Lean, the OCaml compiler and its big numbers, and `run.ml`, which reads the files.

## What the contracts do not say

- That `crop` and `cells` belong to the same watershed, that images are in the order of time, or that a year is the year it claims to be.
- Whether rounding can change "scanty", at most 40% of the normal rain in four weeks. In the real data no window is within 14 micrometres of the limit.
- What drought should do with an SPI that is open. It happens when the past years are almost alike (a shape over about 50,000), or very uneven (a shape under about 0.34) with a window near the limit. It is given as -2,000,000, which `../drought` reads as missing. This does not occur in the real data.
- How long it takes. VCI is first bounded by adding each pixel in billionths. Only when the two bounds give different hundredths of a percent are the exact fractions added, and these get longer with the number of pixels. A window takes about a millisecond for G, and up to a second when the past years are almost alike or differ by a factor of 1,000.

Limits: years 1900 to 2100, 100,000 pixels, rain of a day up to 2,000,000 micrometres.

## What is tested

`breaks.py` plants mistakes one at a time:

| Where | Mistakes | Found by |
|---|---|---|
| In the proved code alone, and in `../gamma` as used here | 54 | Vox, all |
| In definition and code together | 62 | 25 by the laws, 37 by the tests |
| In `run.ml` | 7 | `test.py`, all |
| In what Lean reads, with proofs that fit: a notation behind `//-`, a name of its own in the place of a real one, a statement that says less, a condition that nothing meets, an axiom | 5 | `lean/check.py`, all: the first four by the comparison with `lean/Said.txt`, the axiom by its name |

- `edges.ml`: 121 known answers worked out by hand, with each limit from both sides. The limits, cirrus and equal wet years with a dry one are found by nothing else.
- `test.py`: `second.py`, written from `rule.md` in exact fractions, on 600 random records with 87 refusals, and the classes too. No difference.
- `real.py` and `compare.py`: Chintamani, 114 watersheds, 2017 to 2025. `compare.py` stops with 1 when a figure is not the one below.

| Real data, 22,572 windows | |
|---|---|
| MAI against `build/inputs` | within the rounding |
| Rain and normal | within 1 micrometre from weekly totals, 3 from days |
| VCI | within the rounding, but for watershed 40, with one index over 1 (issue 212): up to 2.04 points, no level differs |
| Levels of VCI that rounding to the nearest changed in `build/inputs` | 5 |
| VCI against CoRE Stack's functions | up to 0.34 points, 2.06 in watershed 40. 32 levels differ, none of them there |
| MAI against CoRE Stack's functions | up to 0.035 points, 5 levels differ: they round the sums of each pixel |
| SPI under -1.5 | 423 windows, the same as CoRE Stack's functions give for the mean rain |
| The same with the mean of the SPI of the cells | 418, 5 windows differ |
| Published classes | 21,595 of 21,619 weeks |

The 24 other weeks come from two choices of CoRE Stack. With the mean SPI of the cells 21,615 agree, and with VCI in whole percent for each pixel as well all 21,619.

## Cloudy years make drought look worse

CHOICE `cloudy_years` matters most. A year without a clear image gives the highest value of its cloudy ones, for the range too.

| Without them | Changed | Less severe | More severe |
|---|---|---|---|
| Level of VCI, 22,572 windows | 5,962 | 5,775 | 187 |
| Class, 25,650 weeks | 408 | 404 | 4 |

The two indices go opposite ways:

- **NDVI**: clouds lower the minimum in 47% of cases (pixel, window and season). That raises the condition and hides drought.
- **NDWI**: clouds look wet. They raise the maximum in 65% of cases. That lowers the condition.

VCI takes the lower of the two, which is NDWI in 72% of cases. So the second effect wins. This is one block with much cloud in the monsoon. Which of the two results is closer to the state of the crops is not known from these data.

## Run

    ./build.sh                                   # proofs and programs, 5 s
    ../build/indices/edges                       # 2 s
    ../../.tools/venv/bin/python test.py 600     # 6 s
    ../../.tools/venv/bin/python breaks.py       # `code` 15 s, `both` 95 s, `run` 20 s, `said` 2 min after lean/check.py keep
    ../../.tools/venv/bin/python real.py         # 60 s on a busy machine; also with `weekly` and with `clear`, for compare.py
    ../../.tools/venv/bin/python compare.py      # 15 s
    python3 lean/check.py                        # 35 s

`lean/check.py` unpacks 3.3 GB of Mathlib from `~/.cache/mathlib` to `../build/indices/mathlib` and removes it at the end. With `keep` it stays.

The 1,026 seasons take 40 to 55 s on a busy machine, most of it for G, with reading 111 MB. With made-up pixels that all differ, a season with 1,000 cropland pixels takes 0.2 s, one with 10,000 takes 1.6 s and one with 100,000 takes 21 s, with reading 737 MB. A mean that lies exactly on a hundredth of a percent still needs the exact sum, which is slow for that many pixels. A watershed of Chintamani has about 46 pixels.

## Data that is missing

- Daily rain of the whole year. We have 7 May to 31 August. The other weeks have their total on the first day, which gives the same sums and cannot show a mistake in the days.
- Bands 1, 2 and 6 and the state word of MOD09A1, to start from reflectance.
