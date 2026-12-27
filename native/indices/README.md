# Drought indices of a watershed

From daily rain and satellite images to the inputs of `../drought`: rain and normal rain of 25 weeks, and VCI, MAI and the side of SPI for 22 windows. The rule in words is `rule.md`.

`season_of` (`indices_season.ml`) takes the records of one watershed and season and gives a `Drought_spec.season`.

## What is proved

By Vox, for every input within the limits below:

- **Equal to the definition.** Each number is the one that `indices_spec.ml` defines from the images. The definitions are in whole numbers and exact fractions, and share no code with the program.
- **Refusal.** The input is refused exactly when `good` is false: years, number and size of the images, places of pixels and cells, bounds of G, range of the other numbers.
- **Order, units and missing values of the handover** (`indices_handover.ml`). Place k of each array is week or window 19 + k.
- **Levels** (`vci_level_of`, `mai_level_of`, `spi_side_of`). The level that `../drought` gives to a VCI is that of the exact mean, and to an MAI that of the exact quotient. It finds SPI under -1.5 exactly for the verdict `Low`. For VCI this needs the flag "sure", see below.
- **Laws** (`indices_laws.ml`). A window has 28 days and the composites hold each once. No condition when the lowest and highest value are equal. The highest year has condition 1 and the lowest 0. Nothing is cut off when cloudy years count. ET of at most PET gives at most 100%. Rounding can change a dry week only when twice the rain is within 1 micrometre of the normal. The SPI verdict holds for every G within the bounds.

By Lean, over the real numbers (`lean/`):

- `Spi.lean`: the definition of SPI with the gamma and normal distributions of Mathlib. SPI < -1.5 exactly when H < N(-1.5), and 0.066807201 < N(-1.5) < 0.066807202. The two comparisons of the program are right when the bounds of G are. The shape exists exactly when the wet years are not all alike. The unit of rain does not matter, so sums over pixels do as well as means. Cutting H as CoRE Stack does changes no comparison.
- `Weeks.lean`: the formula for the first day of a week is the calendar of `spec/Envspec/Weeks.lean`.

The definitions in Lean and in Vox are joined by reading. No program checks that they say the same.

## What is given and not proved

- **Bounds of G.** The gamma distribution comes from scipy, with 0.00000001 added on each side. In the real data all 22,572 windows need it. The closest H is 0.000088 from the limit, so an error of scipy would have to be thousands of times larger than the margin to matter.
- **That a gamma distribution is right for rain.** It is part of the definition.
- **Raw data.** MOD09A1 surface reflectance, MOD16A2GF evapotranspiration (the output of a NASA model) and CHIRPS rain begin outside.
- **Index and clear state of an image.** `index_of` and `is_clear` are proved, but our files hold what Earth Engine made of the bands. They have run only on made-up numbers.
- **Onset, sown area and usual sown area** pass through.

Trusted: Vox with Z3, Lean, the OCaml compiler, and `run.ml`, which reads the files.

## What the contracts do not say

- That `crop` and `cells` belong to the same watershed, that images are in the order of time, or that a year is the year it claims to be.
- That the copy of a list to an array works. `Copy_failed` is a possible result for good input. It is checked when the program runs, and has not occurred. `season_of` is not declared total for the same reason.
- Which of two numbers the VCI is when it is not "sure": the mean is then within 10^-9 of a whole number of hundredths of a percent, or on it. The VCI is the number given or one more. This occurs for simple fractions such as 1/3 and 2/3, and not in the real data.
- Whether rounding can change "scanty". There is no law for it. In the real data no window is within 14 micrometres of the limit.
- What drought should do with an SPI that the bounds leave open. It is given as missing, and marked. This does not occur in the real data.

Limits: years 1900 to 2100, 100,000 pixels, rain of a day up to 2,000,000 micrometres.

## What is tested

Each test can fail: `breaks.py` plants 24 mistakes in the code alone, and Vox rejects all. It plants 21 in definition and code together. The proofs reject 6 and the tests find 15. "Bands exchanged" and "mixed cloud is clear" are found only by the known answers.

- `edges.ml`: 99 known answers worked out by hand.
- `test.py`: `second.py`, written from `rule.md` in exact fractions, on 600 random records with 87 refusals. No difference.
- `real.py` and `compare.py`: Chintamani, 114 watersheds, 2017 to 2025.

| Real data | |
|---|---|
| MAI against `build/inputs` | within the rounding everywhere |
| Rain and normal | within 1 micrometre from weekly totals, 3 from days |
| VCI | within the rounding, but for watershed 40 with one index over 1 (issue 212) |
| VCI against CoRE Stack's functions | up to 2.06 percentage points, 32 levels of 22,572 |
| SPI under -1.5 | 423 windows, the same as CoRE Stack's functions give for the mean rain |
| the same with the mean of the SPI of the cells | 418, 5 windows differ |
| Published classes | 21,595 of 21,619 weeks |

The 24 other weeks come from two choices of CoRE Stack. With the mean SPI of the cells 21,615 agree, and with VCI in whole percent for each pixel as well all 21,619.

CHOICE `cloudy_years` matters most. Without cloudy years in the range the VCI level changes in 5,962 of 22,572 windows, and the class in 408 of 25,650 weeks.

## Run

    ./build.sh                                   # proofs and programs, 7 s
    ../build/indices/edges
    ../../.tools/venv/bin/python test.py 600     # 6 s
    ../../.tools/venv/bin/python breaks.py       # 3.5 minutes; `code` or `both` for one part
    ../../.tools/venv/bin/python real.py         # 20 s; also with `weekly` and with `clear`, for compare.py
    ../../.tools/venv/bin/python compare.py      # 9 s
    python3 lean/check.py                        # 35 s, unpacks 3.3 GB of Mathlib from ~/.cache/mathlib

The 1,026 seasons take about 9 s, with reading 111 MB.

## Data that is missing

- Daily rain of the whole year. We have 7 May to 31 August. The other weeks have their total on the first day, which gives the same sums and cannot show a mistake in the days.
- Bands 1, 2 and 6 and the state word of MOD09A1, to start from reflectance.
