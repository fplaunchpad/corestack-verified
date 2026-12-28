# Land cover of the years: what looks wrong in CoRE Stack

At `d5cdc25d`. "New" means found neither in `reference/findings/findings.csv` nor in the issues of our fork by a search on 28 December 2026. The upstream issues were not searched. The runs use the project's own functions with a stand-in for Earth Engine. Paths are below `computing/lulc/`.

## New

**1. After two new years at once, a tehsil keeps the provisional map of version 4.** ([#1001](https://github.com/fplaunchpad/core-stack-backend/issues/1001)) `clip_lulc.py:139-143`. The last year of version 4 is provisional and changes when the next year is added. The task makes the last year of a tehsil again only if at most two years are to be made. With three it skips every year that exists. Trees with one odd year in 2022 ([runs/extend.py](runs/extend.py)):

```
raw                                2017-2024   6 6 6 6 6 7 6 6
asked up to 2022, 2023, 2024       India 6 6 6 6 6 6 6 6    tehsil 6 6 6 6 6 6 6 6
asked up to 2022, then 2024        India 6 6 6 6 6 6 6 6    tehsil 6 6 6 6 6 7 6 6
```

*Tried to refute.* With one new year it works, and the comment says that a short window may replace the latest year. A later request makes only the last years, so 2022 stays wrong. It needs a tehsil that skipped a year, and an India map that was finished in between. The local task (`clip_lulc_local.py`) cuts all years each time and is not affected.

**2. Adding a year to version 3 of a river basin leaves the year before uncorrected.** `river_basin_lulc/lulc_v3_river_basin_using_v2.py:446`. The last year of a run has no year after it, so it is not corrected. The next run corrects it, but exports only maps that do not exist yet. Shrubs in 2022 between crops, stored after a run to 2022 and one to 2023:

```
raw                     8 8 8 8 8 12 8
stored                  8 8 8 8 8 12 8
one run over all years  8 8 8 8 8 10 8
```

16,104 of 279,936 histories of seven years are stored otherwise than one run gives them: 15,085 in the year before the new one, and up to 1,405 in others. *Tried to refute.* Not writing maps again may be meant to keep published years. Then the year before has to be an exception, as in version 4. Nothing in this code reads the maps of this task, so the effect is small. The tehsil task has no such test. There an export to a name that exists would fail ([#307](https://github.com/fplaunchpad/core-stack-backend/issues/307)), and this was not run.

**3. Version 4 shows a cleared forest as forest if one of the years is doubtful.** ([#1002](https://github.com/fplaunchpad/core-stack-backend/issues/1002)) A question. `v4/temporal_correction/rules.py:155-179`, with the tie at `177-179`. Trees until 2018, then barren, trees, barren, barren:

```
              2017 ... 2022      with 2023 barren too
raw           6 6 7 6 7 7        6 6 7 6 7 7 7
version 4     6 6 6 6 6 6        6 6 6 6 6 7 7
version 3     6 6 7 7 7 7        6 6 7 7 7 7 7
```

*Tried to refute.* The rule is documented in the code: majority of six years, ties to the earlier kind. It does what it says. But two equal years at the end say more than two at the start, and the change is dated 2022 and not 2019. It takes exactly this form: 28 pairs of kinds. How often it happens needs the raw maps.

**4. Version 4 corrects two odd years in 2018 to 2021, and leaves them later.** A question. `rules.py:241-291` against `419-433`. 6 6 7 12 6 6 becomes forest. The same in 2022 and 2023 stays 7 12. The docstring names the two methods, and not that they differ in this. 5,218 of 117,649 histories differ between the two methods. *Tried to refute.* The yearly run sees only three years, so it cannot find a pair, by design. It matters for a trend across 2021 and 2022.

**5. One year without data in the image stops version 3 for the pixel in all years.** `lulc_v3_river_basin_using_v2.py:116`, `237`: the number of odd years is a sum over the years, and has no data if one year has none. Crops with shrubs in 2020, crop class 9, first year without data against 0:

```
no data 8 8 12 8 8 8   ->  no data 8 8 12 8 8 8
0       8 8 12 8 8 8   ->  8       8 8  9 8 8 8
```

Rests on what Earth Engine does with no data in a sum, from its documentation. It needs a pixel without any Dynamic World image in a year. Small.

## Known, with more evidence

- **[#919](https://github.com/fplaunchpad/core-stack-backend/issues/919), point 3, happens in published maps.** 23,421 pixels of Chintamani (0.16%) keep a single year that the table allows: 19,129 in 2018 and 4,292 in 2021. In 2019, 2020 and 2022 to 2024 there is none. These are the two places where the rule can leave one. The most frequent is shrubs in plantation in 2018, 9,675 pixels. A second round would change 42,318 pixels (0.29%).
- The code comment at `rules.py:245` says that the rule misses pairs which the correction of single years makes. That is so in 940 of 262,144 histories.
- [#65](https://github.com/fplaunchpad/core-stack-backend/issues/65), [#68](https://github.com/fplaunchpad/core-stack-backend/issues/68), [#184](https://github.com/fplaunchpad/core-stack-backend/issues/184), and [#919](https://github.com/fplaunchpad/core-stack-backend/issues/919) point 1: seen again in the runs.
- [#916](https://github.com/fplaunchpad/core-stack-backend/issues/916) could also name `utils/lulc_v2.py`, `utils/lulc_v3_using_v2_river_basin.py` and `misc.py:73`. Nothing calls them.

## Refuted

- *The two kinds of correction in version 4 disturb each other.* They would in 212 histories, and `rules.py:267` excludes exactly these.
- *A run of two before the single year gives another result.* The same in all 212 cases.
- *A missing year is filled or made in version 4.* Never, in 262,144 histories.
- *A crop without a crop class becomes no data.* It becomes 8.
- *A new year changes final years of version 4.* No, only a six-year run that is started again (#184).
- *A deforestation for good is removed.* Never in version 4 if there is one change, proof in [rule.md](rule.md).
- *Pass 2 of version 3 does nothing.* It changes 6 of 279,936 histories.
- *The end year is one too many through the comparison of dates as text.* Known and refuted before: `end_year` is the first year of the last crop year.
