# Whole chains, 1: figures from tables. The rule in words

For `dpr` of CoRE Stack at revision `800ff992`. Draft of 30 December 2026. Each section takes the inputs of one entry of the catalogue and gives its final figures. The steps are proved already, one by one. What is asked for here is one program for each section in which every hand-over between the steps is inside the proof. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* says what CoRE Stack does. [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong. Chains that start from shapes are in [rule_2.md](rule_2.md), and nothing of it is needed here.

| Section | Entry | Final figures | Definition |
|---|---|---|---|
| 2 | 299 | use of the plains and slopes of a tehsil | only the code |
| 3 | 317 | area with a drought pattern, and the share of the cropped land in drought in each year | only the code |
| 4 | 320, and the second place of 317 | share of the cropped land in watersheds that are good for fish, score and flag | only the code |
| 5 | 324 | classes of irrigation and works, and the score of a village | only the code |
| 6 | 322 | distance to each group of services, class of schools | only the code |
| 7 | 326 | structures and households of each settlement | only the code |
| 8 | 319 | villages of the marked watersheds, from the data of villages or works | only the code |

The order is that of the work we expect, the least first. Each section is one question and can be proved alone, with sections 1 and 9. If this is too much for one proof, sections 2 to 4 are one part and sections 5 to 8 the other.

## 1. Numbers, cells and steps

**T1** is the rule [report_texts/rule_1.md](../report_texts/rule_1.md) and **T2** is [report_texts/rule_2.md](../report_texts/rule_2.md). A step that names a section of them is that section, unchanged but for two things. Its input can be an exact fraction, and it can be outside the range that the section gives to an input. A step refuses nothing.

**Exact numbers are handed on.** Each input is a whole number, a text or a mark. A figure goes from one step to the next as an exact fraction. It is rounded once, when it is given out, by R of T1 section 1: a half goes up. All comparisons use the exact numbers.

> **CHOICE, exact numbers between the steps**, in all sections. *Code*: floating point, on sheets that are rounded to two decimals.

**Cells** are those of T1 section 2: a value and a reason, 1 no layer, 2 no line, 3 differ, 4 blank, 5 no answer. `M` is a mark and no number. A figure of a step that is missing is a missing cell of the next step, with its reason. A figure names its cells in the order that is given, and the first missing one gives the reason. `gaps` = `strict` or `skip` is that of T1 section 2 and holds in every step that names it. A step that says `strict` is so with both.

**k and the other numbers of what is known** are given also when their figure is `M`, but for the two numbers of the mean spell in section 3. The k of a mean is that of T1 section 15: the values whose number and weight are known, those of weight 0 too, among those that are looked at.

**The order of the cells** of a mean over watersheds is watershed by watershed, and in each the number before the area. A range is that of the input as it is given, also for a cell that has no effect on the answer and before `absent` is applied. A sum of shares above 1,000,000 is not refused.

**A test** of a cell x, such as "x is at least 2", is 1 or 0, and `M` with the reason of x when x is missing.

**No line.** The argument `absent` = `zero` or `missing` says what a cell with reason 2 is. With `zero` it is read as the known number 0 before the first step. Cells with other reasons stay.

**Units.** Areas are cm², 1 ha is 100,000,000, from 0 to 10^14. Shares are ten-thousandths of a percent, 1,000,000 is all, as an input from 0 to 1,000,000. `W` is the number of watersheds or villages, 1 to 100,000, and `Y` that of years, 1 to 100. The years carry no number and stand in their order.

## 2. Use of the land on slopes and plains (entry 299)

**Arguments.** `gaps`; `absent`; `single` = `kharif` or `both`; `over` = `parts` or `whole`.

**Input.** For each of `W` watersheds its area, its share of plains and its share of slopes, which are parts of the whole watershed, and 14 shares. The 14 are parts of the plains and slopes of the watershed together. Valleys, ridges and hill slopes are in neither. The 14 are: on the slopes shrubs, barren land, trees, one crop in kharif, one crop outside kharif, two crops, three crops, and then the same seven on the plains.

**Steps.**

1. `absent` is applied to the 14 shares, not to the area and the shares of plains and slopes. The *weight* of a watershed is, with `parts`, its area times the sum of its shares of plains and of slopes. When one of the three is missing the weight is, with the reason of the first in the order area, plains, slopes. With `whole` the weight is the area, and the other two have no effect.
2. The farmland of a watershed on its slopes is the `total` (T1 section 15, `strict`) of its four crops there. That on its plains is the `total` (`strict`) of one crop in kharif, two and three with `single` = `kharif`, and of all four in their order with `both`.
3. For each of shrubs, barren land, trees and farmland, on the slopes and then on the plains, the `mean` (T1 section 15, `gaps`) over the watersheds, x the share and y the weight.

**Answer.** The eight means, in shares. Then for each the number k of watersheds that it uses, and for each watershed its two numbers of farmland.

*Code*, `dpr/gen_mws_report.py:1148-1316`: adds share times area over the lines of the sheet for slopes, and divides by the area of all lines of the sheet `terrain`. A watershed without a line in the first so counts as 0. That is `zero`. One blank makes the figure `nan`. A blank area in `terrain` is left out of the divisor alone. The area of a line is that of the whole watershed, but the layer makes its shares of the pixels of plains and slopes alone (`computing/lulc_X_terrain/lulc_on_slope_cluster_local.py:131-152`, and see [#90](https://github.com/fplaunchpad/core-stack-backend/issues/90)). So the code gets too much: 100 ha with 10 ha of plains and 10 ha of slopes that are all trees have the share 50%, and count as 50 ha of trees. That is `whole`. The layer of the terrain has the two shares, as `plain_area` and `slopy_area` in percent. The layer for slopes has lines only for the watersheds of two of the kinds of terrain, 0 and 3 (`:325`), and that for plains for those of three, 0, 1 and 3 (`lulc_on_plain_cluster_local.py:327`). No page shows the figures: `dpr/api.py` hands them over, and no template names them.

The catalogue also names `dpr/gen_multi_mws_report.py:205-280`. It divides by the area of the lines in the sheet of the slopes, or of the plains, which is `missing`, and takes all four crops on the plains. Nothing calls it.

> **CHOICE, `absent`.** *Code*: `zero`. But a watershed without a line can have slopes: in Chintamani 5 of 114 have one, with 19 percent of all slopes. So its share is not known, and is not 0. With `missing` and `skip` the figure is the mean over the watersheds that have a line. We recommend `missing`, with k beside it.
>
> **CHOICE, `over`.** *Code*: `whole`. We recommend `parts`: only then is a mean the share of all plains and slopes.
>
> **CHOICE, `single`.** *Code*: `kharif` on the plains and all four crops on the slopes ([#88](https://github.com/fplaunchpad/core-stack-backend/issues/88)). We recommend `both`.

**Examples.** Watershed 1 has the area 1 and the shares 100,000 20,000 400,000 100,000 50,000 30,000 0 and 50,000 0 10,000 200,000 40,000 100,000 0. Watershed 2 has the area 3, no line for the slopes, and 90,000 4,000 30,000 400,000 80,000 60,000 20,000. `skip`, `zero`, `kharif` and `whole`, unless said. The shares of plains and slopes are 0 where none are given.

| | Input | Answer |
|---|---|---|
| 2.1 | as above | 25,000 5,000 100,000 45,000 and 80,000 3,000 25,000 435,000, each k = 2. Farmland 180,000 and 300,000; 0 and 480,000 |
| 2.2 | `both` | the last is 505,000 |
| 2.3 | `missing` | slopes 100,000 20,000 400,000 180,000, each k = 1. The farmland of 2 on slopes is `M`, no line. With `strict` all four are `M`, no line, and the plains as in 2.1 |
| 2.4 | barren land on the slopes of 1, and two crops on its plains, blank | barren land on slopes 0, k = 1. The farmland of 1 on plains is `M`, blank, also with `skip`, and the mean is 480,000, k = 1. The others as in 2.1 |
| 2.5 | area of 1 blank | 0 0 0 0 and 90,000 4,000 30,000 480,000. With `strict` all eight `M`, blank |
| 2.6 | one watershed with three crops of 100,049 each on its slopes | farmland 300,147. If each crop is rounded to two decimals of a percent first, as in the sheets, it is 300,000 |
| 2.7 | two watersheds of the same area, shrubs 1 and 2 | 1.5, given as 2 |
| 2.8 | one watershed with the area 0 | all eight `M`, no answer |
| 2.9 | two watersheds of 100 ha. 1: plains 100,000, slopes 100,000, trees on slopes 500,000. 2: plains 600,000, slopes 200,000. All other shares 0 | trees on slopes 250,000. With `parts` 100,000: 10 ha of 100. Each k = 2 |
| 2.10 | 2.9 with `parts`, and the share of slopes of 1 blank | all eight 0, k = 1. With `strict` all eight `M`, blank. With `whole` as in 2.9 |
| 2.11 | 2.9 with `parts`, and no plains and no slopes in 1 | trees on slopes 0, k = 2 |
| 2.12 | one watershed with `parts` and no plains and no slopes | all eight `M`, no answer |

## 3. Drought pattern and drought in each year (entry 317)

**Arguments.** `gaps`; `unknown` = `open` or `fails`; `weeks`, 0 to 100; `edge` and `later`, each `at_least` or `above`; `often`, 0 to 100; `spell`, 0 to 10^14; `among` = `one` or `all`. In the code `skip`, `fails`, 5, `at_least`, `above`, 2, 2 and `one`.

**Input.** For each of `W` watersheds its cropped area, and for each of `Y` years the weeks of moderate drought, those of severe drought, each 0 to 100, and the length of the dry spells, 0 to 10^14 in the unit of `spell`.

**Steps.**

1. The *weeks* of a year are the `total` (T1 section 15, `strict`) of moderate and severe.
2. A year *counts* when its weeks are at least `weeks`, or above it with `edge` = `above`: a test. The *count* of a watershed is the `total` (`gaps`) of these tests over the years.
3. The *mean spell* is the `mean` (T1 section 15, `gaps`) of the dry spells over the years, exact.
4. *Frequent*: the count is at least `often`. *Long*: the mean spell is at least `spell`. Both are tests.
5. *Both* is 1 when frequent and long are 1, and 0 when one of them is 0, also beside a missing one. Else it is `M` with the first missing reason, frequent before long; with `fails` it is 0.
6. *One* is 1 when frequent or long is 1, also beside a missing one, and 0 when both are 0. Else it is `M` with the first missing reason; with `fails` it is 0. Steps 5 and 6 are T1 section 12: a pattern with two conditions, and a condition of the kind `any`.
7. The *matched area* is the `total`, and the *matched share* the `mean` (T1 section 15, `gaps`) over all watersheds, with x = both and y = the area.
8. For each year, the watersheds are those with one ≠ 0 when `among` = `one`, and all with `all`. In their order each gives x = `M` with the reason of one when one is missing and `among` = `one`, and else the test whether the weeks of the year are at least `weeks`, or above it with `later` = `above`; y is the area. The *share in drought* is the `mean` (`gaps`).

**Answer.** The matched area in cm²; the matched share; the share in drought for each year. All shares are R(1,000,000 · mean). Then for each year its k; for each watershed both, one, the count with the number of years with known weeks, and the mean spell as two numbers: the sum of the known spells and the number of years in which they are known, not in lowest terms, so 6 and 3 for a mean of 2. Both are `M` with the reason when the mean is missing.

*Code*, `dpr/gen_tehsil_report.py:1534-1735`: takes the area from one sheet and the weeks from another. For the years it reads the first line of a watershed, and for the matched area it adds all lines. It gives the matched area and the total, and no share. The area is that of the land cropped in any year, so each share here is one of that land. The sheet has 0 weeks and a spell of 0 where a watershed has no labels ([#39](https://github.com/fplaunchpad/core-stack-backend/issues/39)): give such a year as missing. The count and the mean leave out blank years, the matched area leaves out blank areas. A year without any watershed gives 0.0. The shares have four decimals.

> **CHOICE, `later`.** *Code*: at least 5 weeks for the count, more than 5 for the share of a year ([#218](https://github.com/fplaunchpad/core-stack-backend/issues/218)). We recommend `at_least` for both. In Chintamani the share of 2024 is 90.4% with `at_least` and 0% with `above`.
>
> **CHOICE, `among`.** *Code*: `one`. The watersheds are taken because of their droughts, so the share says little about the tehsil. We recommend `all`.
>
> **CHOICE, nothing to look at.** *Code*: 0.0, as if there was no drought. Here the year has no answer.
>
> **CHOICE, `unknown`.** *Code*: `fails`. A watershed without data then shows no pattern.

**Examples.** Three years, moderate, severe, spell. 1: (3, 2, 2), (5, 0, 2), (0, 0, 2). 2: (6, 0, 1), (6, 0, 1), (0, 0, 3). 3: (0, 0, 4), (0, 0, 2), (6, 0, 0). 4: three times (0, 0, 0). Areas 1, 2, 3, 4. `skip`, `fails`, 5, `at_least` twice, 2, 2, `one`, unless said.

| | Input | Matched area; share; share in drought by year |
|---|---|---|
| 3.1 | as above. Counts 2 2 1 0, mean spells 2, 5/3, 2, 0 | 1; 100,000; 500,000 500,000 500,000. Both 1 0 0 0, one 1 1 1 0 |
| 3.2 | `later` = `above` | the years are 333,333 333,333 500,000. With `edge` = `above` the matched area and share are 0 |
| 3.3 | `all` | the years are 300,000 each |
| 3.4 | severe of 2 in year 1 blank: its count is 1 of 2 known years | one of 2 is 0. 1; 100,000; 250,000 250,000 750,000. With `strict` and `open`: both of 2 is 0, as its spells are too short, one is `M`, blank, so 1; 100,000; three times `M`, blank |
| 3.5 | area of 1 blank | 0; 0; 400,000 400,000 600,000. With `strict` all `M`, blank |
| 3.6 | the spells of 1 blank | both 0, one 1; matched area 0. With `open` both is `M`, blank, and area and share are still 0, over the other three; the years as in 3.1 |
| 3.7 | one watershed, weeks 5 5 0 0 0 0, spells 2 2 2 2 2 1 | mean spell 11/6, so matched area 0. If the mean were rounded to 2 first, the whole area would match |
| 3.8 | one watershed without drought, one year | 0; 0; `M`, no answer. With `all` the year is 0 |
| 3.9 | area 0, twice (9, 0, 2) | 0; `M`, no answer; `M`, no answer twice |

## 4. Good for fish (entry 320, and the second place of 317)

**Arguments.** `gaps`; `unknown` = `open` or `fails`; `crit`, 0 to 10^9; the limit c / d, d from 1 to 1,000 and c from 0 to d; `dry` = `out` or `zero`. In the code 384,145,882, 30 / 100 and `out`.

**Input.** For each of `W` watersheds its cropped area, and for each of `Y` years its water surface in rabi, in zaid and in the whole year, three areas.

**Steps.**

1. The *mean share of rabi* is `ratios` (T1 section 15, `gaps`) over the years, x the surface in rabi and y the whole. It is exact and not rounded to millionths. With `dry` = `zero` a year whose two cells are known and whose whole is 0 enters as x = 0, y = 1, so as a share of 0. The *mean share of zaid* is the same with zaid.
2. The *trend* is `trend` (T1 section 15, `gaps`, `crit`) of the whole surfaces over the years.
3. T2 section 7 with these three. Three tests in this order: rabi is above c / d, zaid is above c / d, the trend is not -1. The *score* is 34, 33 and 33 for those that are 1. With `open` it is `M` with the first missing reason when one is missing. With `fails` a missing one adds nothing. The *flag* is 1 when the score is 100, 0 when it is another number, and `M` with the score.
4. The *good area* is the `total`, and the *good share* the `mean` (T1 section 15, `gaps`) over the watersheds, with x the flag and y the area.

**Answer.** The good share, R(1,000,000 · mean); the good area; for each watershed score and flag. Then k of step 4, and for each watershed the two mean shares and the trend.

*Code*, `dpr/gen_tehsil_report.py:2697-2880`: `skip`, `fails` for the shares. The area is that of the land cropped in any year. A watershed without a trend, for want of years, passes the third test. The percent has two decimals. It also adds up the water of the good watersheds in the latest year. The entries do not name these sums, and they are not here. The seasons of the good watersheds belong to entry 306. The sheet has 0 for the water of a year that the layer does not have (`stats_generator/utils.py:2767-2784`), so "no data" looks like "no water". With `zero` such a year counts as a share of 0, and it enters the trend as 0. Give it as missing.

> **CHOICE, `dry`.** *Code*: `out`, so a watershed that is dry in eight of nine years can have the full score ([#1028](https://github.com/fplaunchpad/core-stack-backend/issues/1028)). We recommend `zero`.
>
> **CHOICE, few years.** *Code*: below five known years the water never falls. Here the trend has no answer then, and neither has the flag with `open`. With `fails` it is 0, where the code can give 1.
>
> **CHOICE, `unknown`.** We recommend `open`, with k beside the share.

**Examples.** Five years, `skip`, `open`, `out` and 30 / 100, unless said. A: rabi 31, zaid 31, whole 100 each year. B: 30, 31, 100. C: whole 100 80 60 40 20, half of it in rabi and 4/10 in zaid.

| | Input | Good share; good area; scores; flags |
|---|---|---|
| 4.1 | A, B, C with areas 1, 1, 2 | 250,000; 1; 100 66 67; 1 0 0. Exactly 30 percent is not above |
| 4.2 | one watershed with water only in the third year, 5 5 5 | score 100, flag 1. With `zero` the shares are 200,000 and the score 33 |
| 4.3 | A with rabi of one year blank | 100, 1. With `strict` all four `M`, blank |
| 4.4 | A with one whole blank, area 1, and A, area 3 | the first has no trend: `M`, no answer. 1,000,000; 3. With `fails` 750,000; 3; 67 100; 0 1 |
| 4.5 | A with a blank area, B with area 3 | 0; 0; 100 66; 1 0 |
| 4.6 | rabi and zaid 3,000,001 and whole 10,000,000 each year | flag 1, share 1,000,000. If the mean were rounded to 300,000 before the limit, the flag would be 0 |
| 4.7 | no line in any year | all `M`, no line. With `fails` score 0, flag 0 |
| 4.8 | all surfaces 0 | score `M`, no answer. With `zero` 33 |

## 5. Irrigation and works of a village (entry 324)

**Arguments.** `gaps`; `absent`; `low`, `high`, `top` for irrigation and again for works, as in T2 section 8. The limits are from 0 to 10^9. In the code 330,000, 660,000, `out` and 100, 300, `in`.

**Input.** For each of `W` villages: the name of its class of irrigation, a text or `M`; the index of irrigation and that of organic farming, in millionths, 0 to 1,000,000; and `F` numbers of works, one for each kind and year, `F` from 1 to 1,000, each 0 to 1,000,000.

**Steps.**

1. Class and score of irrigation: T2 section 8 with `either`, the name and the index. When there is no name and the index is missing, class and score are `M` with the reason of the index, which can be another than blank.
2. The *works* are the `total` (T1 section 15, `gaps`) of the `F` numbers, after `absent` was applied to them.
3. Class and score of the works: T2 section 8 with `number`. A missing total gives `M` with its own reason, which can be another than blank.
4. The *score of the village* is the `mean` (T1 section 15, `strict`) of two values of weight 1: the index of organic farming, and 10,000 times the score of step 3.

**Answer.** For each village its score in millionths, R; class and score of irrigation; class and score of works; the works, and how many of the `F` numbers are known after `absent` was applied, so with `zero` those without a line are known.

*Code*, `dpr/gen_village_report.py:1895-1927` and `2251-2310`, for the maps `2672-2682` and `2741-2785`: the first line of the village for the text, the last for the map. Without a line there are 0 works. A blank number makes the total `nan` and the class red.

> **CHOICE, `absent`.** *Code*: `zero`. The sheet has a line for every village, so no line means that the village is not known there. We recommend `missing`.
>
> **CHOICE, a mean of one.** With one of the two missing the score is missing. *Code*: `nan` without a value for organic farming, or 0 when it is a text. A blank number of works makes the class red, which counts as 0.33: works 400 and a blank with 500,000 for organic farming give 0.415.

**Examples.** `skip` and `zero`, unless said.

| | Name, index, organic farming; works | Answer |
|---|---|---|
| 5.1 | none, 330,000, 1,000,000; 50, 50 | score 830,000; irrigation 2, 66; works 100: 2, 66 |
| 5.2 | none, 329,999, 0; 150, 149. Then 660,000; 150, 150. Then 660,001; 150, 151 | irrigation 3, 2, 1; works 2, 1, 1; scores 330,000, 500,000, 500,000. 99 works are 3 |
| 5.3 | `HIGH`, 0, 500,000; no line twice | irrigation 1, 100; works 0: 3, 33; score 415,000. With `missing` works, class and score are `M`, no line |
| 5.4 | `Good`, 900,000, blank; 400, blank | irrigation `M`, reason 6; works 400: 1, 100, one known number; score `M`, blank. With `strict` and an index of 0 in place of the blank one: works and score `M`, blank |
| 5.5 | none, blank, 335,000; 0 | irrigation `M`, blank; score 332,500. If 335,000 were rounded to 0.34 first, it would be 335,000 |
| 5.6 | none, 0, 333,333; 0 | 331,666.5, given as 331,667 |

## 6. Distance to services, and the class of the schools (entry 322)

**Arguments.** `far` and `near`, each `strict` or `skip`; `le` and `lh`, distances. In the code 2,000,000 and 8,000,000 mm.

**Input.** For each of `W` villages 23 distances in mm, 0 to 20,015,114,000: 1 primary, 2 upper primary, 3 secondary school; 4 higher secondary school, 5 college, 6 university; 7 health sub-centre, 8 primary health centre; 9 community health centre, 10 district hospital, 11 sub-district hospital; 12 common service centre, 13 bank correspondent, 14 bank branch, 15 cash machine; 16 storage, 17 distribution, 18 processing, 19 manufacturing of farm produce; 20 regulated market, 21 other market; 22 society; 23 support for farms.

**Steps.**

1. Places section 9 ([places/rule_1.md](../places/rule_1.md)) with these ten groups, in this order. `take` = `far` goes with the argument `far` as its `gaps`, and `near` with `near`.

| Group | Classes | `take` |
|---|---|---|
| schools | 1 2 3 | `far` |
| higher education | 4 5 6 | `near` |
| health | 7 8 | `far` |
| hospitals | 9 10 11 | `near` |
| banks | 12 13 14 15 | `far` |
| after the harvest | 16 17 18 19 | `near` |
| markets | 20 21 | `near` |
| societies | 22 | `near` |
| support | 23 | `near` |
| processing | 18 | `near` |

A distance that is `M` there has the reason of the first missing class of its group here.

2. T2 section 9 with e = the distance of the first group, h = that of the second, and `le` and `lh`: class and score. When e or h is missing both are `M`, with the reason of e first.

**Answer.** For each village the ten distances, the class and the score. Then for each group the number k of its known classes.

*Code*, `dpr/gen_village_report.py:795-1022`, `1114-1152`, `2050-2151`: `skip` for the nearest of the higher education and for the services. When one of the three kinds of school is missing, it counts as 999 km, so no distance is shown for them, as with `strict`, unless another of them is farther than that. No known higher education gives red. The sheet of distances is rounded to two decimals of a km before (`stats_generator/utils.py:1572-1573`).

> **CHOICE, the unit.** A distance in mm holds what the layer has. *Code*: 10 m, so a village with a school at 2,004 m is at the limit and not beyond it. Example 6.5.
>
> **CHOICE, `far` and `near`.** We recommend `strict` for the groups that are needed all, and `skip` for the others, as in places section 9.

**Examples.** Distances 1 to 23 in m: 500 1,200 1,999; 12,000 7,999 30,000; 3,000 blank; 40,000 blank 20,000; 100 200 300 5,000; 690 5,000 20,840 blank; blank blank; 1,000; no line. `far` = `strict`, `near` = `skip`.

| | Change | Answer |
|---|---|---|
| 6.1 | none | 1,999 7,999 `M` 20,000 5,000 690 `M` 1,000 `M` 20,840 m, the three missing ones blank, blank, no line; k 3 3 1 2 4 3 0 1 0 1; class 1, score 100. With `far` = `skip` health is 3,000. With `near` = `strict` hospitals are `M`, blank |
| 6.2 | e and h in mm: 2,000,000 7,999,999; 1,999,999 8,000,000; 2,000,001 8,000,000; 2,000,001 8,000,001; 1,999,999 7,999,999 | class 2 2 2 3 1 |
| 6.3 | secondary school blank | class and score `M`, blank. With `skip` e is 1,200 m: class 1, and 2 with h = 9,000 m |
| 6.4 | 4 blank, 5 no line, 6 blank | class `M`, blank |
| 6.5 | e, h of 2,004 and 9,000 m; 1,996 and 3,000 m | class 3 and 1. If e were rounded to 10 m first, both would be 2 |

## 7. Structures and households of a settlement (entry 326)

**Argument.** `gaps`.

**Input.** A list of 0 to 1,000,000 records, wells or water structures. Each has the name of the settlement and the type of the structure, both a text or `M`, and the households that it serves, 0 to 10,000,000. For wells every type is `M`.

**Steps.**

1. The groups and their order: T2 section 10.
2. For each group the number of its records, and the `total` (T1 section 15, `gaps`) of the households over its records in their order.

**Answer.** For each group in this order: its first record, counted from 1; how many records; the households; how many of these are known. No records give no group.

Only whole numbers are added, so no rounding can come between the steps.

*Code*, `dpr/gen_dpr.py:680-690`, `822-842`, `dpr/get_dpr_sectionwise_data.py:262-290`, `395-435`: exact spelling. Types stay in the order in which they first appear. A blank number stops the document and is 0 on the page. But the two forms write 0 for a blank when they come in (`moderation/utils/utils.py:137`, `:188`). So in that table a blank cannot be told from 0, and the number of known ones is always that of all.

> **CHOICE, one name in two spellings** is one settlement, and **no name** is a group of its own, the last, as in T2 section 10.
>
> **CHOICE, `gaps`.** We recommend `skip`, with the number of known ones beside the sum.

**Examples.** Settlement, type, households. 7.1: (`Asha`, `M`, 5), (`asha `, `M`, blank), (`NA`, `M`, 2), (`Aba`, `M`, 0), (`M`, `M`, 3), `skip`: 4, 1, 0, 1. Then 1, 2, 5, 1. Then 3, 2, 5, 2. 7.2, `strict`: the second is 1, 2, `M` blank, 1. 7.3: (`Asha`, `Pond`, 4), (`Asha`, `M`, 1), (`Asha`, `check-dam`, 2), (`asha`, `POND`, 3), (`Asha Nagar`, `Pond`, blank), `skip`: 3, 1, 2, 1; 1, 2, 7, 2; 2, 1, 1, 1; 5, 1, `M` blank, 0. 7.4: no records: nothing.

## 8. Villages of the marked watersheds (entry 319)

**Arguments.** `by` = `villages` or `works`; `op`, one of =, ≠, >, <, ≥, ≤; `limit`, an amount; `gaps`; `unknown` = `open` or `fails`; `absent`. In the code `skip` and `fails`; for the pattern of works `works`, <, 100. A watershed whose numbers are all blank has the sum 0 there, and its villages are marked; here it is `M`. The sheet has 0 in place of a blank.

**Input.** `W`. *Lists*: a layer by watershed with the list of its villages, which can be `M`, as in T2 section 6. *Data*: with `villages` a layer by village with one amount; with `works` a layer by watershed with `F` numbers of works, `F` from 1 to 1,000, each 0 to 1,000,000. *Asked*: the villages that are asked for, all different, each 1 to 10^9. There can be none. `F` is a part of the question, as an absent layer does not show it.

A layer is a list of lines with a key, or it is absent. A cell is found in it by T2 section 2: absent, 1; no line with the key, 2; two lines with different values, 3; `M`, 4. For `F` numbers this is done for each number on its own. Two lists are different when they are not the same entries in the same order.

**Steps.**

1. The *mark* of each watershed 1 to `W`.
   - `villages`: when its list is missing the mark is `M` with this reason. Else its villages are the different entries of the list from 1 on, in the order in which they first come, and each has the test whether its amount `op` `limit` holds. The mark is 1 when a test is 1. Else, with `unknown` = `open`, it is `M` with the first missing reason when a test is missing. Else it is 0. `unknown` is only for the tests of the villages: a missing list is `M` also with `fails`, unlike an absent list in T1 section 12.
   - `works`: `absent` is applied to its `F` numbers. The mark is the test whether their `total` (T1 section 15, `gaps`) `op` `limit` holds, and `M` with the reason of the total when that is missing, also with `fails`. The list plays no part.
2. T2 section 6 with these marks, each with its own reason: for each village asked for, the largest mark over the watersheds whose list is known and has it, by `gaps`.

**Answer.** For each village asked for its figure, k and n. How many have 1, 0 and `M`. Then the mark of each watershed, and how many have no known list.

*Code*, `dpr/gen_tehsil_report.py:820-864` and `2487-2640`: a village without a value does not pass. The first line of a village counts. Watersheds without a line of works are in no pattern ([#447](https://github.com/fplaunchpad/core-stack-backend/issues/447)). Works of land restoration are missing in the total of a watershed ([#80](https://github.com/fplaunchpad/core-stack-backend/issues/80)), so more watersheds are below 100. The number of marked villages also counts those that are in the list of a watershed and not in the list of villages.

> **CHOICE, `absent`.** *Code*: `missing` in effect. The sheet leaves out watersheds without any work, so `zero` is right for it. We recommend `zero`.
>
> **CHOICE, one village marks a watershed, and one watershed its villages.** *Code*: only works mark villages this way, from the watershed to its villages. For the castes a watershed is marked by its villages, and each village by its own two shares (`dpr/gen_tehsil_report.py:2398-2448`). So the way from villages over watersheds back to villages is ours: with `villages` a village can be marked by the value of its neighbour.
>
> **CHOICE, `unknown`.** We recommend `open`.

**Examples.** `W` = 4. Lists 1: 11, 12. 2: 12, 13. 3: 13, 99. 4 has no line. Asked 11, 12, 13, 14. `skip`, `fails` and `missing`, unless said. Data V, `villages`, > 170,000: 11: 180,000; 12: 170,000; 13: `M`. Data N, `works`, < 100: 1: 60, 39. 2: 60, 40.

| | Input | Villages as figure, k of n; marks |
|---|---|---|
| 8.1 | V | 1, 1 of 1; 1, 2 of 2; 0, 2 of 2; `M` no answer, 0 of 0. Numbers 2 1 1. Marks 1 0 0 `M` no line; one without a list |
| 8.2 | V, `open` | marks 1, `M` blank, `M` blank, `M` no line. 12: 1, 1 of 2; 13: `M` blank, 0 of 2. Numbers 2 0 2. With `strict` 12 is `M`, blank, 1 of 2 |
| 8.3 | N | marks 1 0 and `M` no line twice. 11: 1; 12: 1, 2 of 2; 13: 0, 1 of 2. With `zero` the marks are 1 0 1 1 and 13 is 1, 2 of 2. With `strict` 13 is `M`, no line, 1 of 2 |
| 8.4 | N with 60 and blank for 2 | the mark of 2 is 1: 60 known works are fewer than 100. With `strict` `M`, blank |
| 8.5 | V with only 11: 170,040; then 170,000 | mark of 1: 1; then 0. A sheet with two decimals of a percent has 17.00 for both, and gives 0 twice |
| 8.6 | V, lists absent | all villages `M`, no answer; all marks `M`, no layer; 4 without a list |
| 8.7 | V, lists 1: 11, 1: 12, 2: `M`, 3: 0, 11 | marks `M` differ, `M` blank, 1, `M` no line |

## 9. What is refused

A question is refused as a whole, with the first reason that holds, and gives no figures. All its inputs are looked at, also those that play no part in the answer.

1. *Argument*: an argument that is not one of the words or not in the range that its section gives; `low` above `high`.
2. *Size*: `W` but in section 8, `Y`, `F`, or the number of records not in its range; not 23 distances for a village; a text of more than 1,000 characters before cleaning; a village that is asked for twice.
3. *Range*: a cell whose reason is not 0 to 5, one with `M` and reason 0 or with a number and another reason; a known value outside its range; a key below 1; a village asked for that is not from 1 to 10^9.

In section 8 `W` is an argument, and out of its range it is *Argument*. The entries of its lists have no range. Its values are given as a number or `M`, without a reason. A line of a wrong form, such as a year without its three cells or lines with different `F`, is no question and has no answer here.

**Examples.** 9.1: section 2 with an area of -1 and `gaps` = `all`: *Argument*. 9.2: an area of 10^14 + 1: *Range*; 10^14 is taken. 9.3: a share of 1,000,001: *Range*. 9.4: section 2 without a watershed: *Size*. 9.5: 101 weeks: *Range*. 9.6: a limit 3 / 2 in section 4: *Argument*. 9.7: 22 distances: *Size*. 9.8: a distance of 20,015,114,001: *Range*. 9.9: section 8 with the village 1 asked for twice: *Size*. 9.10: with the village 0: *Range*. 9.11: -1 households: *Range*. 9.12: `low` = 5, `high` = 4 and a name of 1,001 characters: *Argument*. 9.13: the name alone: *Size*.

## 10. What a reader of the figures has to look at

- **The share in drought is a share of what?** In Chintamani no watershed has both signs of drought and 10 of 114 have one. With `among` = `one` the share of 2023 is 100.0%, as all 10 were in drought. Over all 114 watersheds it is 22.7%. These count area of watersheds, by [runs/compare.py](runs/compare.py).
- **One week decides.** The share of 2024 in Chintamani is 90.4% or 0%, as years of exactly five weeks count or not (the same script).
- **A mean over the watersheds that have a line for slopes** can stand on a few of them, and others have slopes too. Look at k.
- **Good for fish with `out`** says nothing about how often there is water.
- **A village of few works.** One watershed with 99 works marks all villages that it touches, whatever they have themselves.
- **The class of the schools** is one of three, and a metre can change it. The two distances stand beside it.
- **The score of works** goes by numbers, so a large village has a better one than a small one with as many for each person.
- **Marks with `fails`.** A 0 can mean "no" or "not known".
