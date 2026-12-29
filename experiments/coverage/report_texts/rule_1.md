# Figures in the text of the watershed and tehsil reports: the rule in words

For CoRE Stack at revision `d5cdc25d`. Draft of 29 December 2026. A decision that the team should confirm is marked **CHOICE**. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does. [boundary_1.md](boundary_1.md) says what is covered, and which figures of these reports a proved program gives already. [faults_1.md](faults_1.md) says what looks wrong.

A sentence of a report is a calculation up to the figure or the word that is chosen. The wording around it is not part of the rule.

| Section | Question | Entry | Where the definition comes from |
|---|---|---|---|
| 3 | how many of a group satisfy a condition, their share, and whether they are enough | 305, 314 | only the code |
| 4 | compactness of a watershed | 309 | hydrology, the coefficient of Gravelius |
| 5 | on which side of a centre a place lies | 295 | only the code |
| 6 | the largest features | 296 | only the code |
| 7 | does the mix of landforms differ from that of the tehsil, and the two largest | 298 | Jensen-Shannon divergence; the limit only in the code |
| 8 | parts of an area, their sum and the rest | 302, 304 | only the code |
| 9 | drought years beside other years | 303, 306, 308 | only the code |
| 10 | state of the groundwater, and how much is extracted | 307, 311 | code; the classes are those of the Central Ground Water Board |
| 11 | the latest year with figures | 310 | only the code |
| 12 | table of patterns with conditions | 311, 315, 316 | `block_patterns.json` in the code |
| 15 | rows of figures: totals, means, ratios, the most frequent value and trends | 312 | the test of Mann and Kendall; the rest is arithmetic |
| 16 | the code of a class from its name | 311 | [rule of the indicators](../report_indicators/rule_1.md), section 5 |
| 17 | the final figures of an entry from its data | 297, 298, 300, 304, 305, 306, 307, 308, 311, 312, 313, 316 | the sections above, one after the other |

Each section from 3 to 12 is a question of its own, and so are 15, 16 and 17. All use sections 1, 2 and 13.

## 1. Numbers

Every input and answer is a whole number, except the figures and limits of section 12 and the fractions that section 15 gives, and `quorum`, which is two whole numbers as they are written. Sums, products and quotients are exact, and a result is rounded once, at the end. **R(a, b)**, for b > 0 and where a can be a fraction, is the largest whole number that is at most a / b + 1/2. So a half goes up, also below 0: R(1, 2) = 1, R(-1, 2) = 0, R(-3, 2) = -1. A comparison uses the exact numbers and never the rounded ones.

| Quantity | Unit | Range |
|---|---|---|
| area | cm². 1 ha is 100,000,000 | 0 to 10^14 |
| length | mm | 0 to 10^10 |
| longitude, latitude | 10^-9 degree | -180 to 180 and -90 to 90 degrees |
| share | ten-thousandths of a percent. 1,000,000 is 100 percent | as an input 0 to 1,000,000. As an answer it can be above, and below 0 |
| weeks in one class of drought in a year | weeks | 0 to 100 |
| **amount**: any quantity in a unit that the caller chooses, the same for all amounts of one question | | -10^14 to 10^14 |

A **flag** is 1 for yes and 0 for no. A **condition** `x op l` compares two numbers, with `op` one of `=`, `≠`, `>`, `<`, `≥`, `≤`.

*Code*: calculates in floating point from sheets that are rounded to two decimals. Its limits of 5, 20, 30 and 50 are in hectares, and the areas here in cm².

## 2. One rule for missing values

`M` stands for a missing value. It is a mark and no number, written as the letter M in inputs and answers, so no sum or mean can be equal to it. A value that is a number is *known*, also -1,000,000,000,000, which other rules use as a mark. In section 12 the mark stands in place of the whole fraction. 0 is a known value and never stands for a missing one.

**Cell.** Every input figure is a cell: a value and a reason. The value is `M` exactly when the reason is not 0. The reasons are

| Reason | When |
|---|---|
| 0, known | |
| 1, no layer | the layer is absent |
| 2, no line | the layer has no line for this watershed, village or feature |
| 3, differ | two lines with the same key have different values |
| 4, blank | the line has no value |
| 5, no answer | the figure was calculated before and has no answer, such as a share of an area of 0 |

How a cell is found in a layer is section 2 of the [rule of the indicators](../report_indicators/rule_1.md), and it is not repeated here.

**Figure.** Each figure of an answer is a value and a reason in the same way. It names its cells in an order. If one of them is missing, the figure is `M` with the reason of the first missing one in this order. If all are known but the figure has no answer, it is `M` with reason 5. So a missing cell comes before "no answer". Where a figure names other figures and not cells, such as `less` in section 9 or a sum in section 11, those count in the same way: the first one that is missing gives its reason, also when that is "no answer". Section 12 has a rule of its own.

**Lists with gaps.** Where a section says so, the argument `gaps` decides on a missing cell in a list.

- `strict`: the figure is `M`, with the reason of the first missing cell.
- `skip`: only the known ones count, in the sum and in the divisor. If none is known and the list is not empty, the figure is `M` with the reason of the first cell.

With an empty list the figure is `M` with reason 5. The numbers of places and of known ones are given out beside it.

**CHOICE, `gaps`.** *Code*: `skip` in the tehsil report. In the watershed report a missing value is 0 in some places, and makes the figure `nan` in others. We recommend `skip`, with the two numbers beside the figure.

An absent list is not an empty one. An absent list of members or features gives reason 1 for every figure of the answer, `cut` of section 6 included, and an empty one the counts 0. Only these two, and the lists of the kind `any` in section 12, can be absent.

## 3. How many of a group satisfy a condition

**Input.** `members`, absent or a list of up to 10,000,000 cells with an amount. `op`, and `limit`, an amount. `quorum`, a fraction c / d with d from 1 to 1,000 and c from 0 to d. `edge` = `at_least` or `above`. `gaps`.

**Rule.** n is the number of members and k the number of known ones. h is the number of known ones for which `x op limit` holds.

- share = R(1,000,000 · h, k)
- enough = 1 when h · d ≥ c · k (`at_least`), or h · d > c · k (`above`), and 0 otherwise.

Both name all members in their order and follow `gaps`.

**Answer.** n, k, h, share, enough. n, k and h are always known when the list is there.

**Uses.** Members that satisfy the condition are:

| For | Member | Condition | `quorum`, `edge` in the code |
|---|---|---|---|
| 305 | area of a water body | > 5 ha | none |
| 305 | trend of a water body: -1 falls, 0 none, 1 rises | = -1 | none |
| 304 | share of the largest class of crops | ≥ 80 percent | for one watershed |
| 314 | a figure or a flag of a watershed of the group | as the figure says | 2/5, 1/2 or 4/5 |
| 315 | weeks of moderate and severe drought in a year, added | ≥ 5 | none. h goes to section 12 |

**CHOICE, the share of falling water bodies.** *Code*: of all bodies, with a blank year as an area of 0, so that a layer that ends early makes them fall ([faults_1.md](faults_1.md)). Here a body whose trend is not known has a missing cell, and with `skip` it is not in the divisor.

**CHOICE, `edge`.** *Code*: `at_least` in some places and `above` in others, only in the report for several watersheds, which nothing calls.

**Examples.** The limit is 5 and `op` is `>`, `gaps` = `skip`, the quorum 1/2 with `at_least`, unless said.

| | Input | n, k, h, share, enough |
|---|---|---|
| 3.1 | 4, 5, 6 | 3, 3, 1, 333,333, 0. With `≥`: 3, 3, 2, 666,667, 1 |
| 3.2 | five members, of which 1, 2 or 3 satisfy it; quorum 2/5 | enough 0, 1, 1. With `above` 0, 0, 1 |
| 3.3 | 6, blank, 4 | 3, 2, 1, 500,000, 1. With `strict` 3, 2, 1, `M` and `M`, blank |
| 3.4 | no line, blank | 2, 0, 0, `M` and `M`, no line, with both `gaps` |
| 3.5 | empty; absent | 0, 0, 0, `M` and `M`, no answer; all five `M`, no layer |
| 3.6 | trends -1, 0, no answer, -1 with `= -1` | 4, 3, 2, 666,667, 1 |
| 3.7 | one member 0; quorum 0/1 | enough 1. With `above` 0 |

## 4. Compactness (309)

**Input.** Two cells: the perimeter P, a length, and the area A.

**Rule.** The compactness is P divided by the perimeter of a circle of the same area, P' = 2 · √(π · A). It is given in hundredths, nearest. In the units of section 1 the answer is the largest whole k from 1 on with

(2k - 1)² · π · A ≤ 100 · P²

and 0 when there is none. This is decided over the real numbers, with the true π. Both sides are equal only when P = 0 and A = 0, as π is not a fraction, so there is no tie.

The figure names P, then A. If A = 0 it has no answer. An A above 0 with P = 0 gives 0.

**CHOICE, where the perimeter is measured.** On the ground, as in [native/recharge](../../../native/recharge/README.md). *Code*: in EPSG:3857, where all lengths are too long ([#411](https://github.com/fplaunchpad/core-stack-backend/issues/411)). The report shows the perimeter and not the compactness.

**Examples.** 4.1. A square of 1 km: P = 4,000,000, A = 10^10 gives 113. 4.2. A circle with a radius of 1 km: 6,283,185 and 31,415,926,536 gives 100. 4.3. With A = 10^10, P = 3,988,021 gives 112 and 3,988,022 gives 113. 4.4. (0, 5) gives 0. (5, 0) and (0, 0): no answer. P without a line and A blank: no line. P blank and A = 0: blank. P = 5 and A without a layer: no layer. 4.5. P = 1,000,000 and A = 10^10 gives 28, which no real shape can have.

## 5. On which side of a centre a place lies (295)

**Input.** Four cells: longitude and latitude of the centre, then those of the place. `axis` = `centre` or `single`.

**Rule.** The place is north when its latitude is larger than that of the centre and south when it is smaller, east when its longitude is larger and west when it is smaller. The answer is

| 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| centre | north | north east | east | south east | south | south west | west | north west |

When only one of the two is equal, the answer is 0 with `centre`, and 1, 3, 5 or 7 with `single`. The figure names the four cells in the order of the input. The date line is not crossed: 179 degrees is east of -179.

**CHOICE, `axis`.** *Code*: `centre`. A place exactly north of the centre is then "centre", however far it is. We recommend `single`.

**CHOICE, the centre.** *Code*: that of the first part of the tehsil. We recommend that of the whole outline, from [native/zones](../../../native/zones/README.md), rounded to 10^-9 degree.

**Examples.** The centre is (78, 13) degrees. 5.1. One unit west and north: 8. East and north: 2. East and south: 4. West and south: 6. 5.2. One unit east only, one unit south only, and the centre itself: 3, 5, 0 with `single` and 0, 0, 0 with `centre`. 5.3. The longitude of the centre blank and that of the place without a line: blank.

## 6. The largest features (296)

**Input.** `areas`, absent or a list of up to 1,000,000 cells, one for each feature. `least`, an area. `top`, from 0 to 1,000,000.

**Rule.** A feature is *large* when its area is known and at least `least`. The large ones are put in order by area, the largest first. Of equal areas the one that is earlier in the list comes first. The answer has the first `top` of them, or all when there are fewer.

**Answer.** The number of features, of large ones and of those with a missing area. The places of the chosen ones in the list, counted from 1. `cut`: 1 when `top` is at least 1 and the last chosen one has the same area as the first one left out, and 0 otherwise. With an absent list all of them are `M`, no layer, and no place is given.

A feature that is twice in the list is two features. Joining the pieces of one water body comes before this.

**CHOICE, `least` and `top`.** *Code*: 1 ha for water bodies, and the first 5 in the watershed report. The tehsil report has all, in the order of the file. For forests both reports name the first in the file, and not the largest.

**Examples.** Areas in hundredths of a hectare: 300, 100, 99, 300, blank, 300, 500. 6.1. `least` = 100, `top` = 2: 7, 5 and 1; places 7, 1; `cut` = 1, as two more have 300. 6.2. `top` = 5: places 7, 1, 4, 6, 2; `cut` = 0. 6.3. `least` = 101, `top` = 9: places 7, 1, 4, 6. 6.4. Empty: 0, 0, 0, no place, `cut` = 0. Absent: `M`, no layer. 6.5. `top` = 0: 7, 5, 1, no place, `cut` = 0.

## 7. Mix of landforms (298)

**Input.** Two lists of exactly five cells with a share: those of the watershed and those of the tehsil. Their order is plains, ridges, slopes, valleys, hill slopes, numbered 1 to 5. `on` = `distance` or `divergence`. `limit`, from 0 to 1,000 thousandths, in the code 100.

**Rule.** Divide each list by its sum, which gives p₁ … p₅ and q₁ … q₅. Let mᵢ = (pᵢ + qᵢ) / 2 and

D = ½ · Σ pᵢ · ln(pᵢ / mᵢ) + ½ · Σ qᵢ · ln(qᵢ / mᵢ)

with the natural logarithm, and 0 for a term with pᵢ = 0 or qᵢ = 0. D is from 0 to ln 2, about 0.6931. With t = `limit` / 1,000 the mixes *differ* when D > t² (`distance`), or D > t (`divergence`).

This is decided over the real numbers. For t > 0 there is no tie: D is the logarithm of a fraction divided by a whole number, and the logarithm of a fraction other than 1 is never a fraction. For t = 0 the mixes differ exactly when p and q are not the same.

*Differ* names the five cells of the watershed and then those of the tehsil. It has no answer when one of the two sums is 0.

**The two largest.** For each list: the number of the landform with the largest share, that of the second one, and how many of the five have the same share as the largest. Of equal shares the smaller number comes first. These three name the five cells of their own list only, and have no answer when its sum is 0.

**CHOICE, `on`.** *Code*: `distance`, the root of the divergence, with the comment "Divergence Test". In Chintamani 48 of 114 watersheds differ with `distance`, and none with `divergence` ([#957](https://github.com/fplaunchpad/core-stack-backend/issues/957)).

**CHOICE, the tehsil.** *Code*: the mean of its watersheds weighted by area, with the watershed itself in it. [native/village_records](../../../native/village_records/README.md) gives this mean.

**Examples.** Shares in percent, those not written are 0. `limit` = 100.

| | Watershed; tehsil | Answer |
|---|---|---|
| 7.1 | 57, 43; 43, 57 | D = 0.0098: does not differ. 58, 42; 43, 57: D = 0.0113, differs. 60, 40; 40, 60: D = 0.0201, differs, but not with `divergence` |
| 7.2 | 100; 0, 100 | D = ln 2. With `divergence` it differs with `limit` = 693, and not with 694 |
| 7.3 | 30, 70; 15, 35, `limit` = 0 | the same mix: does not differ. 30, 70; 31, 69 differs |
| 7.4 | largest, second, how many | 40, 40, 20: 1, 2, 2. 20, 30, 50: 3, 2, 1. 30, 10, 30, 30: 1, 3, 3. 0, 100: 2, 1, 1 |
| 7.5 | 50, no line, blank; all 0 | *differ*: no line. The three of the watershed: no line. Those of the tehsil: no answer |

## 8. Parts of an area, their sum and the rest (302, 304)

**Input.** `parts`, a list of 1 to 100 cells with an area. `whole`, a cell with an area. `op`, and `limit`, from 0 to 10^16 cm².

**Rule.** Let s be the sum of the parts and T the whole.

| Figure | Value | Names |
|---|---|---|
| sum | s | the parts |
| alert | 1 when `s op limit`, otherwise 0 | the parts |
| rest | T - s, and 0 when this is below 0 | the parts, then `whole` |
| over | 1 when s > T, otherwise 0 | the parts, then `whole` |
| share of each part x | R(1,000,000 · x, T) | the part, then `whole` |
| share of the sum | R(1,000,000 · s, T) | the parts, then `whole` |
| share of the rest | R(1,000,000 · rest, T) | the parts, then `whole` |

The three kinds of share have no answer when T = 0. The rounded shares need not add up to 1,000,000.

**CHOICE, `limit`.** *Code*, all from no source: ≥ 20 ha for loss of farmland and of trees and for built-up land in a watershed, ≥ 50 and ≥ 100 ha for the strength of the words, > 50 ha for lost trees in the tehsil report.

**CHOICE, the rest.** *Code*: for crops 100 percent minus the rounded sum of the shares, which can be below 0; for farmland that did not get worse the difference, cut at 0. Here it is cut at 0 for both, and `over` says so.

**Examples.** Whole numbers of any one unit. `op` is `≥` and `limit` = 20.

| | Parts; whole | Answer |
|---|---|---|
| 8.1 | 10, 20, 5; 60 | sum 35, alert 1, rest 25, over 0; shares 166,667, 333,333, 83,333; of the sum 583,333; of the rest 416,667 |
| 8.2 | 10, 15; 20 | sum 25, alert 1, rest 0, over 1; 500,000, 750,000; 1,250,000; 0 |
| 8.3 | 19, 20 or 21; 100 | alert 0, 1, 1. With `>` 0, 0, 1 |
| 8.4 | blank, 5, no line; 20 | the second share is 250,000. The third is `M`, no line. All others are `M`, blank |
| 8.5 | 10, blank; no line | both shares `M`: no line, blank. All others blank |
| 8.6 | 10, 15; no line | sum 25, alert 1. All others no line |
| 8.7 | 0; 0 | sum 0, alert 0, rest 0, over 0, shares no answer. 3; 0: sum 3, alert 0, rest 0, over 1, shares no answer |
| 8.8 | 1, 1; 3 | 333,333, 333,333; of the sum 666,667; of the rest 333,333 |

## 9. Drought years beside other years (303, 306, 308)

**Input.** `lines`, a list of 0 to 200 years. Each has four cells: the weeks of moderate drought, those of severe drought, and two amounts `a` and `b`. `weeks`, from 0 to 100, in the code 5. `edge` = `at_least` or `above`. `gaps`. `limit`, from 0 to 10^14 in the unit of `a`. `ratio` = `sums` or `years`. `on` = `percent` or `amount`. The order of the years matters only for the reasons, and the years carry no number.

**Groups.** A year whose two numbers of weeks are known is a *drought year* when their sum is at least `weeks` (`at_least`) or above it (`above`), and an *other year* otherwise. A year with one or both missing is in no group.

**Figures of a group.** Each has a set of columns, `a`, or `b`, or both. A year of the group is *used* by a figure when its cells in these columns are known. Sums and means go over the used years.

| Figure | Columns | Value |
|---|---|---|
| mean of `a`; sign | `a` | R(Σa, number); and 1, 0 or -1 as Σa is above, equal to or below 0 |
| mean of `b` | `b` | R(Σb, number) |
| part | `a`, `b` | with `sums` R(1,000,000 · Σb, Σa), no answer when Σa ≤ 0. With `years` 1,000,000 times the mean of b / a over the used years with a > 0, nearest, no answer when there is none |
| drop | `a`, `b` | R(1,000,000 · (Σa - Σb), Σa), no answer when Σa ≤ 0 |

Reasons, in this order:

1. With `strict`, when a number of weeks is missing in any year, every figure of both groups is `M` with the reason of the first one. The order is year by year, moderate before severe.
2. The cells of the figure's columns in the years of the group, year by year, `a` before `b`, by `gaps`. With `skip` a year is left out when one of them is missing, and the figure is `M` with the first missing reason when no year is left.
3. No answer, when the group has no year or the table says so. So with `skip` a group is without an answer when all years have a missing number of weeks, and the reason of those is not given.

**The groups beside each other.** The first three name the mean of `a` in the drought years and then that in the other years. Let e be the exact mean of the other years minus that of the drought years.

- less = R(e, 1)
- strong = 1 when e > `limit`, otherwise 0
- percent = R(1,000,000 · e, mean of the other years), no answer when this mean is not above 0
- harder = 1, 0 or -1: with `percent` as the drop in drought years is larger than, equal to or smaller than that in other years; with `amount` the same for Σ(a - b) divided by the number of used years. All exact. It names the drought years first.

**Answer.** The number of years in no group. For each group the number of its years, and each figure with the number of years it uses. This number comes from the cells alone: it is given as well when the figure is `M`, and for part with `years` it counts the used years with a ≤ 0 too. Then less, strong, percent and harder.

**Uses.** `a` = cropping intensity, `limit` = 0.2 (303). `a` = water surface in kharif and `b` in rabi, for percent, drop and harder (306). `a` = rain and `b` = runoff, for the means and part (308). `a` = change of groundwater over the three seasons, added strictly before, for the mean and its sign (308). A column that is not used is given as 0 in every year.

**CHOICE, `edge`.** *Code*: `at_least` in the watershed report, and both in the tehsil report ([#218](https://github.com/fplaunchpad/core-stack-backend/issues/218)). We recommend `at_least`.

**CHOICE, a year without weeks of drought.** *Code*: a year that is not a drought year, so it is named among the "good rainfall years".

**CHOICE, `ratio`.** *Code*: `years`, where a year without rain adds 0 and counts. We recommend `sums`, which is the part of all the rain.

**CHOICE, `on`.** *Code*: `percent`, but total hectares when the water surface rises, whatever the numbers of years ([#86](https://github.com/fplaunchpad/core-stack-backend/issues/86)).

**CHOICE, a mean change of 0.** *Code*: "positive" in drought years and "negative" in other years. Here the sign is 0.

**Examples.** Lines are moderate, severe, `a`, `b`. `weeks` = 5, `at_least`, `strict`, `limit` = 200, `sums` and `percent`, unless said. L is (3, 2, 1000, 500), (4, 0, 1200, 900), (0, 0, 1300, 800).

| | Input | Answer |
|---|---|---|
| 9.1 | L | 1 drought year, mean 1000, and 2 other years, mean 1250. less 250, strong 1, percent 200,000 |
| 9.2 | L, `limit` 249, 250, 251 | strong 1, 0, 0 |
| 9.3 | L | part 500,000 and 680,000. With `years` 500,000 and 682,692 |
| 9.4 | L | drop 500,000 and 320,000, harder 1 |
| 9.5 | L, `above` | no drought year, so its figures have no answer, nor have less, strong, percent and harder. Mean of the 3 other years 1167 |
| 9.6 | (8, 0, 100, 50), (0, 0, 200, 120) | harder 1. With `amount` -1: 50 is less than 80 |
| 9.7 | L and (1, blank, 9, 9) | all figures `M`, blank. With `skip` as in 9.1, and 1 year in no group |
| 9.8 | L, but `a` of the second year without a line | drought years 1000. Other years: mean of `a` `M`, no line; mean of `b` 850. With `skip` the mean of `a` is 1300. 1 used year beside it with both |
| 9.9 | (0, 0, 0, 10), (0, 0, 100, 50) | part of the other years 600,000. With `years` 500,000, from the second alone, and 2 used years beside it with both |
| 9.10 | (0, 0, 0, 0) | part of the other years: no answer, with both `ratio` |
| 9.11 | two other years with `a` = -3, 2; -2, 2; 0, 1 | sign -1, 0, 1. The first mean is R(-1, 2) = 0, and its sign is -1 |
| 9.12 | only (0, 0, blank, 1) | drought years no answer, mean of `a` of the other years `M`, blank. less, strong, percent and harder: no answer, as the drought years come first |
| 9.13 | only (blank, 1, 1, 1), `skip` | 1 year in no group. Every figure has no answer |
| 9.14 | (0, 0, -999,999,999,999, 0), (0, 0, -1,000,000,000,001, 0) | mean of `a` of the other years -1,000,000,000,000, a known value |

## 10. State of the groundwater, and how much is extracted (307, 311)

**Input.** Four cells. `balance`, an amount: the sum or the mean over the years of the yearly change. `trend` of the groundwater, -1, 0 or 1. `aquifer`, 0 hard rock or 1 alluvium. `stage`, the class of extraction: 0 safe, 1 semi-critical, 2 critical, 3 over-exploited, 4 not assessed. `zero` = `plus` or `own`. `flat` = `falling` or `own`. The trend is that of [native/indicators](../../../native/indicators/README.md), which gives none for fewer than five years.

**State.** It names `balance`, then `trend`.

| | trend 1, improves | 0, no trend | -1, gets worse |
|---|---|---|---|
| balance above 0 | 1 | 2 | 3 |
| balance 0 | 4 | 5 | 6 |
| balance below 0 | 7 | 8 | 9 |

With `zero` = `plus` a balance of 0 is read in the first row. With `flat` = `falling` a trend of 0 is read in the last column.

**Extraction.** It names `aquifer`. For hard rock it is 0, no text, whatever `stage` is. For alluvium it names `stage` too: 1, 2, 3, 4 for the classes 0 to 3, and no answer for class 4. In words: 1 up to 70 percent of the recharge, 2 above 70 and up to 90, 3 above 90 and up to 100, 4 above 100.

**CHOICE, `zero` and `flat`.** *Code*: `plus` and `falling`. The second says "worsening" where no trend was found ([#50](https://github.com/fplaunchpad/core-stack-backend/issues/50)). We recommend `own` for both.

**CHOICE, classes that are not known.** *Code*: every name other than `Safe`, `Semi-Critical` and `Critical` has "extraction exceeds recharge", with areas not assessed, blank ones, and the spelling `Semi Critical` of the layers of 2025.

**Examples.** 10.1. `own` and `own`, balance 1, 0, -1 each with trend 1, 0, -1: the states 1 to 9 in order. 10.2. The same with `plus` and `falling`: 1, 3, 3, 1, 3, 3, 7, 9, 9. 10.3. A balance of 5 and a trend without an answer: `M`, no answer. 10.4. Alluvium with the classes 0 to 3: 1, 2, 3, 4. Class 4: no answer. Blank: blank. Hard rock with class 3 or a blank: 0. `aquifer` without a line and `stage` blank: no line.

## 11. The latest year with figures (310)

**Input.** For each of `W` watersheds (1 to 100,000), `F` columns (1 to 20) and `Y` years (1 to 100, in order of time) a cell with an amount. `w`, the watershed that is asked for, from 1 to `W`. `filled` = `nonzero` or `known`. `years` = `own` or `common`. `sums`, up to 20 lists of numbers of columns, each with at least one number from 1 to `F` and none twice.

**Rule.** A column is *filled* in a year when one of the `W` watersheds has a known value there, which with `nonzero` has to be other than 0. The year of a column is

- with `own`, the last one in which it is filled,
- with `common`, for all columns the last one in which every column is filled.

The figure of a column is the cell of `w` in the year of the column. It can be missing, with its own reason. When there is no such year, it is `M`: no layer when all cells of the column, those of all watersheds and years, have reason 1, and no answer otherwise. A sum adds the figures of its columns and names them in the order of its list.

**Answer.** For each column the place of its year from 1 on, 0 when there is none, and its figure. The sums.

**Uses.** Columns: 1 single crop in kharif, 2 single crop outside kharif, 3 double, 4 triple. Kharif crops are 1 + 3 + 4, rabi crops 2 + 3 + 4 and zaid crops 4. Water surface, rain, evapotranspiration and runoff of each season are columns without a sum.

**CHOICE, `years` and `filled`.** *Code*: `own` and `nonzero`, and a missing value is 0. A tehsil without triple crops in the last year gets those of an older one, added to the double crops of the last ([#405](https://github.com/fplaunchpad/core-stack-backend/issues/405)). We recommend `common` and `known`.

**Examples.** Two watersheds, two columns, three years. T is column 1: 30, 40, 50 and column 2: 30, 20, 0 for watershed 1; 5, 5, 5 and 0, 0, 0 for watershed 2.

| | Input | Answer |
|---|---|---|
| 11.1 | T, `w` = 1, sum of 1 and 2, `nonzero`, `own` | year 3 with 50, year 2 with 20, sum 70, which was the case in no year |
| 11.2 | the same with `known` | 50 and 0, both year 3, sum 50 |
| 11.3 | the same with `nonzero` and `common` | 40 and 20, both year 2, sum 60 |
| 11.4 | `w` = 2, `nonzero`, `own` | year 3 with 5, year 2 with 0 |
| 11.5 | column 1: 30, 40, blank and 5, 5, blank; column 2: 30, blank, blank and 3, 6, blank; `w` = 1, `known`, `common` | year 2: 40 and `M`, blank. Sum `M`, blank |
| 11.6 | one watershed, one column: no layer, no layer; no layer, blank; 0, 0 with `nonzero` | year 0 each time; no layer; no answer; no answer |
| 11.7 | one column, one year: watershed 1 no layer, watershed 2 blank; `w` = 1 | year 0, no answer |
| 11.8 | one watershed, one year, `known`, `common`: column 1 is 1, column 2 no layer; sum of 1 and 2 | year 0 twice: no answer, and no layer. Sum: no answer |

## 12. A table of patterns with conditions (315, with 311 and 316)

**Input.** `W` watersheds (0 to 100,000) and `F` *figures* (1 to 1,000). A figure is for each watershed one of two kinds, the same for all watersheds:

- `one`: a single cell,
- `any`: absent with a reason from 1 to 5, or a list of 0 to 10,000 cells, one for each village.

A known value here is a fraction a / b, with a from -10^300 to 10^300 and b from 1 to 10^300. It need not be in lowest terms.

The *table* is a list of 0 to 100 patterns. A pattern has `counted`, 0 or 1, and 1 to 20 conditions. A condition is the number of a figure from 1 to `F`, an `op`, and a limit, a fraction with the same ranges. `unknown` = `open` or `fails`.

**A condition** has one of three states for a watershed.

- On a figure of the kind `one`: it *holds* when the cell is known and `value op limit` is true, and *fails* when it is known and this is false. When the cell is missing it is *unknown*, with its reason.
- On a figure of the kind `any`: it *holds* when a known cell of the list makes it true. Otherwise it is *unknown* when a cell is missing, with the reason of the first missing one, and *fails* when none is. So it fails for an empty list. An absent list is unknown, with its reason.

With `unknown` = `fails`, a condition that would be unknown fails.

**A pattern** *fails* when one of its conditions fails, even if others are unknown. Otherwise it is *unknown* when one is unknown, with the reason of the first of these in the order of the table. Otherwise it *holds*.

Equality is that of fractions: 1/2 and 2/4 are equal. A condition can come twice in a pattern, and a pattern twice in the table. Each counts for itself.

**Answer.** For each watershed:

- for each pattern 1, 0, or `M` with a reason, and the number of its conditions that hold;
- the *intensity*: how many patterns with `counted` = 1 hold;
- how many patterns with `counted` = 1 are unknown. The true intensity is from the first number to the sum of both.

**The published table**, as data. 1 ha is 10^8 cm². The percents and weeks are the limits as they stand.

| Pattern | `counted` | Figure | Condition | Where the figure comes from |
|---|---|---|---|---|
| groundwater stress | 1 | code of the class of extraction, 0 for safe | ≠ 0 | [rule of the indicators](../report_indicators/rule_1.md), section 5 |
| | | trend of the groundwater | = -1 | native/indicators |
| drought | 1 | years with at least 5 weeks of moderate and severe drought | ≥ 2 | section 3 |
| | | mean length of the dry spell of each year, in weeks | ≥ 2 | mean of the known years |
| irrigation risk | 1 | share of the water surface that is there in rabi: mean over the years with water of rabi / whole | < 30/100 | mean of fractions |
| | | trend of the whole water surface | = -1 | native/indicators |
| low yield | 1 | farmland turned barren and to scrub | > 30 ha | section 8 |
| | | area where the number of crops changed | > 30 ha | the layer |
| forest loss | 1 | area of trees lost | > 50 ha | the layer |
| mining | 1 | number of mines | ≥ 1 | the layer |
| castes and tribes | 0 | share of scheduled castes in each village (`any`) | > 17 percent | the layer |
| | | share of scheduled tribes in each village (`any`) | > 33 percent | the layer |
| few works | 0 | number of works of all seven kinds and years | < 100 | the layer |

The figure for irrigation is exact, not rounded: a mean of 29.999 percent is below 30. For figure and limit in different units multiply the limit: 30 ha is 3,000,000,000 cm².

**CHOICE, areas that are not assessed.** *Code*: they are not safe, so under stress, and so is a blank class ([#224](https://github.com/fplaunchpad/core-stack-backend/issues/224)). To leave class 4 out, add a third condition ≠ 4, or give the cell as missing, blank. We recommend the second, as the state is then unknown.

**CHOICE, `unknown`.** *Code*: `fails`, apart from the blank class. Then "no stress" and "nobody looked" are the same.

**CHOICE, the two conditions on castes and tribes.** *Code*: one village above 17 percent and one above 33, which can be two villages.

**CHOICE, how many figures of a trend are enough.** *Code*: three. With three or four values the test can find no trend, whatever they are, so the state is *fails* where with native/indicators it is *unknown*.

**Half of a pattern.** *Code* gives 0.5 for each of the two conditions of stress and of irrigation risk. This is the number of conditions that hold, divided by 2.

**Examples.** The table is the published one, with the figures in its order, 13 in all, areas in hectares and shares in percent, except that of water, which is a fraction.

| | Figures | Patterns; conditions that hold; intensity; unknown |
|---|---|---|
| 12.1 | 1, -1; 2, 2; 299/1000, -1; 31, 30; 51; 0; (10, 18), (34, 5); 99 | 1, 1, 1, 0, 1, 0, 1, 1; 2, 2, 2, 1, 1, 0, 2, 1; 4; 0 |
| 12.2 | blank, -1; 1, blank; 3/10, no answer; no line, 31; 50; 1; (blank, 17), (blank, 34); no layer | blank, 0, 0, no line, 0, 1, blank, no layer; 1, 0, 0, 1, 0, 1, 1, 0; 1; 2 |
| 12.3 | 4, -1; 2, blank; no answer, 0; 31, 31; blank; no layer; empty list, absent with no layer; 100 | 1, blank, 0, 1, blank, no layer, 0, 0; 2, 1, 0, 2, 0, 0, 0, 0; 2; 3 |
| 12.4 | those of 12.2 with `fails` | 0, 0, 0, 0, 0, 1, 0, 0; as in 12.2; 1; 0 |

12.5. One condition with the limit 5 and the values 4, 5, 6: `=` 0, 1, 0; `≠` 1, 0, 1; `>` 0, 0, 1; `<` 1, 0, 0; `≥` 0, 1, 1; `≤` 1, 1, 0. 12.6. `any` with `> 5`: (blank, 6) holds; (blank, 5, no line) is unknown, blank; the empty list fails; absent with no line is unknown, no line; (5) fails.

## 13. What is refused

A question is refused as a whole, with the first reason that holds, and gives no figures. All its inputs are looked at, also those that play no part in the answer, such as `quorum` when only the count is wanted, `stage` with hard rock, `limit` with an absent list, or a figure of section 12 that no condition names. The inputs of other sections are not.

1. *Argument*: an argument that is not one of those named, or outside the range that its section gives. Arguments are all inputs that are not cells: names, `limit`, `quorum`, `weeks`, `least`, `top`, `w`, the columns of `sums`, and the table of section 12 with its limits, its `counted` and the numbers of figures.
2. *Size*: a list that is longer or shorter than its section says. In section 11 `W`, `F`, `Y`, the number of `sums` and the number of columns in each of them, in section 12 `W`, `F`, and the numbers of patterns, of conditions and of cells for a watershed are such lengths.
3. *Range*: a cell whose reason is not from 0 to 5; an absent list of the kind `any` whose reason is not from 1 to 5; one with `M` and reason 0, or with a known value and another reason; a known value outside the range of section 1 or of its section. The ranges of `trend`, `aquifer` and `stage` are the values that section 10 names.

In section 15 an argument is also `how`, with `c`, `gaps`, `scale` and `crit`, a `c` of 2 with one of the last three of `how`, and a y below 0, whatever its reason. `R` and `n` are lengths. In section 16 `table` is an argument, the number of names and of the characters of a name are lengths, and *Range* is a character outside its range or an absent name whose reason is not from 1 to 5. In section 17 `W`, `Y` and the characters of a name are lengths, so `Y` = 1 for an entry without years is *Size*. `w` is from 1 to `W`, so with `W` = 0 it is *Argument* first, and the ranges are those that the entry gives to its arguments and cells. All cells are looked at. A step refuses nothing.

A line of a wrong form is no question and has no answer here: a year without its four cells, watersheds with different numbers of columns or years, a watershed whose number of figures is not `F`. So is an entry of section 17 that has no table there, and in section 15 a `c` other than 1 and 2, as nobody can say then what the cells are. With `F` = 0 in section 12 a condition is *Argument*, as it can name no figure, and without a condition the question is *Size*.

So a member of 10^14 + 1 is *Range*, and with a quorum of 2/1 beside it *Argument*. No part at all and a `limit` of -1 is *Argument*, and with a `limit` of 20 *Size*. One landform instead of five is *Size*. A `stage` of 5 is *Range*, also with hard rock. A P of 10^10 with an A of 10^14 is accepted, and a P of -1 is *Range*. In section 5 a latitude of 90 degrees and one unit is *Range*, also when the longitude is missing. In section 11 `w` = 3 with `W` = 2 is *Argument*, and so is any `w` with `W` = 0.

## 14. What a reader of the figures has to look at

1. **Share of falling water bodies (305).** One of two bodies is 50 percent. The number of bodies should stand beside it. Bodies that cross a boundary, often the largest, are left out by the code ([#44](https://github.com/fplaunchpad/core-stack-backend/issues/44)).
2. **Sums of a tehsil** add watersheds that reach into the next tehsil ([#1024](https://github.com/fplaunchpad/core-stack-backend/issues/1024)).
3. **Compactness (309).** A finer outline has a longer perimeter, so watersheds from two sources do not compare. Outlines along pixels are longer by up to 41 percent than smooth ones. Made simpler by some 30 m, the median compactness of the watersheds of Chintamani goes from 201 to 167. A value below 100 shows that perimeter and area are not of the same shape.
4. **Position (295)** says nothing of the distance, and the centre of a bent tehsil can lie outside it. With `centre`, north, east, south and west alone need a coordinate that is equal, so they do not occur in practice: 61 of the 114 watersheds of Chintamani lie nearer to one of these four than to the diagonal that they get.
5. **The largest features (296).** One lake that the map has in three pieces is three features, and each can fall below `least`.
6. **Landforms (298).** "Differs" depends on the choice of `on` alone in 48 of the 114 watersheds of Chintamani. The tehsil has the watershed in it, so the only one of a tehsil never differs.
7. **Plains and slopes (299, 301).** In Chintamani 5 of 114 watersheds have figures for slopes. A mean "of the tehsil" over slopes has to say that it is that of 5 watersheds, with 4.13 percent of the area and 19 percent of the slopes. Valleys, ridges and hill slopes are in neither: half of the watersheds have 7.6 percent or more of their land there, and one 30.0 percent. The barren share of plains and slopes together takes this rest as not barren.
8. **Change of land cover (302).** The parts are transitions between two dates, so land that was lost and came back is not seen. A limit in hectares marks a large watershed sooner than a small one: 20 ha is 5 percent of 400 ha and 0.4 percent of 5,000 ha. A loss stands without the gain beside it: an alert at 20 ha for lost trees is on for 108 of the 114 watersheds of Chintamani, so it singles out none, and 106 of the 108 gained more trees than they lost, by the same maps. Shrubs that became trees are in a sum called degradation ([#961](https://github.com/fplaunchpad/core-stack-backend/issues/961)).
9. **Crops of a year (304)** are shares of the land that was cropped in any year, not of the watershed. In the first years the rest can be land that was not yet farmed.
10. **Drought years (303, 306, 308).** With 1 drought year among 9 the contrast is the difference of that year, whatever its cause. In Chintamani 37 watersheds have a drought year, and 27 of them have only one. The numbers of years should stand beside it. A drought year here is one with weeks of drought in the monsoon, not one with little rain, so "bad rainfall years" need not have less rain than the others. In Chintamani they have less on average in each of the 37. The sheet has 0 weeks where a watershed has no labels ([#39](https://github.com/fplaunchpad/core-stack-backend/issues/39)), so give such a year as missing.
11. **State of the groundwater (307).** The balance comes from rain, runoff and evapotranspiration, and pumping is not measured. "Over-extraction" is an explanation that the figures do not contain. A balance above 0 with a falling trend means that the gain gets smaller only when the trend is that of the yearly change. When it is that of the level, both can be true: one good year of +100 and then seven of -5 have a sum of +65 and a level that falls. In Chintamani the changes of the eight years from 2017 have a sum above 0 in 46 of 114 watersheds, and the last three years together are a loss in all 114. So a sum above 0 does not say how the last years were. The level of the sheets starts again from 0 each year ([#42](https://github.com/fplaunchpad/core-stack-backend/issues/42)), so its trend is that of the change. That has no trend in any of the 114 watersheds, so the pattern of groundwater stress never holds there with the figures of the sheet. The level that runs on from year to year falls in 45 watersheds, and none of them has a sum above 0.
12. **Extraction (311)** is assessed for a block of land as a whole and copied to each watershed in it, so all watersheds of a tehsil can have the same class. Without a mapped aquifer the sheet says alluvium ([#1015](https://github.com/fplaunchpad/core-stack-backend/issues/1015)).
13. **The latest year (310)** can differ between tehsils and, with `own`, between two columns of one table. The year belongs next to the figure.
14. **Patterns (315).** The intensity adds things that are not alike, and drought weeks and dry spells come from the same rain. An intensity of 1 with 3 unknown patterns can be 4. For the patterns with several figures for the same thing, meeting the limit by 0.01 and by 100 is the same. Low yield also counts land that went to more crops in a year ([#138](https://github.com/fplaunchpad/core-stack-backend/issues/138)): in 31 of the 32 watersheds of Chintamani with this pattern most of the change is to more crops.
15. **Castes and tribes (315).** In the census layers a village with 0 people is often one without data. Its shares are then 0 and "known", so the pattern fails where it should be unknown. Give such villages as missing.
16. **Few works (315).** 0 works can mean that the layer has none for this watershed, or that its villages could not be found on the map. The layer of Chintamani holds the works of the whole district ([#1026](https://github.com/fplaunchpad/core-stack-backend/issues/1026)), so its sums over the layer are not those of the tehsil. The limit of 100 is for all years together, so it is easier to pass each year.
17. **Water in rabi (316).** The mean gives a year with 0.1 ha of water the same weight as one with 100 ha. A year without any water is left out, so the driest years do not count at all.
18. **Weighted weeks (312)**, (mild + 2 · moderate + 3 · severe) / 6, are not a number of weeks: 6 weeks of severe drought are 3.
19. **Matched area and incidence (317)** are weighted by the land cropped in any year, and the incidence of each year is taken over watersheds that were chosen for having drought often. It is above that of the tehsil by construction.

## 15. Rows of figures

**Input.** `c`, 1 or 2: how many cells an entry has. `how`, `gaps`, `scale` from 1 to 1,000,000, and `crit` from 0 to 10^9. Then `R` rows (1 to 1,000,000), each with `n` entries (0 to 1,000,000, but at most 100 for `ratios` and at most 1,000 for `frequent`, `trend` and `level`). An entry is a cell x and, with `c` = 2, a cell y. Both have an amount. With `c` = 1 every y is 1. The last three of `how` are only for `c` = 1.

**Rule.** An entry is *used* when its cells are known. k is the number of used entries of a row, and all sums go over them. The figure of a row is an exact fraction A / B:

| `how` | A | B | No answer |
|---|---|---|---|
| 1 `total` | Σ x · y | 1 | |
| 2 `mean` | Σ x · y | Σ y | when Σ y = 0 |
| 3 `ratio` | Σ x | Σ y | when Σ y = 0 |
| 4 `ratios`, the mean of x / y over the m used entries with y > 0 | the sum of x times the product of the other y of the m | m times the product of the y of the m | when m = 0 |
| 5 `frequent` | the value that most used entries have, and of equally frequent ones the smallest | 1 | |
| 6 `trend` | -1, 0 or 1 | 1 | when k < 5 |
| 7 `level` | the trend of the running totals x₁, x₁ + x₂, … | 1 | when k < 5 |

The figure names its cells entry by entry, x before y, and follows `gaps`; with `skip` an entry is left out when one of its cells is missing. `level` is `strict` with both, as after a gap no later total is known. By section 2 a row without entries has no answer, and with `skip` one in which no entry is used has the reason of its first missing cell. So a `total` of nothing is never 0.

**Trend.** Let S be the number of pairs of used entries in which the later value is larger, minus the number of those in which it is smaller. Let V = k (k - 1) (2k + 5) minus the sum over the used entries of (t - 1) (2t + 5), where t is how many of them have the same value, itself included. The trend is 0 when S = 0 or 18 · (|S| - 1)² · 10^8 ≤ `crit` · V. Otherwise it is 1 for S > 0 and -1 for S < 0. This is the test of Mann and Kendall as in native/indicators. `crit` is the square of the limit of its z in units of 10^-8, and 384,145,882 is the one for 5 percent on both sides.

**Answer.** For each row six numbers: R(`scale` · A, B) and its reason; A, B and the same reason, which are a cell of section 12, with `M` twice when the figure is missing; and k, which is given also when the figure is `M`. A and B are given as the table says, not in lowest terms.

**CHOICE, weights below 0.** A known y below 0 is refused. With 10 weighted 3 and 0 weighted -1 the mean would be 30 / 2 = 15, which is larger than both.

**CHOICE, equally frequent values.** *Code*: the one that is met first. Here the smallest, so the order of the rows does not matter.

**CHOICE, few values.** *Code*: three or four values are enough, and then there is never a trend. Here there is no answer below five.

**Examples.** `scale` = 1, `skip` and `crit` = 384,145,882, unless said.

| | Input | Figure; A, B; k |
|---|---|---|
| 15.1 | `mean` of 1, 2 | 2; 3, 2; 2. `total`: 3; 3, 1; 2 |
| 15.2 | `mean` of (60, 1), (20, 3) | 30; 120, 4; 2. `total`: 120; 120, 1; 2 |
| 15.3 | (30, 100), (20, 0), (10, 20) with `scale` 100 | `ratio` 50; 60, 120; 3. `ratios` 40; 1600, 4000; 3 |
| 15.4 | `frequent` 3, 1, 3, 1, 2 | 1; 1, 1; 5 |
| 15.5 | `trend` of 1, 2, 3, 4, 5 | 1, as S = 10, V = 300 and 145.8 is above 115.2, both in 10^9. Of 1, 2, 3, 5, 4: 0, as S = 8 and 88.2 is not. Of 1, 2, 3, 4: no answer, k = 4 |
| 15.6 | `trend` of 1, 1, 2, 3, 4 | 1, as S = 9, V = 300 - 9 - 9 = 282, and 115.2 is above 108.3. Without the ties it would be 0 |
| 15.7 | 5, -1, -1, -1, -1 | `trend` 0, as S = -4 and V = 144. `level`: -1, the totals are 5, 4, 3, 2, 1 |
| 15.8 | `mean` of 1, blank, 3 | 2; 4, 2; 2. `strict`: `M`, blank; k = 2 |
| 15.9 | `total` of nothing; of blank, no line | no answer; blank. k = 0 |
| 15.10 | `mean` of (5, 0) | no answer, k = 1. `mean` of (10, 3), (0, -1): *Argument* |

## 16. Names of classes

**Input.** `table`, `aquifer` or `groundwater`. 1 to 100,000 names. Each is absent with a reason from 1 to 5, or a text of 0 to 1,000 characters, each given as its number in Unicode, from 0 to 1,114,111.

**Rule.** The text is made plain as in section 5 of the [rule of the indicators](../report_indicators/rule_1.md): A to Z become a to z; hyphen, underscore, tab, line end and carriage return (45, 95, 9, 10, 13) become a space; spaces at both ends go, and several in a row become one. When nothing or `no data` is left, the code is `M`, blank. When a name of the table is left, it is the code of that name. Otherwise it has no answer. An absent name gives its reason.

| `table` | Names and codes |
|---|---|
| `aquifer` | hard rock 0; alluvium, alluvial 1 |
| `groundwater` | safe 0; semi critical 1; critical 2; over exploited 3; not assessed, not accessed 4 |

A name that is not in the table has a reason of its own, 6, in the rule of the indicators. Here it is "no answer", since a cell of this rule has six reasons only.

**Answer.** For each name five numbers: the code and its reason; and the code, 1 and the reason, a cell of section 12, with `M` twice when the code is missing.

**Examples.** 16.1. `groundwater`: `Semi-Critical` 1, ` OVER_exploited ` 3, `No Data` blank, `Semi` no answer, an empty text blank, absent without a line: no line. 16.2. `aquifer`: `Hard-Rock` 0, `Safe` no answer.

## 17. Figures of an entry from its data

One question gives the final figures of an entry of the catalogue from its data. The caller names the entry and gives data and arguments, and no figure that has to be worked out, but for the finished layers of other entries, which 300 and 306 name. How the steps follow each other is part of the rule. There is no question with steps of the caller's own. In *Code*, `mws:` and `tehsil:` stand before lines of `dpr/gen_mws_report.py` and `dpr/gen_tehsil_report.py`.

**Input.** The number of the entry, `W` (1 to 100,000), `Y`, the arguments, and for each of the `W` watersheds its cells: first those that it has once, then year by year those that it has for each year, in the order of the table. `Y` is 1 to 100, and 0 for an entry without yearly cells. For 305 the `W` are water bodies.

**Rule.** Each step is the rule of the section that is named, unchanged, but for the ranges: a figure of a step can be outside the range of an input. It goes on as an exact fraction where that is written, and otherwise as it is given out. A figure of a step that is missing is a missing cell of the next, with its reason. `gaps` holds in every step. The trend is that of section 15, with the argument `crit`. `turn` = 1 `change` asks for the trend of the yearly values, and 2 `level` for that of their running totals.

**Answer.** First the final figures, then those of the steps, in the order of the table. "Number" is a number without a reason.

**CHOICE, all entries: blank years.** *Code*: the tehsil report leaves them out. The watershed report takes 0 for the years of a water body (305), and elsewhere the figure becomes `nan`. A comparison with `nan` is false, so 307 is then "negative" and, unless the trend rises, "worsening", and 298 is "similar".

### 307. State of the groundwater

| | |
|---|---|
| Arguments | `turn`, `gaps`, `crit`, `zero`, `flat` |
| Each year | change of the groundwater, an amount |
| Steps | the `total` of the changes (15); their trend (15); the state from both, with the total as `balance` (10) |
| Final, for each watershed | state |
| Then, for each watershed | total; mean of the changes, R(total, k); trend; k, a number |

The total has the sign of the mean, so both give the same state. **CHOICE, `turn`.** *Code*: `change` in effect. Its column of levels starts again from 0 each year ([#42](https://github.com/fplaunchpad/core-stack-backend/issues/42)). *Code* for the others: `crit` 384,145,882, `zero` = `plus`, `flat` = `falling`. The state of a group in the report that nothing calls is not here.

### 305. Water bodies

| | |
|---|---|
| Arguments | `least`, an area; `gaps`; `crit` |
| Once | area of the body |
| Each year | area of the body in the year |
| Steps | the trend of the yearly areas of each body (15); how many bodies have an area above `least` (3, `>`); how many trends are -1, and their share (3, `=`) |
| Final | how many are above `least`, a number; share of the falling ones, in ten-thousandths of a percent |
| Then | how many areas are known, how many trends are -1, how many trends are known, three numbers; for each body its trend |

*Code*: `least` 5 ha, which is 500,000,000.

### 311. Stress of the groundwater

| | |
|---|---|
| Arguments | `turn`, `gaps`, `crit`, `unknown`, `unrated` = `stressed` or `blank` |
| First, for each watershed | the name of its aquifer and that of its class of extraction, as in section 16 |
| Once | area |
| Each year | change of the groundwater, an amount |
| Steps | the codes of both names (16); the trend of the changes (15); the pattern "groundwater stress" with the two conditions code ≠ 0 and trend = -1 (12); the `total` and the `mean` of the state of the pattern with the area as y (15); the text on extraction (10) |
| Final | stressed area, the total; its share, R(1,000,000 · mean) |
| Then, for each watershed | state of the pattern; extraction; code of the class; trend |

With `unrated` = `blank` the code 4, not assessed, is a blank cell in the pattern. *Code*: `change`, `fails`, `stressed`, but in the tehsil report every name other than `safe` is under stress, so a blank one and one that is not in the table are too. Here they are missing, and with `fails` not under stress. The watershed report writes the text on extraction only for the exact name `Alluvium`. Both read a column `class_name`, which the sheets with a year in its name do not have: then there is no text and an area of 0 ([#84](https://github.com/fplaunchpad/core-stack-backend/issues/84)). The names of all watersheds come before all cells. The area is that of the land that is cropped.

### 316. Risk for irrigation

| | |
|---|---|
| Arguments | `gaps`, `crit`, `unknown`, `c` and `d` for the limit c / d, d from 1 to 1,000 and c from 0 to d |
| Once | area |
| Each year | water surface in rabi, that of the whole year, both areas |
| Steps | `ratios` of rabi and whole (15), exact; the trend of the whole (15); the pattern "irrigation risk" with the two conditions mean < c / d and trend = -1 (12); `total` and `mean` of its state with the area as y (15) |
| Final | area at risk; its share, R(1,000,000 · mean) |
| Then, for each watershed | state of the pattern; R(1,000,000 · mean of the ratios); trend |

*Code*: `fails`, 30 / 100.

### 308. Good and bad years

| | |
|---|---|
| Arguments | `weeks`, `edge`, `gaps`, `ratio`, as in section 9 |
| Each year | weeks of moderate drought, weeks of severe drought, rain, runoff, change of the groundwater in kharif, in rabi and in zaid, the last five amounts |
| Steps | the change of a year is the total of its three seasons (15, always `strict`); section 9 with a = rain and b = runoff; section 9 with a = change |
| Final, for each watershed | for the drought years and then the other years: how many, a number; mean rain; mean change; its sign; part of the rain that runs off. Behind each figure the number of years that it uses |
| Then, for each watershed | the number of years in no group |

*Code*: 5, `at_least`, `years`.

### 306. Water surface, its share and its fall

| | |
|---|---|
| Arguments | `w`, from 1 to `W`; `filled`; `gaps`; `weeks` and `edge`, as in section 9; `on` = `percent`, `amount` or `trend`; `crit` |
| Once | area of the watershed |
| Each year | water surface in kharif, rabi, zaid and the whole year, four areas; weeks of moderate drought, weeks of severe drought |
| Steps | 1. the latest year of the whole (11, `own`); its figure for `w` in the area of `w` (15, `ratio`). 2. The mean surface of `w` in rabi, and in zaid, in its area (15, `ratio` of the surfaces of the years and the area once for each). 3. For each year and season the surface of all watersheds in their whole (15, `ratio`). 4. The trend of the surface of `w` in kharif (15). 5. The falls of `w` from kharif to rabi and `harder` (9, with a = kharif and b = rabi) |
| Final | the year, a number, 0 when there is none; the surface of `w` in this year; its share of the area; the share of rabi; that of zaid. Then for the drought years, and after them for the other years: the fall as a share; how many years it uses, a number; the fall as an area. Last `harder` |
| Then | the trend; how many drought years, how many other years and how many years in no group, three numbers; for each year the share of kharif, of rabi and of zaid in the whole, over all watersheds |

**Inputs that are finished before.** The surfaces are those of entry 288, the weeks those of 291. The area is that of the whole watershed. The weeks are given for every watershed and are looked at, but only those of `w` play a part.

**Shares.** All are in ten-thousandths of a percent. The shares of rabi and zaid name year by year the surface and then the area.

**Falls.** The two groups of years are those of section 9.

- The fall as a share is `drop`, R(1,000,000 · (Σa - Σb), Σa), over the years of the group in which both surfaces are known. It has no answer when Σa = 0.
- The number beside it counts these years. It comes from the cells alone and is given also when the fall is missing.
- The fall as an area is R(Σ(a - b), this number), the mean of these years in cm². It has the reasons of `drop`, but it is known when Σa = 0, and has no answer only when the group has no year at all. When it has years and none is used, both falls have the first missing reason.

Both are below 0 when there is more water in rabi than in kharif. Their reasons are those of section 9: with `strict` a missing number of weeks of `w` in any year comes first, for both groups.

**`harder`** is 1, 0 or -1 as the fall in the drought years is larger than, equal to or smaller than that in the other years, compared exactly. With `percent` it compares the falls as shares, with `amount` those as areas. It names the drought years and then the other years. With `trend` it names the trend first: when this is 1 it is that of `amount`, when it is 0 or -1 that of `percent`, and when it is missing `harder` is missing with its reason.

*Code*, the latest year (`mws:2524-2533`): the last column of the sheet, also when all its values are 0 or this one is blank, so neither `nonzero` nor, with a blank, `known`. With an area of 0, or without a line for the area, the share is 0. Here it has no answer, or the reason of the cell.

*Code*, the means (`mws:2845-2856`): the same as here when no cell is blank. A blank year makes the mean `nan`, and with an area of 0 the sentence is left out.

*Code*, the falls (`mws:2636-2646`, `2699-2812`): 5, `at_least`, `trend`. The groups and the shares are the same as here when no cell is blank. It gives no figure for a group whose Σa is 0. When kharif rises it prints for the drought years the fall as an area, otherwise as a share, and for the other years always as a share.

**CHOICE, `on`.** *Code*: `trend`. We recommend `percent`, as then the word does not change its meaning from one watershed to the next. Both falls are given for both groups in any case.

**CHOICE, the fall as an area.** *Code*: the sum of the years of a group, whatever their number ([#86](https://github.com/fplaunchpad/core-stack-backend/issues/86)). Two drought years and four others with a fall of 50 ha each are 100 against 200 there, "actually lower". Here they are 50 and 50, and `harder` is 0.

**CHOICE, no fall in the other years.** *Code*: the fall in the drought years is then "significantly higher". Here `harder` has no answer.

**CHOICE, blank cells.** *Code*: a year with blank weeks is an other year. A blank kharif takes away the sentence of its group, and after a blank kharif in the other years the word is "significantly higher". A blank rabi gives "decreases by nan%", and the word is "about the same". A year without a column for rabi counts with its kharif and nothing in rabi. Here such a year is not used with `skip`, and with `strict` the fall is missing. The sheets themselves write 0 weeks for a year without labels ([#39](https://github.com/fplaunchpad/core-stack-backend/issues/39)), so give it as missing.

**CHOICE, few years.** *Code*: with three or four years the trend is never a rise, so the shares are compared. Here `trend` has no answer below five known years.

**CHOICE, which watersheds.** *Code* (`tehsil:1869-1933`, `2882-2942`): the yearly shares are those of the watersheds at risk by 316, and in another place those of the watersheds that suit fish (320). Here they are those of all `W`, so a question with only these watersheds gives them. The code leaves a watershed out of all three shares of a year when one of its four surfaces is blank or the whole is 0, and gives 0 when none is left. Here each share looks only at its own season and the whole.

**Not here.** `gen_multi_mws_report.py:610-659` has the mean surface of a group in its area, and the mean share of rabi in the whole. Nothing calls this report, and on the sheets as they are the function stops before its first figure: it reads a column `area_in_hac` of the sheet `terrain`, which has `area_in_ha`.

### 304. Shares of the crops

| | |
|---|---|
| Arguments | `gaps`; `low` and `high`, shares from 0 to 1,000,000; `c` and `d` for the quorum c / d, as in section 3 |
| Once | land that was cropped in any year, an area |
| Each year | land with one crop, with two and with three, three areas |
| Steps | for each year the areas of a crop divided by the land, over the watersheds; `skip` leaves out a watershed when one of the four is missing, and with `strict` the shares are missing (15, `ratio`); the rest of the land (8); for each watershed the mean land with two crops in its land (15, `ratio`), exact; its class: 1 when this is at most `low`, else 3 when it is at least `high`, else 2; how many are in each class, and whether they are at least c / d of those with a known class (3, `at_least`) |
| Final | the class of the group: the smallest one that is enough, 0 when none is |
| Then | how many are in class 1, 2 and 3, three numbers; for each year the share of one, two and three crops and of the rest; for each watershed its class |

The class of the group names the classes of the watersheds. A year names watershed by watershed the three crops and then the land. The rest is cut at 0. With `W` = 1 the yearly shares are those of the report of a watershed. *Code*: 300,000 and 600,000, 80 / 100. **CHOICE, no class is enough.** *Code*: then the group is said to be in class 3. It counts all watersheds in the quorum, also those without a share, and one without cropped land is in class 1.

### 300. Advice from the use of the land

| | |
|---|---|
| Arguments | `trees`, `shrubs`, `farms`, three limits from 0 to 1,000,000; `single` = `kharif` or `both` |
| Once | shares of trees and of shrubs on the slopes; shares of land with one crop in kharif, with one crop outside kharif, with two crops and with three on the plains; code of the class of landform, 0 to 3 |
| Steps | 1. The farmland, the sum of the crops (15, `total`, `strict`): with `kharif` one crop in kharif, two and three; with `both` one in kharif, one outside, two and three. 2. Four patterns (12, `open`): trees `>` `trees`; shrubs `>` `shrubs`; the farmland `>` `farms`; and *advice for farmland* with three conditions in this order, class ≠ 0, class ≠ 2, farmland `>` `farms` |
| Final, for each watershed | trees above their limit; shrubs above theirs; advice for farmland. 1 or 0 each |
| Then, for each watershed | the farmland; whether it is above its limit, 1 or 0 |

**Inputs that are finished before.** The class is that of entry 124: 0 "Broad Sloppy and Hilly", 1 "Mostly Plains", 2 "Mostly Hills and Valleys", 3 "Broad Plains and Slopes". A class of -1, which the local calculation gives to a watershed without landforms, is given as missing. A known code outside 0 to 3 is *Range* here, and 313 takes codes up to 100. The shares are those of entries 127 (slopes) and 126 (plains). Each is an area on the slopes, or on the plains, divided by that of plains **and** slopes together, so 15 percent is not 15 percent of the plains.

**The advice for farmland**, by section 12:

- 0 when the class is known to be 0 or 2, whatever the crops are, also when they are missing;
- 0 when the farmland is known and at most `farms`, whatever the class is, also when it is missing;
- otherwise missing when the class is, with its reason, and after that when the farmland is, with the reason of its first missing cell in the order of step 1;
- otherwise 1.

With `kharif` the cell for one crop outside kharif plays no part, also when it is missing. It is looked at all the same.

**The text.** The sentence on gully plugs and trenches names the trees, the shrubs or both, those with a 1, and is left out when neither has one. It does not depend on the class. The sentence on check dams and farm ponds stands when the advice for farmland is 1.

*Code* (`mws:1189-1232`, `1279-1356`): 150,000, 100,000, 150,000 and `kharif`. The class is read as its name. The catalogue has "farmland on slope", but the figure is that of the plains; the crops on the slopes play no part. It adds the crops in floating point, so exactly 15 percent can come out above 15: 1.29, 5.22 and 8.49 percent of 715.1 ha do. The tehsil report has no such advice.

**CHOICE, `single`.** *Code*: `kharif` here. The table of land use in the same report adds both kinds of single crop to its farmland. We recommend `both`, as the advice speaks of cropped land and names the soil moisture for rabi crops as an aim.

**CHOICE, a missing class.** *Code*: a blank class is treated as 3, so the advice is given. A watershed without a line in the sheet `terrain` gets no text at all. Here the advice is missing, unless the farmland is not above its limit.

**CHOICE, missing shares.** *Code*: a watershed without a line for slopes or plains counts as 0 there, and a blank share gives no advice. Here they are missing. The layer of the slopes has only watersheds of the classes 0 and 3, and that of the plains only those of 0, 1 and 3. So trees and shrubs are missing, no line, for every watershed of the classes 1 and 2: they were not measured. For the advice for farmland the class 2 decides alone.

### 312. Weighted weeks of drought

| | |
|---|---|
| Arguments | `weeks`, `edge`, as in section 9 |
| Each year | weeks of mild, moderate and severe drought |
| Steps | the `mean` of the three with y = 1, 2 and 3 (15, `strict`, `scale` 10,000); whether moderate and severe added make a drought year (9) |
| Final, for each watershed and year | weighted weeks in ten-thousandths of a week; drought year, 1 or 0, which names moderate and severe |

*Code*: 5, `at_least`.

### 313. The landform of a group

| | |
|---|---|
| Arguments | `gaps`; `weigh` = `alike` or `area` |
| Once | code of the class of landform, 0 to 100; area; shares of plains, ridges, slopes, valleys, hill slopes |
| Steps | the `frequent` code (15); for each share the `mean` over the watersheds, with y = 1 or the area (15, `scale` 1) |
| Final | the code; the five means |
| Then | how many have this code, 0 when it is missing, and how many codes are known, two numbers |

*Code*: adds the percents of the watersheds, so ten with 50 percent of plains give 500 percent. For the class of slopes it reads the column of the hill slopes twice, and for that of plains and slopes the column of the valleys as slopes. It knows the classes 0, 1, 3 and 4, and the sheets have 0 to 3, so class 2 has no text and class 3 that of another. The range of the code is wider here than in 300, which takes 0 to 3 only: here a code is counted, and there it decides.

### 297. Class of the rain

| | |
|---|---|
| Arguments | `gaps`; `first`, `second`, `third`, `fourth`, four limits from 0 to 10^14 in the unit of the rain |
| Each year | rain of the year, an amount |
| Steps | the `mean` of the rain (15), exact; the class is how many of the four limits are at most this mean, as four conditions `≥` of section 12 |
| Final, for each watershed | class, 0 to 4 |
| Then, for each watershed | the mean, R(Σ, k); k, a number |

The class is 0 "Semi-arid", 1 "Arid", 2 "Moderate", 3 "High", 4 "Very high". A limit belongs to the class above it. The mean is compared before it is rounded. The unit is that of the caller, the same for rain and limits: with rain in mm the limits of the code are 740, 960, 1,200 and 1,620, with rain in hundredths of a mm 74,000 and so on. With the mean alone in hand, give it as the only year. The limits need no order; each counts for itself, also two that are equal. The class is missing with the reason of the mean.

*Code* (`mws:234-244`): the four limits as above, each part of the class above it. It takes the mean as it is, and nothing calls it. **CHOICE, a missing mean.** *Code*: `nan` is "Very high". Here the class is missing. **CHOICE, the names.** *Code*: "Arid" is wetter than "Semi-arid". The usual order is the other way round, so the two names look exchanged. The number is not affected.

### 298. Does the landform differ

| | |
|---|---|
| Arguments | `w`, from 1 to `W`; `on`; `limit`, as in section 7; `gaps` |
| Once | area; shares of plains, ridges, slopes, valleys, hill slopes |
| Steps | for each share the `mean` over all watersheds with the area as y (15, `scale` 1), rounded; section 7 with the shares of `w` and these five |
| Final | *differ* |
| Then | for `w`: largest, second, how many; the same for the means; the five means |

*Code*: `distance`, 100. **CHOICE, rounding.** The five means are rounded to 0.0001 percent, as they are cells of section 7. This moves D by up to 0.00001 near the limit of 0.01, the most that a search found; it is so much only when some landforms have less than 0.0001 percent in the tehsil, and 0.000004 otherwise.

**In part.** 315 is not among them: its patterns take figures from seven layers and from lists of villages. Sections 12 and 15 give it in several questions. 295, 296 and 309 need centre, area or perimeter of an outline.

**Examples.** `skip`, `crit` = 384,145,882 and the values of the code, unless said. "–" is blank.

| | Data | Final figures; then |
|---|---|---|
| 17.1 | 307: 100, -5, –, -5, -5, -5, -5; `own`, `own` | 2; total 75, mean 13, trend 0, k = 6: S = -5, V = 210, 28.8 is not above 80.7. With `falling` 3. With `level` the state and the trend are blank |
| 17.2 | 307 without the blank year, `level`, `own`, `own` | 3; 75, 13, -1, 6: the totals 100, 95, 90, 85, 80, 75 |
| 17.3 | 305, `least` = 5: body 1 area 6, years 50, 40, –, 30, 20, 10; body 2 area 5, years 1 to 6; body 3 area –, years 3, 3, 3, 3, –, – | 1, 500,000; 2, 1, 2; -1, 1, no answer. `strict`: 1, blank; 2, 0, 1; blank, 1, blank |
| 17.4 | 311: `Alluvium`, `Critical`, 10, years 5, 4, –, 3, 2, 1; `Hard-Rock`, `Safe`, 30, years 5, 4, 3, 2, 1, 0; `Alluvium`, absent –, 20, years as the first | 10, 166,667; 1, 3, 2, -1; 0, 0, 0, -1; 0, blank, blank, -1. With `open`: 10, 250,000, and the third state is blank |
| 17.5 | 311: one watershed as the first of 17.4 with `Not assessed` | 10, 1,000,000; 1, no answer, 4, -1. With `blank` and `open`: blank, blank; blank, … |
| 17.6 | 316: area 10, years (10, 50), (8, 40), (–, 30), (5, 20), (0, 10), (0, 0); area 30, years (3, 10) five times and (–, 10) | 10, 250,000; 1, 162,500, -1; 0, 300,000, 0: the mean of 0.2, 0.2, 0.25 and 0, and 0.3 is not below 0.3 |
| 17.7 | 308, `sums`: (3, 2, 1000, 500, -10, -5, -5), (0, 0, 1200, 900, 30, -10, –), (0, 0, 1300, 800, 20, -5, -5) | 1; 1000, 1; -20, 1; -1, 1; 500,000, 1; then 2; 1250, 2; 10, 1; 1, 1; 680,000, 2; then 0. `strict`: the change of the other years and its sign are blank |
| 17.8 | 306, `w` = 1, `known`, 5, `at_least`, `percent`: area 1000, years (50, 20, 5, 60; 3, 2), (40, 10, –, 50; 4, 0), (0, 0, 0, 0; 0, 0); area 3000, years (100, 50, 10, 120; 0, 0), (80, 30, 10, 100; 0, 0), (0, 0, 0, 0; 0, 0) | 3, 0, 0, 10,000, 2,500; 600,000, 1, 30; 750,000, 2, 15; -1. Then no answer, as k = 3; 1, 2, 0; 833,333, 388,889, 83,333; 800,000, 266,667, 100,000; no answer three times. With `nonzero` it begins 2, 50, 50,000. With `amount` the last final figure is 1, and with `trend` no answer |
| 17.9 | 304: land 100, years (50, 20, 10), (40, 40, –); land 300, years (100, 180, 0), (60, 210, 30) | 0; 1, 0, 1; 375,000, 500,000, 25,000, 100,000; 200,000, 700,000, 100,000, 0; 1, 3. With a quorum of 1/2: 1 |
| 17.10 | 300: trees 160,000, shrubs 100,000, crops 50,000, 30,000, 60,000, 40,000, class 1 | 1, 0, 0; 150,000, 0. With `both` 1, 0, 1; 180,000, 1 |
| 17.11 | 312: (3, 2, 1), (0, 0, 6), (0, 5, –) | 16,667, 0; 30,000, 1; blank, blank |
| 17.12 | 313, `area`: code 1, area 10, plains 800,000; 1, 10, 600,000; 3, 20, 100,000; other shares 0 | 1, 400,000, 0, 0, 0, 0; 2, 3. `alike`: 500,000. With – in the third: 700,000 |
| 17.13 | 298, `w` = 1: area 1, shares 600,000, 400,000, 0, 0, 0; area 3, shares 200,000, 800,000, 0, 0, 0 | 1; 1, 2, 1; 2, 1, 1; 300,000, 700,000, 0, 0, 0. D = 0.0462. With – for the second area: 0; 1, 2, 1; 1, 2, 1; 600,000, 400,000, 0, 0, 0 |
| 17.14 | the first watershed of 17.8 with `weeks` = 4 | falls 666,667, 2, 30; no answer, 1, 0; `harder` no answer, and 1 with `amount`; 2, 1, 0 years |
| 17.15 | the same with 5 and `above` | falls no answer, 0, no answer; 666,667, 3, 20; `harder` no answer with each `on`; 0, 3, 0 years |
| 17.16 | 306, `w` = 1, `known`, 5, `at_least`, `trend`: area 1000, kharif 100, 110, 120, 130, 140, 150, rabi 50, 60, 70, 80, 90, 100, zaid 0, whole as kharif, weeks (5, 0), (5, 0) and four times (0, 0) | 6, 150, 150,000, 75,000, 0; 476,190, 2, 50; 370,370, 4, 50; 0. Then 1: S = 15, V = 510; 2, 4, 0; rabi 500,000, 545,455, 583,333, 615,385, 642,857, 666,667, kharif always 1,000,000 and zaid 0. With `percent` the last final figure is 1 |
| 17.17 | 17.16 with rabi – in the first year | rabi 80,000; falls 454,545, 1, 50; 370,370, 4, 50; 0; 2, 4, 0 years; share of rabi in the first year blank. `strict`: rabi blank; falls blank, 1, blank; 370,370, 4, 50; `harder` blank |
| 17.18 | 17.16 with kharif – in the first year | falls as in 17.17; 0; trend 1, from five years. `strict`: falls as in 17.17 with `strict`; trend blank and `harder` blank; with `percent` it is blank too |
| 17.19 | 17.16 with the weeks (5, –) in the first year | falls as in 17.17; 0; 1, 4, 1 years. `strict`: falls blank, 1, blank; blank, 4, blank; `harder` blank; trend 1; 1, 4, 1 years. The same with (–, 0) |
| 17.20 | falls alone, (kharif, rabi; weeks), 5, `at_least`: (100, 60; 5, 0), (200, 120; 0, 0), (50, 30; 0, 0) | 400,000, 1, 40; 400,000, 2, 50; `percent` 0, `amount` -1 |
| 17.21 | the same for (10, 4; 0, 0), (10, 3; 0, 0); for (4, 10; 0, 0), (3, 10; 0, 0); for (0, 7; 5, 0), (10, 10; 0, 0) | other years 650,000, 2, 7; -1,857,143, 2, -6, as a half goes up; drought years no answer, 1, -7 and other years 0, 1, 0, with `percent` no answer and with `amount` -1 |
| 17.22 | 300, one crop in kharif 50,001 and else as 17.10, with the classes 0, 1, 2, 3, – | advice 0, 1, 0, 1, blank; the farmland 150,001 and above its limit each time. With 50,000 and class –: 0 |
| 17.23 | 300: trees 150,000, 150,001, –; shrubs 100,000, 100,001, no line, in three watersheds | trees 0, 1, blank; shrubs 0, 1, no line |
| 17.24 | 300 as 17.22 with class 1, and – for one crop outside kharif; no line for two crops; both | 1, and with `both` blank; no line; no line, and with `both` blank, as this cell comes first. Then the farmland and its limit have the same reason, and are 150,001 and 1 in the first case with `kharif` |
| 17.25 | 300, all four crops without a line, with the classes 2, 1, – | advice 0, no line, blank; farmland and its limit no line |
| 17.26 | 297, limits 740, 960, 1,200, 1,620, one year each in eleven watersheds: 0, 739, 740, 741, 959, 960, 1,199, 1,200, 1,619, 1,620, – | 0, 0, 1, 1, 1, 2, 2, 3, 3, 4, blank; the means are the values, k = 1, and 0 for the last |
| 17.27 | 297 with the same limits, two years: 739, 740; 740, 741; 1,620, –; –, no line | 0, 740, 2, as 739.5 is below 740; 1, 741, 2; 4, 1,620, 1; blank, blank, 0. `strict`: the third blank, blank, 1 |
| 17.28 | 297, limits 5, 5, 0, 10, one year: 5; -1 | 3; 5, 1. 0; -1, 1 |
