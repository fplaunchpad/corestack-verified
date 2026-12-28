# The indicators of a watershed from its own figures: the rule in words

For `stats_generator` of CoRE Stack at revision `d5cdc25d`. Draft of 28 December 2026. A decision that the team should confirm is marked **CHOICE**. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does. [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong. Figures that go over villages, features or the whole tehsil are in [rule_2.md](rule_2.md). Nothing of it is needed here.

| Section | Question | Entry |
|---|---|---|
| 2 | what is missing, and why; how a missing value is read and written | 259 |
| 3 | area where cropping got worse, and the flag for low yield | 273 |
| 4 | change of tree cover | 274 |
| 5 | name of a class to its code | 276 |
| 6 | mean share of a land cover, and share that is cropped | 279 |
| 7 | watersheds upstream, and fires | 280 |
| 8 | area low in a nutrient | 281 |
| 9 | mean area of trees, and loss and gain against it | 284 |
| 10 | length of the streams | 286 |
| 11 | area that was ever cropped | 290 |
| 12 | weeks of each class of drought | 291 |

Each section is a question of its own, with its own input. All of them use sections 1 and 2.

## 1. Numbers

Every input and result is a whole number, except for the names of section 5, and the blank and the mark `none` of section 2. Sums, products and quotients are exact, and a result is rounded once, at the end. **R(a, b)**, for b > 0 and where a can be an exact fraction, is the largest whole number that is at most a / b + 1/2. So a half goes up, also below 0: R(1, 2) = 1, R(-1, 2) = 0, R(-3, 2) = -1.

| Quantity | Unit | Range |
|---|---|---|
| area | cm². 1 ha is 100,000,000 | 0 to 10^14, ten times the limit of rule 2 |
| length of a stream | mm | 0 to 10^10 |
| fires in a year | hundredths | 0 to 10^9 |
| nutrient, and its limit | thousandths of a kg/ha, or of a percent | 0 to 10^9 |
| percent, in results | hundredths of a percent, but whole percents for the bounds of section 8 | |

*Code*: rounds to two decimals when it writes the workbook, calculates from these numbers, and rounds again, some figures twice. In Chintamani this changes the cropped share of 5 of 114 watersheds, by one hundredth of a percent.

## 2. One rule for missing values

**Missing.** `M` = -1,000,000,000,000 stands for a missing value, in inputs and results. Any other number is *known*. 0 is a known value and never stands for a missing one.

**Layers.** The figures of a watershed come from layers. A layer is *absent*, or it is a list of lines, which can be empty. A line has a key and some fields. The key is the number of a watershed, 1 or more. The watersheds of the tehsil are 1 to `W`. A line with a key that is not asked for is not used.

**Cell.** The cell of a layer, a key and a field is the first of these that holds:

| Reason | When | Value |
|---|---|---|
| 1, no layer | the layer is absent | `M` |
| 2, no line | no line has the key | `M` |
| 3, differ | two lines with the key have different values in the field, where `M` differs from any known value | `M` |
| 4, blank | the lines with the key have `M` in the field | `M` |
| 0, known | otherwise | the value that they have |

A field can hold a list of numbers. Two lists are the same when they have the same entries in the same order, and a list is not `M` when one of its entries is.

**Figure.** Each figure is a value and a reason. The value is `M` exactly when the reason is not 0. A figure names its cells in an order. If one of them is missing, the figure is `M` with the reason of the first missing one in this order. If all are known, but the figure has no answer, such as a share of an area of 0, it is `M` with the reason

- 5, no answer.

Some figures depart from this rule. These are all of them:

- The lists with gaps below: a missing year need not make the figure missing.
- Section 5: a known text can have reason 4, and there is a reason 6.
- Section 6, the mean share: an area `A` of 0 gives reason 5 also when a year is missing.
- Section 7: an `M` inside a known list gives reason 4, and a blank number of fires can be 0.
- Section 10: an `M` inside a known list gives reason 4.
- Section 11: a missing area of a year does not make the figure missing.

Everywhere else a missing cell comes before "no answer".

**Lists with gaps.** Some figures are taken over years, and one of these can be missing. Such a figure has the argument `gaps`, and its `n` places are looked at in order. Let `k` be the number of known ones.

- `gaps` = `strict`: if one is missing, the figure is `M`, with the reason of the first missing one.
- `gaps` = `skip`: only the known ones count, in the sum and in the divisor. If `k` = 0 and `n` > 0, the figure is `M`, with the reason of the first one.

With `n` = 0 the figure is `M` with reason 5. `k` and `n` are given out with the figure, whatever its reason, so that a reader sees what it rests on. `n` is the number of years that is asked for, also when the layer is absent. Each year is a field and so a cell of its own. When two lines with one key differ in one year, only that year is missing, with reason 3.

**CHOICE, `gaps`.** *Code*: neither. It takes a missing year of trees as 0 and still divides by 3 (section 9), and gives nothing when a year of shrubs is missing (section 6). We recommend `skip`, as [native/indicators](../../../native/indicators/README.md) has it for years.

**Reading.** A column can have marks, numbers that stand for missing. `read(x, marks)` is `M` when x is blank or one of the marks, and x otherwise, so an `M` stays `M`. The marks are given for each column, as whole numbers in its unit. So -1 can be a mark for a distance and a real value for a change. *Code*: -9999 in most sheets, -1 for distances of a village.

**Writing.** `write(x, mark)`, where x is a number or `M` and not a blank: a known x is written as it is, and a missing one as `mark`, or as blank when `mark` is `none`. If a known value of the column is equal to `mark`, the column is refused: *Clash*. The marks for reading and writing are never `M`. A column can have any length, and so can the list of its marks.

**CHOICE, the mark.** We recommend `none` with the reason beside it ([#435](https://github.com/fplaunchpad/core-stack-backend/issues/435)). *Code*: blank for six figures of surface water, -9999 for all others of a watershed. In a village -1, -9999, 0 and blank all occur.

**Examples.** `W` = 4. The layer has the lines (key 1, 50), (2, `M`), (3, 7), (3, 8), (4, 6), (4, 6), (9, 1).

| | Input | Answer |
|---|---|---|
| 2.1 | cells of 1, 2, 3, 4 | 50; `M` blank; `M` differ; 6 |
| 2.2 | 1, the layer is empty | `M`, no line |
| 2.3 | 1, the layer is absent | `M`, no layer |
| 2.4 | `read` of 0, -1, -9999, blank with marks -1 and -9999 | 0, `M`, `M`, `M` |
| 2.5 | `write` of 0, `M` with mark -9999; with `none` | 0, -9999; 0, blank |
| 2.6 | `write` of -1, `M` with mark -1 | refused, *Clash* |
| 2.7 | `read` of `M`, 5 with mark -1 | `M`, 5 |

## 3. Area where cropping got worse

**Input.** Two layers of watersheds. *Farmland*: area from farm to barren land `fb`, from farm to shrub `fs`. *Crops*: from two crops a year to one `ds`, from three to two `td`, from three to one `ts`, and all change `all`.

**Rule.** The area is `fb + fs + ds + td + ts`, with the cells in this order.

The flag for low yield has a limit `L`, 3,000,000,000 (30 ha) in the code. Its second area is `all` with `second` = `all`, and `ds + td + ts` with `second` = `less`. The flag is 1 when `fb + fs` > L and the second area > L, and else 0. A flag is a figure too: it names `fb`, `fs`, and then the cells of the second area.

**CHOICE, one blank part.** *Code*: a blank part counts as 0 in the area, and gives no flag. Here both are missing. A flag is missing even when the other area is below the limit.

**CHOICE, `second`.** *Code*: `all`, which holds the land with more crops as well ([#138](https://github.com/fplaunchpad/core-stack-backend/issues/138)). We recommend `less`.

**Examples**, in ha, `fb fs | ds td ts all`:

| | Input | Area | Flag, `all` | Flag, `less` |
|---|---|---|---|---|
| 3.1 | 1 2, 3 4 5 20 | 15 | 0 | 0 |
| 3.2 | 1 `M`, 3 4 5 20 | `M` blank | `M` blank | `M` blank |
| 3.3 | 10 20, 31 0 0 31: exactly 30 ha | 61 | 0 | 0 |
| 3.4 | 10 20 and 1 cm², 10 10 10 31 | 60 and 1 cm² | 1 | 0 |
| 3.5 | 20 20, 10 10 11 `M` | 71 | `M` blank | 1 |
| 3.6 | 1 2, crops absent | `M` no layer | `M` no layer | `M` no layer |
| 3.7 | 0 0, 0 0 0 0 | 0 | 0 | 0 |

## 4. Change of tree cover

**Input.** A layer with new forest `up`, and one with lost forest `down` and forest to farm `farm`. An argument `part`, 0 to 100, 75 in the code.

**Rule.** Four figures: `up`, `down`, `farm`, each its own cell, and R(`part` × `down`, 100).

**CHOICE, the fourth.** *Code*: calls it a tree cover gain of 75 percent. It is an area, three quarters of the forest lost, and says nothing of a gain. We think it is the gain that a filter asks for, as "three quarters of the loss came back".

**Examples.** 4.1: `down` = 10 ha gives 7.5 ha. 4.2: 2 cm² gives 1.5, so 2. 4.3: 0 gives 0. 4.4: `down` blank and `farm` 3 ha gives `M` blank for `down` and the fourth, and 3 ha for `farm`.

## 5. Name of a class to its code

**Input.** A name, which is blank or a text of any length, and one of the tables.

**Rule.**

1. In the text, each letter A to Z becomes a to z. Each hyphen `-`, underscore, tab, line end and carriage return (the signs 45, 95, 9, 10 and 13) becomes a space. No other sign changes: not a letter with an accent, a long dash or a no-break space.
2. Spaces at both ends go, and several in a row become one.
3. If the name is blank, nothing is left, or `no data` is left, the code is `M` with reason 4.
4. If the text is equal to a name of the table, its code. Otherwise `M` with reason 6, no such name.

| Table | Names and codes |
|---|---|
| aquifer | hard rock 0; alluvium, alluvial 1 |
| groundwater | safe 0; semi critical 1; critical 2; over exploited 3; not assessed, not accessed 4 |
| drainage | excessively drained, somewhat excessively drained 0; well drained, moderately well drained 1; poorly drained, very poorly drained 2; imperfectly drained 3 |
| texture | sand, loamy sand, sandy loam 0; silt, silt loam, loam 1; sandy clay loam, silty clay loam, clay loam 2; clay (heavy), silty clay, clay, sandy clay 3 |

Back from the code of a landform to its name: 0 Broad Sloppy and Hilly, 1 Mostly Plains, 2 Mostly Hills and Valleys, 3 Broad Plains and Slopes. Any other known number has reason 6, and `M` reason 4.

**CHOICE, spelling.** *Code*: only the exact text. So `Semi Critical` ([#226](https://github.com/fplaunchpad/core-stack-backend/issues/226)) and `Sand` ([#581](https://github.com/fplaunchpad/core-stack-backend/issues/581)) have no code. "Not accessed" is how the published layers spell "not assessed".

**CHOICE, an aquifer without a name.** *Code*: writes `Alluvium` in the workbook for everything but `Hard-Rock`, also for a blank and for `No Data`, which the local layer has where no aquifer is mapped. Here it is missing.

**Examples.** 5.1: `Hard-Rock` 0. 5.2: ` Semi_ Critical ` 1. 5.3: `SAND` 0. 5.4: `Clay (heavy)` 3, `Clay heavy` no such name. 5.5: blank, an empty text, `--` and `No Data` have reason 4. 5.6: `Basalt` as an aquifer: no such name. 5.7: landform -1: no such name. 5.8: `Hard`, a tab, `Rock` 0; with a no-break space in place of the tab: no such name.

## 6. Mean share of a land cover

**Input.** A layer with the area `A` of the watershed and the area `x1 ... xn` of a class in each of `n` years, 0 to 100, oldest first; and `C`, the area that was cropped in any year. `C` comes from a layer that can be another.

**Rule.** Mean share = R(10,000 × X, k × A), with X the sum of the known x, a list with gaps. The reason is that of the cell `A` when it is missing, else 5 when A = 0, else that of the list. So A = 0 comes before a missing year, which departs from section 2. `k` and `n` are those of the years in all three cases. Cropped share = R(10,000 × C, A). It does not depart: the reason is that of the first missing one of the cells `A` and `C`, and 5 when both are known and A = 0. A share can be above 100 percent, and is not cut.

*Code*: `strict` for the years, rounded twice. It takes the first of several lines with one key, here and in the other sections.

**Examples**, A = 100 ha unless said. 6.1: 10 20 30 ha gives 20.00, 3 of 3. 6.2: 10 `M` 30 with `skip` gives 20.00, 2 of 3; with `strict` `M` blank, 2 of 3. 6.3: `M` `M` with `skip`: `M` blank, 0 of 2. 6.4: no year: `M` no answer, 0 of 0. 6.5: A = 0: `M` no answer, whatever the years are, and `k` as counted. 6.6: A = 3 ha, C = 1 ha gives 33.33. 6.7: A = 200 ha, C = 0.01 ha gives 0.005, so 0.01. 6.8: A = 90, C = `M`: `M` blank. 6.9: A = 0, years `M` `M`, C = `M`: the mean share is `M` no answer, 0 of 2, and the cropped share `M` blank. 6.10: A = `M`, years 10 `M`: `M` blank, 1 of 2. 6.11: two lines with A = 100, one with the years 10 20 and one with 10 30: with `skip` 10.00, 1 of 2; with `strict` `M` differ, 1 of 2.

## 7. Watersheds upstream, and fires

**Upstream.** A layer with the list of the watersheds upstream, a field that can be `M`. The figure is how many different numbers are in it, without the number of the watershed itself. Every number but `M` counts, also one below 1 or above `W`, as a watershed upstream can lie in another tehsil. An empty list gives 0. An `M` in the list makes the figure `M` with reason 4.

**CHOICE, blank is not empty.** *Code*: turns an empty text into `unknown` and then gives -9999. If the layer writes an empty text for a watershed at the top of a valley, whoever reads it has to make an empty list of it. We do not know what the layer writes.

**CHOICE, each once.** *Code*: the length of the list.

**Fires.** The cell of the fires in a year. With `quiet` = 1 a blank (reason 4) is 0 and known. With `quiet` = 0 it stays missing. The other reasons stay in both.

**CHOICE, `quiet`.** *Code*: 1, and 0 also without a layer or a line. The team's tests say that a blank means no fire. We recommend 1, and missing for the rest.

**Examples**, watershed 1. 7.1: list 2, 3 gives 2. 7.2: 2, 2, 1 gives 1. 7.3: empty gives 0. 7.4: `M` gives `M` blank. 7.5: fires 1.50 gives 1.50. 7.6: fires blank gives 0 with `quiet` = 1, `M` blank with 0. 7.7: layer of fires absent: `M` no layer with both. 7.8: `W` = 4, list 0, -5, 9 gives 3.

## 8. Area low in a nutrient

**Input.** A layer with the soil values `v1 ... v11` below which 5, 10, 20, 30, 40, 50, 60, 70, 80, 90 and 95 percent of the soil lies. Call these percents `P1 ... P11`. The cropped area `C`. A limit `t`: 280 kg/ha for nitrogen, 10 for phosphorus, 120 for potassium, 0.5 percent for organic carbon.

**Rule.** The percent and the bounds name the cells v1 to v11 in this order, and the area these and then `C`. If all cells that a figure names are known and a value is less than the one before it: reason 5. So the area has the reason of a missing `C` also when the values fall. Let `j` be the number of values that are at most t with `edge` = `with`, and below t with `edge` = `below`.

- j = 0: the percent x is 0, and the bounds are 0 and 5.
- j = 11: x is 100, and the bounds are 95 and 100.
- else x = Pj + (Pj+1 - Pj) × (t - vj) / (vj+1 - vj), and the bounds are Pj and Pj+1.

vj+1 is larger than vj here. Percent = R(100 × x, 1), the bounds are whole percents, and area = R(x × C, 100), with the exact x.

**CHOICE, the ends.** *Code*: the same without the bounds. So the percent jumps from 5 to 0 when `v1` passes the limit, and from 95 to 100 when `v11` does. The bounds say what is known.

**CHOICE, `edge`.** *Code*: `with`. From memory, the usual tables for soil tests call nitrogen low *below* 280. It matters when much of the soil has exactly the limit. We recommend `below`.

**CHOICE, the limits** stand in the code without a source.

**Examples.** `V` is 200, 210, ... 300 kg/ha, t = 280, C = 100 ha.

| | Values | Percent, bounds, area |
|---|---|---|
| 8.1 | `V` | 80.00, `with` 80 to 90, `below` 70 to 80, 80 ha |
| 8.2 | `V` with t = 285 | 85.00, 80 to 90, 85 ha |
| 8.3 | all 281 to 381 | 0, 0 to 5, 0 ha |
| 8.4 | all 280 | `with` 100.00, 95 to 100; `below` 0, 0 to 5 |
| 8.5 | `V` + 80, so v1 = t | `with` 5.00, 5 to 10; `below` 0, 0 to 5 |
| 8.6 | `V` - 20, so v11 = t | `with` 100.00, 95 to 100; `below` 95.00, 90 to 95 |
| 8.7 | v3 is `M` | all `M` blank |
| 8.8 | v3 = 205 | all `M` no answer |
| 8.9 | `V`, C = `M` | 80.00, the bounds as in 8.1, area `M` blank |
| 8.10 | v3 = 205, C = `M` | percent and bounds `M` no answer, area `M` blank |

## 9. Mean area of trees, and loss and gain against it

**Input.** A layer with the area of trees in 2017, 2018 and 2019; another with the area that lost trees `d` and that gained trees `g`.

**Rule.** The mean is R(X, k), with X the sum of the known years, a list with gaps. `k` and `n` are given out once, beside the mean. A share of loss is R(10,000 × k × `d`, X), and of gain the same with `g`. Its reasons: that of the mean, then that of its own cell `d` or `g`, then 5 when X = 0.

**CHOICE, the years** are fixed, though the change can be over others. *Code*: the same. It takes a blank or absent year as 0 and divides by 3, so the mean is too low and the share too high.

**Examples**, `d` = 5 ha, `g` = 0. 9.1: 30 60 90 ha: mean 60, loss 8.33, gain 0. 9.2: 30 `M` 90 with `skip`: 60, 2 of 3, 8.33; with `strict` all `M` blank. 9.3: 0 0 0: mean 0, both shares `M` no answer. 9.4: `d` = `M`: mean 60, loss `M` blank, gain 0. 9.5: 1, 1, 0 cm²: mean 0.67, so 1 cm², and with `d` = 1 cm² the loss is 150.00, not 100.00.

## 10. Length of the streams

**Input.** A layer with a list of 0 to 1,000 lengths, one for each stream order, as one field that can be `M`. **Rule.** The sum. An empty list gives 0. A length in it that is `M` makes the sum `M` with reason 4. *Code*: one blank list stops the sheet for the whole tehsil.

**Examples.** 10.1: 1,500,000 and 250,000 mm give 1,750,000. 10.2: empty gives 0. 10.3: 1,500,000, `M` gives `M` blank. 10.4: list `M` gives `M` blank.

## 11. Area that was ever cropped

**Input.** A list of 0 to 100 last years `y`, all different, from 2000 to 2100, in any order. It is given beside the layer, and is the same for all lines. A layer with a field for each of these years, the area `c` that was cropped in any year up to it, and a field `s`, an older figure in m², 0 to 10^10. A line that lacks a year has `M` there. The year `e` that is asked for.

**Rule.** With `year` = `asked`, take the area of the year e if it is known. With `year` = `latest`, take that of the largest y at most e whose area is known. If there is none, 10,000 × `s` if that is known. Otherwise `M`, with the reason of the cell `s`. The year taken is given out, 0 for `s`, and `M` when the area is missing. It is a plain number without a reason. A year that is missing, for whatever reason, is passed over.

**CHOICE, `year`.** *Code*: `asked`, and 0 ha when nothing is found ([#589](https://github.com/fplaunchpad/core-stack-backend/issues/589)). We recommend `latest`.

**Examples**, e = 2025, areas in ha. 11.1: 2025 has 50, `s` 10,000: 50 ha, 2025. 11.2: 2024 has 40, `s` = `M`: `asked` `M` blank, `latest` 40 ha, 2024. 11.3: no year, `s` = 750,000: 75 ha, 0. 11.4: 2025 has 0: 0 ha, 2025. 11.5: 2026 has 60 and `s` = `M`: `M` blank for both. 11.6: two lines, one with 40 in 2024 and 50 in 2025, one with 40 and 60, both with `s` = `M`: `latest` 40 ha, 2024, `asked` `M` blank. 11.7: the layer is absent: `M` no layer, year `M`. 11.8: all 101 years from 2000 to 2100: refused, *Size*. 11.9: the year 1999: *Range*; 1999 twice: *Size*.

## 12. Weeks of each class of drought

**Input.** A layer with the labels of a season, a list of 0 to 60 whole numbers, as one field that can be `M`. **Rule.** The number of labels that are 0 (none), 1 (mild), 2 (moderate) and 3 (severe), and the number of all others, `M` among them. The five add up to the length. An empty list gives `M` with reason 5 for all five.

**CHOICE, a season without labels** is not one without drought ([#39](https://github.com/fplaunchpad/core-stack-backend/issues/39)). *Code*: counts the digits in the text, so -1 is a mild week.

**Examples.** 12.1: 0 1 2 3 3 gives 1 1 1 2 0. 12.2: empty: five times `M` no answer. 12.3: 0 -1 2 `M` gives 1 0 1 0 2. 12.4: `M`: five times `M` blank.

## 13. What is refused

A question is refused as a whole, with the first reason that holds, and gives no figures. Each section is one question: all its figures are given at once, and all its inputs are looked at. That includes lines that are not used, and arguments and values that play no part in the answer. The inputs of other sections are not looked at. An argument that is not a whole number where one is asked for is *Argument*, and such a value is *Range*.

1. *Argument*: an argument that is not one of those named; a mark of section 2 that is `M`; a watershed that is asked for and not from 1 to `W`, so every one when `W` is below 1; `L` not from 0 to 10^14; `part` not from 0 to 100; `t` not from 0 to 10^9; `e` not from 2000 to 2100.
2. *Size*: `W` above 100,000; a layer with more than 10,000,000 lines; a list of numbers in a field with more than 1,000 entries, or more than its section says; more than 100 years in section 6 or 11; a year twice in section 11.
3. *Range*: a key below 1; a year of section 11 not from 2000 to 2100, also when the layer is absent; a known value outside the range of section 1 or of its section. The labels of section 12, the list of section 7, the number of a landform and the columns of section 2 have no range.

So an area of 10^14 is accepted, and one of 10^14 + 1 or of -1 is *Range*. `part` = 101 with an area of -1 is *Argument*. In section 3 `all` = -1 with `second` = `less` is *Range*, and in section 7 a number of fires of -1 also refuses the count upstream. `W` = 0 is *Argument*. `W` = 200,000 is *Size* when watershed 1 is asked for, and *Argument* when 300,000 is.

*Clash* in section 2 is the only other refusal. Sections 3, 4 and 6 to 12 answer for one watershed that is asked for. Section 5, and reading and writing in section 2, have no `W`.

## 14. What a reader of the figures has to look at

1. **Reasons 1 and 2** are not the same. No line can mean that the watershed is new or cut off, and no layer that nobody has made it yet.
2. **`skip`** compares different years. Two watersheds with the same share can rest on 9 years and on 1. `k` and `n` tell.
3. **The area where cropping got worse** can hold the same land twice, once as lost farmland and once as fewer crops, if the two maps of change do not exclude each other.
4. **A share of tree loss above 100 percent** is possible. Loss and tree cover come from different maps and years.
5. **Low in a nutrient**: the percent supposes that the values lie evenly between two of the eleven. With few pixels of soil the true share can also lie outside the bounds. It is the share of the soil that was mapped, multiplied with the cropped area of another map.
6. **The codes of drainage** are not in order: 3 is better drained than 2. No mean and no "at least" makes sense for them.
7. **Fires**: with `quiet` = 1 a watershed that was never looked at, but has a line, reads as one without fires.
8. **The cropped share** of section 6 counts land that was cropped in *any* year, while the shares of shrub and trees beside it are means over years. In Chintamani, 2017 to 2025, it is 76.4% of the land, and 55.7% in the mean year. 22 of the 114 watersheds have at least half their land cropped by this figure only. It can only grow with the last year, so tehsils with different last years do not compare. For land that is farmed in a usual year take the mean share of section 6 with the cropped area of each year ([#1022](https://github.com/fplaunchpad/core-stack-backend/issues/1022)).
