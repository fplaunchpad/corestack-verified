# Records of villages, and the figures of watersheds that go with them: the rule in words

For CoRE Stack at revision `d5cdc25d`. Draft of 29 December 2026. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* says what CoRE Stack does. What rests on positions and shapes is in [rule_1.md](rule_1.md). Nothing of it is needed here. [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong.

| Section | Question | Entry | Where the definition comes from |
|---|---|---|---|
| 3 | which record belongs to which village, and how many have one | 348 | only the code |
| 4 | animals of a village | 346 | `livestocks_schema.yaml`; the counts are those of the 20th Livestock Census, 2019 |
| 5 | are the numbers and names of a column allowed | 347 | the settings of the two pipelines |
| 6 | sums, means and counts for a tehsil or district | 349 | only the code |
| 7 | watersheds that are large enough for the land cover on plains and on slopes | 129, what is missing of it | only the code |
| 8 | lowest, highest and mean height | 131, what is missing of it | only the code |

Each section from 3 to 8 is a question of its own, with its own input. All use sections 1, 2 and 9.

## 1. Numbers

Every input and result is a whole number, except for the names and the marks `N` and `none` of section 5. Sums, products and quotients are exact, and a result is rounded once, at the end. **R(a, b)**, for b > 0, is the largest whole number that is at most a / b + 1/2. So a half goes up, also below 0: R(1, 2) = 1, R(-1, 2) = 0, R(-3, 2) = -1.

| Quantity | Unit | Range |
|---|---|---|
| number of a village | | see sections 3, 4 and 6 |
| animals of one kind and sex in a village, section 4 | heads | 0 to 10^7 |
| animals of a village, section 6 | heads | 0 to 10^8 |
| index of a village | millionths | 0 to 1,000,000 |
| people of a village | persons | 0 to 10^8 |
| area of a watershed, and its limit | cm². 1 ha is 100,000,000 and 1 m² is 10,000 | 0 to 10^14 |
| height, in the input | cm | -100,000 to 1,000,000 |
| height, in the results | mm, ten times the cm | |
| coverage | millionths | 0 to 1,000,000 |

## 2. One rule for missing values

**Missing.** `M` = -1,000,000,000,000 stands for a missing value, in inputs and results. Any other number is *known*. 0 is a known value and never stands for a missing one. In section 5 `M` is a mark and not a number, as a column can hold this number.

**Layers.** A layer is *absent*, or it is a list of lines, which can be empty. A line has a key and some fields. The key is the number of a village or a watershed, 1 or more. A line with a key that is not asked for is not used.

**Cell.** The cell of a layer, a key and a field is the first of these that holds:

| Reason | When | Value |
|---|---|---|
| 1, no layer | the layer is absent | `M` |
| 7, no number | the key is `M`, or it is a village below 1 | `M` |
| 2, no line | no line has the key | `M` |
| 3, differ | two lines with the key have different values in the field, where `M` differs from any known value | `M` |
| 4, blank | the lines with the key have `M` in the field | `M` |
| 0, known | otherwise | the value that they have |

So the reasons are looked at in the order 1, 7, 2, 3, 4.

**Figure.** Each figure is a value and a reason. The value is `M` exactly when the reason is not 0. A figure names its cells in an order. If one of them is missing, the figure is `M` with the reason of the first missing one in this order. If all are known, but the figure has no answer, such as a mean with a weight of 0, it is `M` with the reason

- 5, no answer.

Some figures depart from this rule. These are all of them: the lists with gaps below; `quiet` in section 4; the area of section 7, for which one of two cells is enough, and its flags of 0 for a small watershed; the coverage of section 3, which has no cells.

**Lists with gaps.** Some figures are taken over a list of places, and one of these can be missing. Such a figure has the argument `gaps`, and its `n` places are looked at in order. Let `k` be the number of known ones.

- `gaps` = `strict`: if one is missing, the figure is `M`, with the reason of the first missing one, also when the weights add up to 0.
- `gaps` = `skip`: only the known ones count, in the sum and in the divisor. If `k` = 0 and `n` > 0, the figure is `M`, with the reason of the first one.

With `n` = 0 the figure is `M` with reason 5. `k` and `n` are given out with the figure, whatever its reason.

**Examples.** The layer has the lines (key 1, 50), (2, `M`), (3, 7), (3, 8), (4, 6), (4, 6). 2.1: cells of 1, 2, 3, 4, 5: 50; `M` blank; `M` differ; 6; `M` no line. 2.2: village 0, or `M`: `M` no number. 2.3: village `M`, the layer absent: `M` no layer.

## 3. Which record belongs to which village (entry 348)

**Input.** *Rows*: a list, one for each shape on the village map, each a number from -10^9 to 10^9 or `M`. A number below 1 is taken as `M`. *Records*: a layer by village, with `F` fields, 0 to 1,000, a number from -10^18 to 10^18 or `M` in each. The number -10^12 is `M` and so not known.

**Rule.** The state of a row is the first that holds: 1, no layer; 7, no number; 2, no record, when no line has its number; else 0, *matched*. Its values are the cells of its number, field by field. A row can be matched and have values that differ or are blank.

**Answer.** For each row its state, and for each field value and reason. For the rows: how many there are, how many without a number, how many matched, and the coverage R(1,000,000 × matched, rows). For the villages, each different number of a row that is not `M` once: how many, how many matched, and their coverage. How many different keys of the layer are in no row. A coverage is `M` with reason 1 without a layer, else `M` with reason 5 when there are no rows, or no villages. Without a layer the number of such keys is 0.

> **CHOICE, a village with two records.** *Code*: gives two rows, one with each, and the coverage counts both. Here there is one row, and what differs is missing.
>
> **CHOICE, a village in two pieces** has two rows with the same values. *Code*: the same ([#346](https://github.com/fplaunchpad/core-stack-backend/issues/346)). Whoever adds up has to use section 6 with `once`.
>
> **CHOICE, which number.** *Code*: joins the livestock by the number of the census of 2011, and takes the state from another number of the village ([faults](faults.md), 4). Here one number decides both.

**Examples.** Records with one field: (1, 50), (2, `M`), (3, 7), (3, 8), (9, 1).

| | Rows | States and values | Rows, no number, matched, coverage; villages, matched, coverage; unused |
|---|---|---|---|
| 3.1 | 1, 2, 3, 4 | matched 50; matched `M` blank; matched `M` differ; no record | 4, 0, 3, 750,000; 4, 3, 750,000; 1 |
| 3.2 | 1, 1, 4 | matched 50, twice; no record | 3, 0, 2, 666,667; 2, 1, 500,000; 3 |
| 3.3 | 1, `M`, 0, -5 | matched 50; no number, three times | 4, 3, 1, 250,000; 1, 1, 1,000,000; 3 |
| 3.4 | `M` | no number | 1, 1, 0, 0; 0, 0, `M` no answer; 4 |
| 3.5 | none | none | 0, 0, 0, `M` no answer; 0, 0, `M` no answer; 4 |
| 3.6 | 1, `M`, no layer | `M` no layer, twice | 2, 1, 0, `M` no layer; 1, 0, `M` no layer; 0 |
| 3.7 | 1, `M`, an empty layer | no record; no number | 2, 1, 0, 0; 1, 0, 0; 0 |
| 3.8 | none, no layer | none | 0, 0, 0, `M` no layer; 0, 0, `M` no layer; 0 |

## 4. Animals of a village (entry 346)

**Input.** A layer by village with ten counts, in this order: male and female cattle, buffalo, sheep, goats, pigs. A village that is asked for, from 1 to 10^9. `quiet`, 0 or 1.

**Rule.** With `quiet` = 1 a blank count (reason 4) is 0 and known. With `quiet` = 0 it stays missing. The other reasons stay in both. Then eight figures, each the sum of the counts that it names, in the order above: the total of each of the five animals, male and then female; *large*, cattle and buffalo; *small*, sheep, goats and pigs; *all*, the ten.

**Answer.** The eight figures in this order, and how many of the ten counts are known by themselves, before `quiet`.

> **CHOICE, no record.** *Code*: 0 for all totals of a village without a record ([#121](https://github.com/fplaunchpad/core-stack-backend/issues/121)). Here they are missing with both values of `quiet`.
>
> **CHOICE, `quiet`.** *Code*: 1. The script that makes the table writes 0 for an empty count, so a blank should not occur, and a text that is no number, such as `1,200`, counts as 0 as well. We recommend 0.

**Examples.** Counts as male and female of each animal.

| | Input | cattle, buffalo, sheep, goats, pigs; large, small, all; known |
|---|---|---|
| 4.1 | 1 2, 3 4, 5 6, 7 8, 9 10 | 3, 7, 11, 15, 19; 10, 45, 55; 10 |
| 4.2 | the same with female cattle blank, `quiet` 0 | `M` blank, 7, 11, 15, 19; `M` blank, 45, `M` blank; 9 |
| 4.3 | the same, `quiet` 1 | 1, 7, 11, 15, 19; 8, 45, 53; 9 |
| 4.4 | no line, both | eight times `M` no line; 0 |
| 4.5 | all ten blank, `quiet` 1; 0 | eight times 0; eight times `M` blank; 0 known in both |
| 4.6 | two lines, 4.1 and 4.1 with 11 male pigs, both | 3, 7, 11, 15, `M` differ; 10, `M` differ, `M` differ; 9 |
| 4.7 | two lines as in 4.6, both with female cattle blank, `quiet` 0 | `M` blank, 7, 11, 15, `M` differ; `M` blank, `M` differ, `M` blank; 8 |
| 4.8 | no layer | eight times `M` no layer; 0 |
| 4.9 | ten zeros | eight times 0; 10 |

## 5. Are the entries of a column allowed (entry 347)

Two questions, one for a column of numbers and one for a column of names. A column is *absent*, or a list of entries, which can be empty. Nothing is corrected.

**Numbers.** *Input*: a column whose entries are each a number from -10^18 to 10^18, the mark `M` or the mark `N`. `N` is an entry that is there and is no number, such as `1,200` or `many`: whoever reads the file says so. A lower limit `lo` and an upper limit `hi`, each from -10^18 to 10^18 or `none`. Column and limits have one unit. *Rule*: an entry is *missing* when it is `M`, *no number* when it is `N`, *below* when it is less than `lo`, *above* when it is larger than `hi`, else allowed. A limit that is `none` holds nothing back, and an entry at a limit is allowed. *Answer*: `ok`, which is 1 when nothing is no number, below or above, else 0; the number of missing, of no number, of below and of above; and the place of the first entry that is one of the last three, from 1 on, or 0.

**Names.** *Input*: a column whose entries are each a text or `M`, and a list of 1 to 100 allowed names. *Cleaning* a text: each letter A to Z becomes a to z. Each hyphen `-`, underscore, tab, line end and carriage return (the signs 45, 95, 9, 10 and 13) becomes a space. Spaces at both ends go, and several in a row become one. No other sign changes: not a letter with an accent, a long dash or a no-break space. *Rule*: an entry is missing when it is `M`, or when nothing or `no data` is left after cleaning. Otherwise it is the allowed name that is equal to it, both cleaned, or *other*. *Answer*: `ok`, 1 when there is no other; the number of each allowed name, in the order of the list; of missing; of other; and the place of the first other, or 0.

An absent column gives `ok` = `M` with reason 1 and nothing else, in both.

*Code*: `lo` = 0 and no `hi` for the ten counts of animals; `lo` = 0 and `hi` = 1 for the indices of a village; `HIGH`, `MEDIUM`, `LOW` for the classes. The indices are stored to many digits. In a unit of 10^-15, `lo` = 0 and `hi` = 10^15.

> **CHOICE, an absent column.** *Code*: looks only at the columns that are there, so an absent one is not reported.
>
> **CHOICE, spelling.** *Code*: makes the letters large and changes nothing else, so ` High` is not allowed.
>
> **CHOICE, what follows.** *Code*: lists the columns with a fault and goes on: a count of -5 is reported and added up.

**Examples.** 5.1: `lo` 0, `hi` 10^15, entries 0, 10^15, 10^15 + 1, -1, `M`, `N`: `ok` 0; 1 missing, 1 no number, 1 below, 1 above, first 3. 5.2: `lo` 0, `hi` `none`, entries 0, 10^18, `M`: `ok` 1; 1, 0, 0, 0; 0. 5.3: no entries: `ok` 1, four times 0, 0. 5.4: absent: `M` no layer. 5.5: `lo` 2, `hi` 1: *Argument*, also when absent. `lo` = `hi` = 1 with 1, 2: `ok` 0, 1 above, first 2. 5.6: names `HIGH`, `MEDIUM`, `LOW`; entries `high`, ` High_`, `LOW`, `Very High`, `M`, an empty text, `No-Data`, `none`: `ok` 0; 2, 0, 1; 3 missing; 2 other, first 4. 5.7: a no-break space after `High`: other. 5.8: names `high`, `HIGH`: *Argument*; `--`: *Argument*. 5.9: both limits `none`, entry `N`: `ok` 0, first 1. 5.10: the entry -10^12 with `lo` = `none`: allowed, not missing.

## 6. A summary for each group (entry 349)

**Input.** *Rows*: a list, each the number of a village as in section 3, and a group from 1 to 10^9 or `M`. A group is a tehsil, a district or a state. *Records*: a layer by village with four fields: `a`, its animals; `x`, an index; `p`, its people; `c`, a class, 1 high, 2 medium, 3 low. `repeat` = `once` or `each`, `gaps` = `skip` or `strict`, `weigh` = `equal` or `people`.

**Rule.** For each different group, the smallest number first and `M` last:

1. Its *places* are its rows in their order. With `once`, a row whose village has a number that an earlier row of the same group has is left out. Rows without a number all stay.
2. The *animals* are the sum of the cells `a` over the places, a list with gaps.
3. The *mean* index is a list with gaps too. With `equal` a place is the cell `x`, and the mean is R(sum of `x`, `k`). With `people` a place is the figure that names `x` and then `p`, and the mean is R(sum of `x` × `p`, sum of `p`), over the places that count. When this sum of `p` is 0, it is `M` with reason 5.
4. The classes: how many places have the cell `c` 1, 2 and 3, and how many have it missing, for whatever reason. The four add up to `n`.

**Answer.** For each group: its number; its rows; its places `n`; how many of these are matched, by section 3; animals with `k`; mean with its own `k`; the four numbers of classes. No rows give no group.

> **CHOICE, `repeat`.** *Code*: `each`, so a village in two pieces adds its animals twice. We recommend `once`.
>
> **CHOICE, `gaps`.** *Code*: `skip` for the mean, and for animals a missing number is 0. So a group without any record has 0 animals. We recommend `skip`, with `k` and `n` beside it.
>
> **CHOICE, `weigh`.** *Code*: `equal`. A hamlet of 40 people then counts as much as a village of 4,000. That answers "how is the average village", and `people` "how does the average person live". We recommend `people` for a tehsil.
>
> The two functions of the code that do this are not called by anything (boundary).

**Examples.** Records, `a x p c`: village 1: 10, 200,000, 100, 1. Village 2: 20, 600,000, 300, 3. Village 3: `M`, 900,000, `M`, `M`. Village 4: 5, `M`, 0, 2. Answers: rows, places, matched; animals, `k`; mean, `k`; classes 1, 2, 3, missing.

| | Rows | Arguments | Answer |
|---|---|---|---|
| 6.1 | 1, 2 in group 7 | any | 2, 2, 2; 30, 2; 400,000, 2 with `equal`, 500,000, 2 with `people`; 1, 0, 1, 0 |
| 6.2 | 1, 1, 2 in 7 | `once`; `each`, both `equal`, `skip` | 3, 2, 2; 30, 2; 400,000, 2; 1, 0, 1, 0. With `each` 3, 3, 3; 40, 3; 333,333, 3; 2, 0, 1, 0 |
| 6.3 | 1, 3, 8 in 7 | `skip`, `equal` | 3, 3, 2; 10, 1; 550,000, 2; 1, 0, 0, 2 |
| 6.4 | the same | `strict`, `equal`; `people` | 3, 3, 2; `M` blank, 1; `M` no line, 2; 1, 0, 0, 2. With `people` the mean is `M` blank, 1 |
| 6.5 | 4 in 7 | `skip`, `equal`; `people` | 1, 1, 1; 5, 1; `M` blank, 0; 0, 1, 0, 0. The same with `people` |
| 6.6 | `M`, 0, 1 in 7 | `once`, `skip`, `equal` | 3, 3, 1; 10, 1; 200,000, 1; 1, 0, 0, 2 |
| 6.7 | 1 in `M`, 1 in 9, 2 in 7 | `once` | three groups in the order 7, 9, `M`, and village 1 in two of them |
| 6.8 | 1 in 7, no layer | `skip` | 1, 1, 0; `M` no layer, 0; `M` no layer, 0; 0, 0, 0, 1 |
| 6.9 | a village with `x` 500,000 and `p` 0 alone | `people` | mean `M` no answer, `k` 1 |

## 7. Watersheds that are large enough (entry 129)

The labels of land cover on plains and on slopes are given to watersheds above a limit of area, by the terrain. The labels, and the terrain labels, are proved in [native/terrain](../../../native/terrain/README.md), and the zone of a study area in [native/overlaps](../../../native/overlaps/README.md). Here is only who gets a label, with the area from a layer.

**Input.** `W`, the watersheds are 1 to `W`. *Areas*: a layer by watershed with `own`, the area that the layer of watersheds states, and `shape`, the area of the outline, both in cm². *Terrain*: a layer by watershed with `label`, 0 broad slopes and hills, 1 mostly plains, 2 mostly hills and valleys, 3 broad plains and slopes. `from` = `own`, `shape`, `each` or `column`. `least`, an area from 0 to 10^14 cm². *Code*: 40,000,000,000 (400 ha).

**Rule.** For each watershed:

1. The *area* is the cell `own` with `own`, and the cell `shape` with `shape`. With `each` it is the cell `own` if that is known, else the cell `shape`, with the reason of `shape` when both are missing. With `column` it is the cell `own` for all watersheds if at least one of 1 to `W` has a cell `own` with reason 0, else the cell `shape` for all. So lines that differ do not count as known.
2. If the area is missing, both flags are `M` with its reason. If it is at most `least`, both are 0, whatever the terrain is.
3. Otherwise the flags name the cell `label`. *Plains* is 1 for the labels 0, 1 and 3, else 0. *Slopes* is 1 for 0 and 3, else 0.

**Answer.** For each watershed the area and the two flags, each with its reason.

> **CHOICE, `from`.** *Code*: `column` in the local version, `shape` on Earth Engine. With `column` a single known number turns off the outline for all, and a watershed with a blank is dropped without a message. We recommend `each`.
>
> **CHOICE, the limit** is only in the code. A watershed of exactly 400 ha is too small. *Code*: the same.

**Examples**, areas in ha, `least` 400 ha. `own`: 500, `M`, 400, no line. `shape`: 480, 450, 401, no line. Labels: 0, 1, 2, 3.

| | `from` | Areas | Plains | Slopes |
|---|---|---|---|---|
| 7.1 | `each` | 500, 450, 400, `M` no line | 1, 1, 0, `M` no line | 1, 0, 0, `M` no line |
| 7.2 | `column` | 500, `M` blank, 400, `M` no line | 1, `M` blank, 0, `M` no line | 1, `M` blank, 0, `M` no line |
| 7.3 | `shape` | 480, 450, 401, `M` no line | 1, 1, 0, `M` no line | 1, 0, 0, `M` no line |
| 7.4 | `column`, all `own` are `M` or have no line | as `shape` | | |

7.5: 400 ha and 1 cm² with label 3: 1, 1. 7.6: 300 ha, no layer of terrain: 0, 0. 500 ha: `M` no layer for both. 7.7: 500 ha, label blank: `M` blank for both. 7.8: `each` or `column`, one watershed with two lines, `own` 500 and 600 and `shape` 480 in both: 480. 7.9: 400 ha with label 3: 0, 0.

## 8. Lowest, highest and mean height (entry 131)

**Input.** The heights of the pixels of one watershed, a list of 0 to 10^9 numbers in cm, each known or `M`, or an *absent* map. `gaps` = `skip` or `strict`. Which pixels are in a watershed is [native/outline](../../../native/outline/README.md), and their number and sum are proved in [native/landforms](../../../native/landforms/README.md).

**Rule.** Lowest, highest and mean are lists with gaps over the pixels, where a missing pixel has reason 4. In mm: 10 × the smallest known height, 10 × the largest, and R(10 × sum of the known, `k`). An absent map gives `M` with reason 1 for all three, and `k` = `n` = 0.

> **CHOICE, a pixel is in or out** by its centre, and all count the same. *Code*: the same in the local version. Earth Engine gives a pixel at the edge the weight of its part inside, for the mean only.
>
> **CHOICE, `gaps`.** *Code*: `skip`, without `k` and `n`. We recommend it.

**Examples**, `skip` unless said. 8.1: 70,025, 70,075, `M`, 71,050 cm: 700,250, 710,500 and 703,833 mm, 3 of 4 (703,833.3). With `strict` three times `M` blank, 3 of 4. 8.2: no pixel: `M` no answer, 0 of 0. 8.3: only `M`, `M`: `M` blank, 0 of 2. 8.4: -5, 4: -50, 40 and -5 mm. 8.5: twenty pixels, one of 1 cm and the others 0: 0, 10 and 1 mm, as 0.5 goes up. One of -1 cm: -10, 0 and 0 mm. 8.6: absent: `M` no layer, 0 of 0.

## 9. What is refused

A question is refused as a whole, with the first reason that holds, and gives no figures. Each section is one question, and in section 5 numbers and names are two. All its inputs are looked at. That includes lines that are not used, and arguments and values that play no part in the answer. The inputs of other sections are not looked at. An argument that is not a whole number where one is asked for is *Argument*, and such a value is *Range*.

1. *Argument*: an argument that is not one of those named; the village of section 4 not from 1 to 10^9; `F` not from 0 to 1,000; `lo` or `hi` out of its range, or `lo` above `hi`; not 1 to 100 allowed names, one of them that is missing by the rule for entries, or two that are equal after cleaning; `W` not from 1 to 100,000; `least` not from 0 to 10^14.
2. *Size*: a layer, a list of rows or a column with more than 10,000,000 lines, or more than 10^9 heights; a line of section 3 without `F` fields; a text of section 5 with more than 1,000 characters before cleaning, also an allowed name.
3. *Range*: a key not from 1 to 10^9; a number of a village that is known and not from -10^9 to 10^9; a group that is known and not from 1 to 10^9; a known value outside the range of section 1 or of its section; a class or a label that is known and not one of those named.

**Examples.** An area of 10^14 is taken, 10^14 + 1 or -1 is *Range*, also with `from` = `shape` and in the field `own`. `least` = -1 with an area of -1: *Argument*. In section 4 a count of -1 in the line of another village: *Range*. In section 6 people of -1 with `weigh` = `equal`: *Range*. A group 0: *Range*, and a village 0: taken, without a number. The key 0 in a layer: *Range*. `gaps` = `none`: *Argument*. `W` = 0: *Argument*. In section 5 `hi` = 10^18 + 1: *Argument*, and an entry of 10^18 + 1: *Range*. `lo` = 2, `hi` = 1 and an entry out of range: *Argument*. An allowed name of 1,001 spaces: *Argument*, one of 1,001 letters: *Size*.

## 10. What a reader of the figures has to look at

1. **Matched is not right.** The number was found, no more. If the map uses the numbers of one census and the table those of another office, a number can belong to another village, and the animals of a place 300 km away are shown with the state "matched". Compare the names of some villages ([#491](https://github.com/fplaunchpad/core-stack-backend/issues/491)).
2. **Coverage counts villages, not people.** With 95 of 100 villages matched, the five others can be the towns. The other way round, rows without a number lower the coverage of the rows only (see 16).
3. **Animals are heads.** A buffalo and a goat count the same in *all*, though the one eats many times as much as the other. For fodder or water a sum with weights is needed. Poultry, horses, donkeys and camels are not in it, so *all* is not all.
4. **A herd that moves** is counted where it stood in the days of the census of 2019. A village of herders can have 0, and one on their way thousands.
5. **0 animals and no record** look alike on a map with one colour for "low". Only the reason tells.
6. **Allowed is not plausible.** 9,000,000 cows in one village pass section 5, and so does an index of 0 for a village where nobody was asked.
7. **High, medium and low are relative.** They come from groups that were formed over all of India in 2020. In a poor district all villages can be low, and the counts then do not say where to begin. A class can also change when villages elsewhere change.
8. **The mean of an index that is a mean itself.** 0.5 for a tehsil can be all villages at 0.5, or half at 0 and half at 1. The counts of classes beside it show which.
9. **`skip` in a sum gives too little, in a mean another village.** 30 animals from 2 of 40 villages is not a tehsil with few animals. `k` and `n` tell.
10. **A small watershed has no label, not "no plains".** Below 400 ha a watershed gets 0 for both flags. At the border of a tehsil a watershed that was cut can fall below the limit in one tehsil and not in the next, and disappears from the map there.
11. **The stated area and the outline** can belong to different versions. In Chintamani the stated one is 0.37% larger, which only matters at the limit.
12. **The lowest and the highest height are single pixels.** One wrong pixel, a tower or a quarry changes the relief of a watershed by tens of metres. The mean hardly moves.
13. **A tiny watershed can hold no centre of a pixel.** It has no height, though it is not flat and not missing on the map.
14. **A town can vanish.** In the map of Chintamani the number of the town has 32 records: one of 76,068 people for the whole town, and 31 for its parts that add up to the same. They differ, so the town has no figure, though it counts as matched. The mean by people then leaves out most of the town's people. Keep one record for each number first ([#603](https://github.com/fplaunchpad/core-stack-backend/issues/603)).
15. **An index of 0 can stand for "no data".** In the same map 167 of the 337 other villages with a number have 0 in all 15 columns of the index, for each year, and the rest have 7 to 11 in ADI_2019. Such a 0 has to be a blank before it comes here, or it pulls the mean to about half.
16. **`k` of `n` counts rows without a number too.** 68 shapes of that map have no number. All have the name of a place, and 0 in every other number too, so their 0 people means "no data" and not that nobody lives there. The coverage of villages leaves them out and is 100% all the same.
17. **A village in two tehsils counts in both.** The sums of the tehsils can then be more than the sum of the district.
18. **A mark for "no facility", such as -1, is a number here.** It has to be a blank before it comes here, or it is a distance of -1.
19. **With `quiet` = 1 blanks count as 0 animals.** A village with ten blanks then has 0 animals with the reason *known*, and in a group it counts as a known one. Points 5 and 9 do not help there. Only the count of known values in section 4 shows it.
20. **A column that is all blank passes section 5.** Nothing in it is wrong, and nothing is in it.
21. **A blank can become the best score in what follows.** CoRE Stack reads a blank as 0, and "1 less the share of anaemic women" is then 1 ([#345](https://github.com/fplaunchpad/core-stack-backend/issues/345)).
