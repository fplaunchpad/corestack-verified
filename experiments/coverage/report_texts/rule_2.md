# The figures in the texts of the village and planning reports: the rule in words

For `dpr` and `stats_generator` of CoRE Stack at revision `d5cdc25d`. Draft of 29 December 2026. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* says what CoRE Stack does. A sentence of a report is a calculation up to the figure or the word that is chosen: how the sentence goes on is not part of the rule. [boundary_2.md](boundary_2.md) says what is covered and which figures a proved program gives already, [faults_2.md](faults_2.md) what looks wrong. The texts of the watershed and tehsil reports are in `rule_1.md`. Nothing of it is needed here.

| Section | Question | Entry | Where the definition comes from |
|---|---|---|---|
| 3 | year and kind of an employment work | 289, what is missing | only the code |
| 4 | sum of a season | 292, what is missing | the months of the seasons are those of the code |
| 5 | villages where two groups are many, and their people | 318 | only the code, also the limits |
| 6 | villages of the watersheds that are marked | 319, the way back | only the code |
| 7 | is a watershed good for fish | 320, what is missing | only the code |
| 8 | class and score, from a name or a number | 321, 324 | only the code |
| 9 | class of the distances to schools | 322, what is missing | only the code |
| 10 | which records belong to one settlement | 326, what is missing | only the code |
| 11 | shares, and what is left | 327 | only the code |
| 12 | number of stress patterns of a watershed | 328 | only the code |
| 13 | one group or several in a settlement | 329 | only the code |
| 14 | hectares to acres and to km² | 330, 328 | the acre of 1959, 0.9144 m to the yard |
| 15 | works by status | 331 | the API guide of CoRE Stack |

Each section is a question of its own, with its own input. All use sections 1, 2 and 16.

## 1. Numbers and texts

Every input and result is a whole number, except for texts and dates. Sums, products and quotients are exact, and a result is rounded once, at the end. **R(a, b)**, for b > 0 and where a can be an exact fraction, is the largest whole number that is at most a / b + 1/2. So a half goes up, also below 0: R(1, 2) = 1, R(-1, 2) = 0, R(-3, 2) = -1. Every decision is made on the exact numbers, before anything is rounded.

| Quantity | Unit | Range |
|---|---|---|
| people of a village, also of one group | persons | 0 to 10^8 |
| rain and other water of a period, section 4 | thousandths of a mm | -10^9 to 10^9 |
| share, and limit of a share, sections 7 and 11 | millionths. 10,000 is 1% | 0 to 1,000,000 |
| limit of a share of people, section 5 | hundredths of a percent. 100 is 1% | 0 to 10,000 |
| number that gets a class, and its limits, section 8 | the caller's, one for all | 0 to 10^9 |
| score | hundredths. 100 is 1.00 | in results |
| distance, and its limits | m. 1,000 is 1 km | 0 to 20,015,114 |
| households of one group | households | 0 to 10^7 |
| area, section 14 | m². 10,000 is 1 ha | 0 to 10^11 |
| number of a watershed | | 1 to `W`, and `W` from 1 to 100,000 |
| number of a village or a pattern | | as its section says |

**Texts.** A text is a list of Unicode characters, 0 to 1,000 of them. *Cleaning* a text is this, in this order. Each letter A to Z becomes a to z. Each hyphen `-`, underscore, tab, line end and carriage return (the signs 45, 95, 9, 10 and 13) becomes a space. Spaces at both ends go, and several in a row become one. No other sign changes: not a letter with an accent, a letter of another script, a long dash or a no-break space.

## 2. One rule for missing values

**Missing.** `M` = -1,000,000,000,000 stands for a missing number, in inputs and results. For a text or a date it is a mark. Any other number is *known*. 0 is a known value and never stands for a missing one.

**Layers.** A layer is *absent*, or it is a list of lines, which can be empty. A line has a key and some fields. The key is the number of a village or a watershed. A line with a key that is not asked for is not used.

**Cell.** The cell of a layer, a key and a field is the first of these that holds:

| Reason | When | Value |
|---|---|---|
| 1, no layer | the layer is absent | `M` |
| 2, no line | no line has the key | `M` |
| 3, differ | two lines with the key have different values in the field, where `M` differs from any known value | `M` |
| 4, blank | the lines with the key have `M` in the field | `M` |
| 0, known | otherwise | the value that they have |

A field can hold a list of numbers. Two lists are the same when they have the same entries in the same order, as they stand in the input, before any entry is left out: [11] and [11, 0] differ.

**Figure.** Each figure is a value and a reason. The value is `M` exactly when the reason is not 0. A figure names its inputs in an order: cells, or plain values, whose reason is 4 when they are `M`. If one of them is missing, the figure is `M` with the reason of the first missing one in this order. If all are known, but the figure has no answer, such as a share of 0 people, it is `M` with the reason 5, no answer. Reason 6 is a text that is not in a list of names.

**Lists with gaps.** Such a figure has the argument `gaps`, and its `n` places are looked at in order. Let `k` be the number of known ones.

- `gaps` = `strict`: if one is missing, the figure is `M`, with the reason of the first missing one.
- `gaps` = `skip`: only the known ones count. If `k` = 0 and `n` > 0, the figure is `M`, with the reason of the first one.

With `n` = 0 the figure is `M` with reason 5. `k` and `n` are given out with the figure, whatever its reason. **CHOICE, `gaps`**: we recommend `skip`, with `k` and `n` shown.

The first missing one counts, whatever its reason: the order of the table is within one cell and not between cells.

**Departures.** These are all, beside `gaps` = `skip`: in section 3 a missing kind is kind 0; in section 6 a watershed without a known list is counted apart and is no missing place; in section 8 with `use` = `either` a blank name leads to the number; in section 13 two groups that are there are enough; in section 15 missing statuses are counted. Everywhere else one missing input makes the figure missing, also when the others would settle it.

**Examples.** 2.1: the lines (key 1, 50), (2, `M`), (3, 7), (3, 8), (4, 6), (4, 6), (6, 5), (6, 5), (6, 9): the cells of 1 to 6 are 50; `M` blank; `M` differ; 6; `M` no line; `M` differ. 2.2: with an absent layer all six are `M` no layer, and with an empty one `M` no line.

## 3. Year and kind of an employment work (entry 289)

What region holds the work, and the counts by region, year and kind, are proved elsewhere (boundary). Here are the two things that they take as given.

**Input.** A list of works, each with a *stamp* and a *kind*, both a text or `M`.

**The year.** Spaces (sign 32) at both ends of the stamp are dropped. If the stamp is `M` or nothing is left: `M`, blank. Then the stamp has to begin with one of these forms. `D` is one or two digits, a digit is 0 to 9 (signs 48 to 57), and `YYYY` is four digits.

- a: `YYYY-D-D` or `YYYY/D/D`: year, month, day. Behind it the stamp ends, or a space or a `T` follows.
- b: `D-D-YYYY` or `D-D-YY`: day, month, year. Behind it the stamp ends or a space follows.
- c: `D-MMM-YYYY` or `D-MMM-YY`, where MMM is `jan`, `feb`, `mar`, `apr`, `may`, `jun`, `jul`, `aug`, `sep`, `oct`, `nov` or `dec` in small or large letters, also mixed: as b.

The `T` is a large one only. Only spaces are dropped at the ends, and the stamp is not cleaned: a tab alone is not blank, and a tab behind a date fits no form, so both have reason 6. `19-07-05` has form b and is 19 July 2005.

Two digits of a year stand for 2000 to 2099. What follows the space or the `T` is not looked at. If no form fits, the year is not from 1900 to 2200, the month is not from 1 to 12, or the month of this year has no such day (29 February only in leap years: divisible by 4, and not by 100 unless by 400): `M` with reason 6. Else it is the calendar year of the date.

**The kind.** The text, cleaned, is one of these, or the kind is 0. `M` gives 0 too. So it is never missing.

| Kind | Text, cleaned |
|---|---|
| 1 soil and water conservation | `swc landscape level impact` |
| 2 land restoration | `agri impact hh, community` |
| 3 plantations | `plantation` |
| 4 irrigation on farms | `irrigation site level impact` |
| 5 other farm works | `irrigation site level non rwh` |
| 6 off-farm livelihood | `household livelihood` |
| 7 community assets | `others hh, community` |

> **CHOICE, a stamp without a clock.** *Code*: for watersheds a stamp needs a clock time and one of 13 forms, for villages nearly any date will do. So `2019-07-05` counts for the village and not for the watershed. Here both get one year.
>
> **CHOICE, two digits.** *Code*, watersheds: 69 to 99 are 1969 to 1999. No employment work is so old.
>
> **CHOICE, spelling.** *Code*: exact, and the two sheets differ by one space in kind 2 ([#80](https://github.com/fplaunchpad/core-stack-backend/issues/80)). Kind 0 is the caller's to keep apart, count as 7 or leave out ([#83](https://github.com/fplaunchpad/core-stack-backend/issues/83)).

**Examples.** 3.1: `2019-07-05 12:04:33.44`, `05-Jul-19 12:04:33`, `5-7-2019`, `2019/7/5`, ` 2019-07-05T10:48:10.5 `: 2019 for all. 3.2: `M`, an empty text, three spaces: `M` blank. 3.3: `29-02-2020` 2020; `29-02-2019`, `29-02-1900` `M` 6. 3.4: `2200-12-31` 2200; `2201-01-01` and `1899-12-31` `M` 6; `1900-1-1` 1900. 3.5: `05-Jul-2019T10:00`, `2019-07-055`, `19/07/05`, `05-July-19`, `2019`, `05-13-2019` `M` 6. 3.6: `01-01-99` 2099. 3.7: kinds `Agri Impact - HH,  Community` 2, `PLANTATION ` 3, `Un Identified` 0, `M` 0, `Agri Impact - HH,Community` 0.

## 4. Sum of a season (entry 292)

One question is for one watershed and one quantity: rain, evapotranspiration, runoff, or the change of storage.

**Input.** *Periods*: a list of 0 to 10,000, oldest first, each with its first day, a date from 1 January 1900 to 31 December 2201, its length in days, 1 to 31, and its value or `M`. Each begins after the last day of the one before. Gaps between them are allowed. `from` and `to`, years with 1900 ≤ `from` ≤ `to` ≤ 2200 and at most 100 of them. `put` = `start` or `days`. `take` = `sum` or `last`. `gaps`.

**Seasons.** Year y goes from 1 July y to 30 June y + 1. *Kharif*: 1 July to 31 October y. *Rabi*: 1 November y to the last day of February y + 1. *Zaid*: 1 March to 30 June y + 1. They have 123, 120 or 121, and 122 days.

**Rule.** For each year from `from` to `to` and each of the three seasons, in this order:

1. With `take` = `sum` and `put` = `start`, the *places* are the periods whose first day is in the season, and the figure is the sum of their values. With `put` = `days`, the places are the periods that have at least one day in the season, and each gives value × (its days in the season) / (its length). The sum of these fractions is rounded once, R(sum, 1).
2. With `take` = `last` the places are the periods whose first day is in the season, with both values of `put`, and the figure is the value of the last place that counts.
3. Each is a list with gaps. Beside `k` and `n` stand the days of the season that lie in a period with a known value, and the days that the season has. This number of days does not depend on `put` or `take`, so a season with no places can have days.

`strict` looks at the periods that are there, and not at days without a period: the days tell.

> **CHOICE, `put`.** *Code*: `start`. Its periods run on in steps of 14 days from 1 July 2017, so from 2018 on one begins at the end of June and its rain goes to zaid ([#70](https://github.com/fplaunchpad/core-stack-backend/issues/70)). In Chintamani the mean kharif rain of 2020 is 649 mm with `start` and 792 mm with `days`, and that of 2025 is 897 and 833. We recommend `days`, which supposes that the rain falls evenly over the period.
>
> **CHOICE, `take`.** *Code*: `sum`, also for the storage since the start, `G`, which is a running total already ([#72](https://github.com/fplaunchpad/core-stack-backend/issues/72)). `last` is for `G`.
>
> **CHOICE, a season without a period.** *Code*: 0.00 mm ([#74](https://github.com/fplaunchpad/core-stack-backend/issues/74)). Here it is missing.

**Examples.** Values in mm. Periods: 30 June 2020, 14 days, 140; 14 July 2020, 14 days, 14; 25 October 2020, 14 days, `M`. `from` = 2019, `to` = 2020. Only seasons with a place are listed; all others are `M` no answer, 0 of 0, with 0 days here.

| | Question | Answer: figure, `k` of `n`, days of the season |
|---|---|---|
| 4.1 | `sum`, `start`, `skip` | zaid 2019: 140, 1 of 1, 1 of 122. Kharif 2020: 14, 1 of 2, 27 of 123 |
| 4.2 | `sum`, `days`, `skip` | zaid 2019: 10, 1 of 1, 1. Kharif 2020: 144, 2 of 3, 27. Rabi 2020: `M` blank, 0 of 1, 0 of 120 |
| 4.3 | `sum`, `days`, `strict` | as 4.2, but kharif 2020 `M` blank, 2 of 3, 27 |
| 4.4 | `last`, `skip`; `strict` | zaid 2019: 140 with both. Kharif 2020: 14; `M` blank; 1 of 2 with both |

4.5: one period from 28 February 2020 of 3 days with 0.001 mm, `days`: rabi 2019 has two of its days, 0.67 thousandths, so 0.001, and zaid 2019 one, 0.33, so 0. Rabi 2019 has 121 days. 4.6: a period of 2 days from 30 June with -0.001 mm, `days`: -0.5 goes up, so 0 in both seasons. 4.7: a second period that begins on the last day of the first: *Range*. On the day after: taken. 4.8: no periods: all `M` no answer. 4.9: one period of 14 days from 30 June 2020, `start`: kharif 2020 is `M` no answer, 0 of 0, with 13 of 123 days.

## 5. Villages where two groups are many (entry 318)

**Input.** *Census*: a layer by village with `p`, all people, `a` and `b`, the people of two groups, in the code those of Scheduled Castes and Scheduled Tribes. *Rows*: a list of 0 to 10,000,000 numbers of villages, each from -10^9 to 10^9 or `M`. Keys of the layer are from 1 to 10^9. Limits `la` and `lb`, in the code 1,700 and 3,300. `need` = `both` or `one`. `gaps`.

**Rule.**

1. A row below 1 or `M` has no number and is left out. A number that comes again counts once, where it stands first. The rest are the villages.
2. For a village: names `p`, `a`, `b` in this order. If all are known and `p` = 0 or `a` + `b` > `p`: no answer. Else `A` = 1 when 10,000 · `a` > `la` · `p`, `B` = 1 when 10,000 · `b` > `lb` · `p`, and else 0. Its *level* is `A` + `B`, and the figure is this level. The village is *marked* when the level is 2, with `need` = `one` when it is 1 or 2.
3. For all villages together, each a list with gaps over them: how many are marked, their people `p`, those of the first group, those of the second, and the others, `p` - `a` - `b`. No village marked gives five times 0.

**Answer.** The number of rows without a number. For each village its number and its level. The five figures of step 3, with `k` and `n` once.

> **CHOICE, `need`.** *Code*: `both` for the count and the people, and half the colour for one. A village cannot often have both. The pattern list takes a watershed with one village above each limit ([#449](https://github.com/fplaunchpad/core-stack-backend/issues/449)).
>
> **CHOICE, the limits.** Only in the code. A share of exactly the limit does not pass. *Code*: the same.
>
> **CHOICE, one blank count** makes the village missing. *Code*: a blank share does not pass, and its people are then among the others.
>
> **CHOICE, people and not percent.** *Code*: makes people from people × percent / 100, with percent in floating point. That is the count again. The people of a town are counted twice there ([#603](https://github.com/fplaunchpad/core-stack-backend/issues/603)).

**Examples.** Census, `p a b`: 1: 1,000 170 330. 2: 1,000 171 331. 3: 1,000 400 0. 4: 0 0 0. 5: 1,000 `M` 400. 6: 100 60 50. `gaps` = `skip`.

| | Rows | `need` | Answer |
|---|---|---|---|
| 5.1 | 1, 2, 3 | `both`; `one` | levels 0, 2, 1. Marked 1 with 1,000: 171, 331, 498; 2 with 2,000: 571, 331, 1,098. 3 of 3 |
| 5.2 | 2, 2, `M`, 0, 4 | `both` | 2 without a number. Levels 2, `M` no answer. 1 with 1,000: 171, 331, 498. 1 of 2 |
| 5.3 | 5, 6, 7 | `both` | `M` blank, `M` no answer, `M` no line. Five times `M` blank, 0 of 3 |
| 5.4 | 1 | `both` | level 0; 0, 0, 0, 0, 0; 1 of 1 |
| 5.5 | 2, 6; `strict` | `both` | levels 2, `M` no answer. Five times `M` no answer, 1 of 2 |
| 5.6 | none, or only `M` | `both` | five times `M` no answer, 0 of 0 |

5.7: a village with 0 people and `b` blank: `M` blank, as a missing input comes before "no answer". 5.8: the lines (8: 1,000 400 400) twice are one village; with 401 in the second line it is `M` differ. 5.9: census absent, rows 1: `M` no layer throughout, 0 of 1. 5.10: `la` = 0 and `a` = 0: `A` = 0. `la` = 10,000: `A` is 0 for every village.

## 6. The villages of marked watersheds (entry 319)

From villages to a watershed, "at least one of its villages passes", is proved (boundary). This is the way back.

**Input.** `W`. *Lists*: a layer by watershed with the list of its villages, one field that can be `M`. An entry below 1, and with it `M`, is no village. *Marks*: a layer by watershed with `m`, 0, 1 or `M`. *Villages*: the numbers that are asked for, each from 1 to 10^9 and all different. `gaps`.

**Rule.** For each village asked for, the places are the watersheds from 1 to `W` whose list is known and has the village, by growing number, each once. The figure is the largest `m` over the places, a list with gaps. So it is 1 when a watershed that counts is marked. With `strict` one missing mark makes it `M`, also beside a 1.

**Answer.** For each village its figure with `k` and `n`. How many villages have 1, 0 and `M`: the three add up to the number asked for. How many of the watersheds have no known list.

> **CHOICE, one watershed is enough**, however small the common part. *Code*: the same, for "fewer than 100 works". A village of 400 works then reads as one of few, when it touches a watershed with 99.
>
> **CHOICE, a watershed without a mark.** *Code*: not marked, though its line can be lacking because it has no works at all ([#447](https://github.com/fplaunchpad/core-stack-backend/issues/447)). [native/villages](../../../native/villages/README.md) gives every watershed its mark, `low`.
>
> **CHOICE, villages that nobody asked for.** *Code*: counts them too, so that "villages marked" can be more than all villages. Here they have no effect.

**Examples.** `W` = 4. Lists: 1: 11, 12. 2: 12, 12, 0. 3: 13, 99. 4 has no line. Marks: 1: 1. 2: 0. 3 has no line. Villages 11, 12, 13, 14.

6.1, `skip`: 11: 1, 1 of 1. 12: 1, 2 of 2. 13: `M` no line, 0 of 1. 14: `M` no answer, 0 of 0. Numbers 2, 0, 2. One watershed without a list. 6.2, a mark `M` for 2: with `skip` 12 is 1, 1 of 2; with `strict` `M` blank, 1 of 2. 6.3, lists absent: all `M` no answer, 0 of 0, and 4 watersheds without a list. 6.4, marks absent: 11 `M` no layer, 0 of 1; 12 the same, 0 of 2. 6.5, a second line for watershed 1 with 12, 11: its list is `M` differ, so 11 is `M` no answer, and 12 is 0, 1 of 1. 6.6: `W` = 2, village 11 in list 1 with mark 1, no line for 2, `strict`: 1, 1 of 1, and one watershed without a list.

## 7. Good for fish (entry 320)

**Input.** For one watershed: `r` and `z`, the mean shares of the water of the year that is still there in rabi and in zaid, each a share or `M`. `t`, the trend of the yearly water area: -1 falling, 0 none, 1 rising, or `M`. A limit `l`, in the code 300,000. All three are proved figures (boundary).

**Rule.** Names `r`, `z`, `t`. The score is 34 when `r` > `l`, else 0, and 33 more when `z` > `l`, and 33 more when `t` is not -1. The flag is 1 when all three hold, else 0. So the score is 100 exactly when the flag is 1.

> **CHOICE, few years.** *Code*: with fewer than three known years the water counts as not falling, and with three or four the test can never find a fall. The proved trend is `M` below five years, and so is the answer here.
>
> **CHOICE, a watershed without water bodies.** *Code*: score 0. Here `r` and `z` are `M`.
>
> **CHOICE, the limit and the weights** are only in the code. It takes the same 30 percent for both seasons.

**Examples**, `l` = 300,000. 7.1: 300,001, 300,001, 0: 100, 1. 7.2: 300,000, 300,001, 1: 66, 0. 7.3: 300,001, 300,000, 0: 67, 0. 7.4: 300,001, 300,001, -1: 67, 0. 7.5: 0, 0, -1: 0, 0. 7.6: `M`, 0, -1, or 0, `M`, -1, or 0, 0, `M`: both `M` blank, though the flag could not be 1. 7.7: `l` = 1,000,000: no share is above it.

## 8. Class and score (entries 321 and 324)

**Input.** A list of lines, each with a *name*, a text or `M`, and a *number* `v` or `M`. `use` = `name`, `number` or `either`. Limits `low` ≤ `high`. `top` = `in` or `out`.

**Rule.** Only the names of this section count: `NA` is a wrong name here, though section 10 takes it as none. The class is 1 high (green), 2 medium (yellow) or 3 low (red). The score is 100, 66 or 33.

1. *By name*: cleaned, `high` 1, `medium` 2, `low` 3. `M`, nothing left or `no data`: `M` blank. Any other: `M` with reason 6.
2. *By number*: `M` when `v` is `M`. 3 when `v` < `low`. Else 1 when `v` > `high`, and with `top` = `in` also when `v` = `high`. Else 2.
3. With `name` the class is that by name, with `number` that by number. With `either` it is that by name, unless this is blank, and then that by number. A name with reason 6 stays so.

**Answer.** For each line class, reason and score, `M` when the class is.

| Used for | `use` | `low`, `high`, `top` |
|---|---|---|
| a topic of the village survey | `name` | no effect |
| irrigation, index in millionths | `either` | 330,000, 660,000, `out` |
| employment works of all years | `number` | 100, 300, `in` |

> **CHOICE, no name.** *Code*: red, "Low", 0.33, for a blank and for any other word ([#461](https://github.com/fplaunchpad/core-stack-backend/issues/461)). Here it is missing.
>
> **CHOICE, no line of works.** *Code*: 0 works and red. Here a missing number stays missing, and 0 works are red.
>
> **CHOICE, the limits and the scores** are only in the code. 0.66 and 0.33 are not two thirds and one third.

**Examples.** 8.1, `name`: `HIGH`, ` high_`, `Medium`, `LOW`, `Very High`, `M`, `No-Data`, an empty text: 1, 1, 2, 3, `M` 6, `M` blank three times. 8.2, irrigation without a name: 329,999, 330,000, 660,000, 660,001: 3, 2, 2, 1. 8.3, works: 99, 100, 299, 300, 0, `M`: 3, 2, 2, 1, 3, `M` blank. 8.4, `either`: `HIGH` with 0: 1. `M` with `M`: `M` blank. `Good` with 900,000: `M` 6. 8.5, `low` = `high` = 5 with 5: `in` 1, `out` 2; with 4: 3. 8.6, `name` with `M` and 900,000: `M` blank. `number` with `HIGH` and `M`: `M` blank.

## 9. Class of the distances to schools (entry 322)

**Input.** For one village: `e`, the distance of the farthest of the primary, upper primary and secondary school, and `h`, that of the nearest of higher secondary school, college and university, each a distance or `M`. Limits `le` and `lh`, in the code 2,000 and 8,000 m.

**Rule.** Names `e`, `h`. The class is 3 when `e` > `le` and `h` > `lh`; 1 when `e` < `le` and `h` < `lh`; else 2. The score is that of section 8.

> **CHOICE, a distance that is not known.** *Code*: a missing `e` is 999 km and a missing `h` gives red. So a village without a known secondary school and with a college at 3 km is yellow, and one that has no line at all gets 0.33. Here both are missing.
>
> **CHOICE, a mark for 999 km.** 999 km is a distance like any other here.

**Examples**, m. 9.1: 1,999 7,999: 1. 9.2: 2,000 7,999, and 1,999 8,000, and 2,000 8,000: 2. 9.3: 2,001 8,001: 3. 9.4: 2,001 8,000, and 2,000 8,001, and 0 20,000, and 5,000 0: 2. 9.5: `M` 3,000, and 5,000 `M`, and `M` `M`: `M` blank. 9.6: `le` = `lh` = 0: 0 0 gives 2, 1 1 gives 3.

## 10. Which records belong to one settlement (entry 326)

The number of wells of a settlement and the households that they serve are sums by group, which are proved (boundary). They need a number for each settlement, and for water structures one for each settlement and type.

**Input.** A list of records, each with a *settlement* and a *type*, both a text or `M`. For wells every type is `M`.

**Rule.**

1. Both texts are cleaned. One that is then nothing, `na`, `n/a` or `no data`, and `M`, is *without a name*.
2. Two records are in one group when their settlements are equal or both without a name, and so are their types.
3. The groups are sorted by settlement, and within one by type. Of two different texts the one that is the beginning of the other comes first, else the one with the smaller Unicode number at the first place where they differ. Without a name comes last. The groups are numbered 1, 2, ... in this order.

**Answer.** For each record the number of its group. For each group its first record, counted from 1.

> **CHOICE, one name in two spellings** is one settlement. *Code*: `Asha` and `asha ` are two rows.
>
> **CHOICE, no name.** *Code*: `NA` is a settlement of its own, the last. The same.

**Examples.** Settlement and type: 10.1: (`Asha`, `M`), (`NA`, `M`), (`asha `, `M`), (`Aba`, `M`), (`M`, `M`): 2, 3, 2, 1, 3; first records 4, 1, 2. 10.2: (`Asha`, `Pond`), (`Asha`, `M`), (`Asha`, `check-dam`), (`M`, `Pond`), (`Asha Nagar`, `Pond`): 2, 3, 1, 5, 4; first records 3, 1, 2, 5, 4. 10.3: no records: empty. 10.4: `Asha1` and `Asha`: 2, 1.

## 11. Shares, and what is left (entry 327)

**Input.** A list of 0 to 1,000 shares, each a share or `M`. `least`, a share, in the code 5,000.

**Rule.**

1. The *order* is from the largest to the smallest. Of equal ones, two or more, the one that comes first in the input comes first. `M` comes last.
2. The percent of each is R(share, 100), in hundredths of a percent, and `M` stays `M`.
3. The *rest* is 1,000,000 less the sum. If a share is `M`: `M` blank. An empty list: `M` no answer. It can be below 0. Its percent is R(rest, 100).
4. *Shown*, "not categorised", is 1 when the rest is larger than `least`, else 0. *Over* is 1 when the rest is below -`least`, else 0. Both are figures with the reason of the rest.

**Answer.** The places of the shares in the input, from 1 on, in their order, each with its percent. The percent of the rest, shown and over, each with its reason.

> **CHOICE, too much.** *Code*: shares that add up to 120% are shown as they are. `over` tells.
>
> **CHOICE, no shares at all.** *Code*: 100% not categorised.
>
> **CHOICE, `least`.** Only in the code: the shares come rounded, and a smaller gap is not a real one. A rest up to it is not shown, so the percents then add up to less than 100.

**Examples.** 11.1: 300,000 500,000 150,000: places 2, 1, 3 with 5,000, 3,000, 1,500; rest 500, shown 1, over 0. 11.2: 500,000 495,000: rest 50, shown 0. 494,999: percent 4,950 (4,949.99), rest 50, shown 1. 11.3: 200,000 400,000 200,000 200,000: 2, 1, 3, 4; rest 0, 0, 0. 11.4: 600,000 405,000: rest -50, over 0. 405,001: rest -50 (-50.01), over 1. 11.5: `M` 400,000 `M`: 2, 1, 3 with 4,000, `M`, `M`; the three others `M` blank. 11.6: empty: three times `M` no answer. 11.7: 1,000,000 alone: 10,000; 0, 0, 0. 50 alone: percent 1 (0.5 goes up).

## 12. Number of stress patterns of a watershed (entry 328)

**Input.** `W`. *Patterns*: absent, or a list of lines, each with the number of a pattern, 1 to 10^9, a kind, 1 for a stress and 0 for an opportunity, and a list of 0 to 100,000 numbers of watersheds.

**Rule.** A pattern is a *stress* when at least one line with its number has kind 1, and it is *in* a watershed when at least one line with its number and kind 1 lists the watershed. The figure of a watershed is how many different stresses are in it. A watershed in no list has 0. Without a layer every figure is `M` with reason 1.

**Answer.** The figure for each watershed 1 to `W`, and the number of different stresses, a figure too.

> **CHOICE, a pattern in several lines.** It stands under each stress and pathway that it belongs to. *Code*: only the first line counts, whatever the others list. The lists should be the same.
>
> **CHOICE, a watershed twice in one list** counts once. *Code*: twice.

**Examples.** `W` = 3. Lines: (5, 1; 1, 2), (7, 0; 1), (5, 1; 1, 3), (9, 1; 1, 1). 12.1: 2, 1, 1, and 2 stresses. 12.2: with (7, 1; empty) added: 2, 1, 1, and 3 stresses. 12.3: an empty layer: 0, 0, 0, 0. 12.4: absent: four times `M` no layer.

## 13. One group or several in a settlement (entry 329)

**Input.** For each settlement the households of four groups, in this order in the code: SC, ST, OBC, general. Each a number or `M`.

**Rule.** A group is *there* when its number is known and above 0. Let `g` be how many are there and `m` how many numbers are `M`.

1. `g` ≥ 2: the class is 2, mixed, whatever the others are.
2. Else `m` > 0: `M` blank.
3. Else `g` = 1: the class is 1, single, and `g` = 0: `M` no answer.

**Answer.** Class and reason, and for each group 1 there, 0 not there, `M` not known.

> **CHOICE, a group that is not known.** *Code*: a blank is as 0, so 5 households of one group and a blank give "single". Here it is not known. A text that is no number counts as there in the code. Here whoever reads the form makes it `M`.
>
> **CHOICE, one household is enough.** 300 households of one group and one of another are mixed. *Code*: the same.

**Examples.** 13.1: 5 0 0 0: 1. 13.2: 5 1 0 0: 2. 13.3: 5 1 `M` 0: 2, there 1 1 `M` 0. 13.4: 5 `M` 0 0: `M` blank. 13.5: 0 0 0 0: `M` no answer. 13.6: 0 `M` 0 0, and four times `M`: `M` blank. 13.7: 1 1 1 1: 2.

## 14. Hectares to acres and to km² (entries 330 and 328)

One acre is 4,840 square yards of 0.9144 m, 4,046.8564224 m². So 1 ha is 390,625,000 / 158,080,329 acres, about 2.4710538147.

**Input.** A list of areas, each in m² or `M`. **Rule.** In ten-thousandths of an acre: R(390,625,000 × area, 158,080,329). In hundredths of a km²: R(area, 10,000). `M` stays `M`.

> **CHOICE, the factor.** *Code*: 2.47105. It is too small by 1.5 parts in a million: 1,000 ha are 2,471.0500 acres and not 2,471.0538, which is 15 m². In the four decimals that are given out 1 ha is 2.4710 and not 2.4711. For a field this says nothing. The exact factor costs nothing.
>
> **CHOICE, which acre.** The survey acre is 4 parts in a million larger. No acre of an Indian state is meant, and none of the local units such as bigha or guntha.

**Examples.** 14.1: 10,000 m²: 24,711 and 1. 14.2: 0: 0 and 0. 14.3: 10,000,000: 24,710,538 and 1,000. 14.4: 4,047: 10,000 (10,000.35) and 0. 14.5: 5,000 m²: 12,355 (12,355.27) and 1, as 0.5 goes up. 4,999: 12,353 (12,352.80) and 0. 14.6: `M`: `M`, `M`.

## 15. Works by status (entry 331)

**Input.** A list of records, each with a *side*, 1 for what a plan has (settlements, wells, water bodies, fields) and 2 for what it asks for; a *status*, 1 pending, 2 submitted, 3 approved, 4 reverted, 5 rejected, or `M`; and `out`, 1 when the record is deleted or was rejected in the form, else 0. `with` = `alone`, `approved` or `later`.

**Rule.** Records with `out` = 1 are left out. For each side: how many of the others have each of the five statuses, and how many have none. In place of the number for *submitted* stands, with `alone`, how many are 2; with `approved`, 2 or 3; with `later`, 2, 3, 4 or 5.

**Answer.** For each side six numbers: pending, submitted, approved, reverted, rejected, without a status. And how many records are left out. Only with `alone` do the numbers add up to the records.

> **CHOICE, `with`.** *Code*: `approved` for the tracking of all plans, with the reason that what is approved was submitted before, and `alone` on the page of one plan. A record that was rejected or sent back was submitted before as well. We recommend `alone`, with all five shown.
>
> **CHOICE, `out`.** *Code*: leaves out deleted records only ([#814](https://github.com/fplaunchpad/core-stack-backend/issues/814)).

**Examples.** 15.1: side 1 with 1, 2, 2, 2, 3, 3, 5, `M`, and one record with status 2 that is out: `alone` 1 3 2 0 1 1; `approved` 1 5 2 0 1 1; `later` 1 6 2 0 1 1. Side 2 has six times 0. 1 left out. 15.2: no records: twelve times 0, and 0. 15.3: one approved record of side 2: `approved` 0 1 1 0 0 0 for side 2.

## 16. What is refused

A question is refused as a whole, with the first reason that holds, and gives no figures. Each section is one question, and all its inputs are looked at. That includes lines that are not used, and arguments and values that play no part in the answer. The inputs of other sections are not looked at.

1. *Argument*: `gaps`, `put`, `take`, `need`, `use`, `top` or `with` not one of the words named; `W` not from 1 to 100,000; `from` or `to` not from 1900 to 2200, `from` above `to`, or more than 100 years; `la` or `lb` not from 0 to 10,000; `l` or `least` not from 0 to 1,000,000; `low` or `high` not from 0 to 10^9, or `low` above `high`; `le` or `lh` not from 0 to 20,015,114.
2. *Size*: a layer or a list with more than 10,000,000 lines, or with more than its section says; a list in a field of section 6 with more than 100,000 entries; a text of more than 1,000 characters before cleaning; a whole number that is asked for twice in section 6, also one that is no village.
3. *Range*: a known value outside the range of section 1 or of its section; a key of a village not from 1 to 10^9, or of a watershed below 1; a watershed in a list of section 12 not from 1 to `W`; `m`, `t`, a kind, a side, a status or `out` not one of the numbers named, and `M` where it is not named; a first day that is no date, or not in its range; a period that does not begin after the last day of the one before it.

A key of a watershed above `W` in section 6 is taken and not used. The entries of the lists in section 6 have no range, but have to be whole: 23/2 is *Range*. An unreadable stamp or name is an answer and no refusal. A value that is not whole is *Range*, and an argument that is not whole is *Argument*. A text in place of a number, or a number in place of a text, is no question.

**Examples.** Section 5 with `la` = 10,001 and people of -1: *Argument*. A group of -1 in the line of a village that is not asked for: *Range*. A village 0 as a row: taken; as a key: *Range*. Section 6 with the village 11 twice and a mark of 2: *Size*. A village 0 that is asked for: *Range*; 0 and 0: *Size*; 3/2 and 3/2: *Range*, as only whole numbers are compared. Section 7: `r` = 1,000,000 is taken, 1,000,001 is *Range*, also when `z` is `M`. Section 8 with `use` = `name`, `low` = 5, `high` = 4: *Argument*, though they have no effect; `v` = -1: *Range*. Section 11: 1,001 shares, one of them -1: *Size*. Section 12: watershed 4 of `W` = 3: *Range*, also in the list of an opportunity. Section 14: 10^11 is taken, 10^11 + 1 is not. Section 4: `take` = `last` with a word for `put` that is not named: *Argument*. A period of 0 or 32 days: *Range*. 30 February: *Range*.

## 17. What a reader of the figures has to look at

1. **Year of a work (3).** It is the year in which the record or its photo was made, not that of the digging. Many records of one day can be an office clearing its backlog. A stamp in UTC of the evening of 31 December is already the next year in India. An unread stamp drops the work from every year, so show how many there are. In the published layer of Chintamani no work has a year before 2016, and 60% have 2016 or 2017. That is when the records begin, and no wave of digging can be read from it. It falls from 29,822 works in 2017 to 270 in 2022, which looks like a gap in the records and need not be one in the digging.
2. **Works that lie elsewhere (3).** The published works layer of Chintamani has those of the whole district ([#1026](https://github.com/fplaunchpad/core-stack-backend/issues/1026)). A sum over the 84,891 works of the layer is not one of the tehsil: 18,306 of them lie in its villages.
3. **A season that is only half there (4).** In September the kharif of this year has the rain of July and August. Beside full years it reads as a drought. The days of the season tell. Take only seasons with all their days. With `start` that is not enough: a kharif with 123 of 123 days can be the sum of 8 fortnights (112 days) or of 9 (126), and only `k` shows it. In Chintamani the kharif of 2018 has 220 mm by `start` and 263 mm by `days`. It can turn two years round: the zaid of 2019 has 343 mm and that of 2020 294 mm by `start`, but 199 and 224 mm by `days`. Compare years by `days`. `last` is the value at the end of the last period that begins in the season, which can be up to 13 days after its end.
4. **`days` smears a storm (4).** 100 mm on 1 July in a period from 24 June is half zaid. With `start` it is all zaid. Only daily rain gives it to the right season.
5. **Rabi and zaid of year y are in the calendar year y + 1 (4)**, from January on. The dry summer of 2020 is zaid 2019.
6. **"Marginalised villages" leave out most of the people (5).** In Chintamani, by the census layer with one record for each number, 23 of 338 villages are above both limits. They have 2,810 of the 73,074 people of Scheduled Castes and 4,013 of the 31,575 of Scheduled Tribes. A plan for these 23 villages misses 93% of them. A village of 1,000 people that is 90% SC and 5% ST is not marked.
7. **Small villages jump over the limit (5).** With 90 people one family of five is 5.6 percentage points. 17 of the 338 villages have fewer than 100 people, and 26 of the 338 are less than one point from a limit.
8. **0 people can be "no data" (5).** 68 of the 443 shapes in Chintamani have 0 people and no number. They are left out here because they have no number, not because of the 0. A village with a number and 0 people gives "no answer".
9. **A town (5).** The number of the town of Chintamani has 32 rows, one for the town and 31 for its parts, and they differ. It is then `M` differ, and its 76,068 people are in no figure. Give the census one line for each number first.
10. **A village can be marked by a sliver (6).** Any shared area above 0 puts a village in the list of a watershed. Leave out small ones before: the shared areas are known.
11. **Good for fish (7) says nothing of depth, of salt, or of who may use the water.** A watershed with one pond of 0.1 ha that never dries gets 100, and one with a large reservoir that is drawn down for irrigation until zaid 67. The shares are means of years, and one dry year kills the stock. In the published layer of Chintamani, with the nine years from 2017, 110 of the 132 watersheds with a water body come out as good, and 99 of the 114 that belong to the tehsil. In 69 of the 110 there is a year in which at most 5% of the water area lasts through zaid. 41 have a year without any water, one has six of them. **Such a year is left out of the means and does not count against the watershed** ([#1028](https://github.com/fplaunchpad/core-stack-backend/issues/1028)), so one year with water in nine is enough: with 0 in its place 99 of the 110 stay good. 4 of the 110 have less than 1 ha of water bodies in all. This takes the area of a shared water body in equal parts, and a trend of our own. The trend is a weak test: over nine different years it finds a fall only when the later year is lower in at least 28 of the 36 pairs, and over eight in 23 of 28.
12. **"High" for a village where nobody was asked (8).** The class is as good as the survey. In CoRE Stack a share with nobody to serve is 0 and a village without a child under 6 gets full marks for underweight and stunting ([#345](https://github.com/fplaunchpad/core-stack-backend/issues/345)). Such a class passes here as known. Whoever makes the list has to blank it.
13. **Low can be a small village (8).** 100 works over 15 years are few for 5,000 people and many for 80. The limit does not ask. A town whose works were counted once for each of its 32 rows is "high" ([#976](https://github.com/fplaunchpad/core-stack-backend/issues/976)).
14. **A mean of scores hides the worst (8).** A section with 1.00 and 0.33 has the same mean as one with 0.66 twice, to 0.005. The mean of the tehsil weighs a hamlet as a town.
15. **Yellow for schools (9)** is both "all schools in the village, the college at 40 km" and "no secondary school within 30 km, but a university next door". A child of six and one of sixteen need different things. Show the two distances.
16. **Households are counted once for each well (10).** 40 households that use three wells are 120 in the sum. It can be more than the settlement has. Say "uses" and not "households".
17. **Two settlements of one name (10)** in one plan become one here, as `Colony` and `colony`. In the code only when they are spelled alike.
18. **Not categorised (11)** can be land without data or a class that the source does not send. A rest of 0.4% is not shown, and is 560 ha in 140,000.
19. **The number of stresses (12)** is higher where more was looked at. One drought can bring three patterns. It is no measure of how bad things are, and 0 can be a watershed that no layer covers.
20. **"Mixed" (13)** can be one household among 300. "Single" says that the form had no other number, not who lives there. It should not decide who is asked.
21. **Acres (14).** By the API guide the form asks for hectares. Who fills in acres has 2.47 times too much, and who fills in guntha, of which 40 are an acre, 99 times. There is no message. A figure with four decimals looks surveyed and is an estimate of a farmer.
22. **More submitted than there are (15).** With `approved` the bars of a chart add up to more than all records, since approved ones stand in two. On another page of the same plan the number is lower.
23. **A date with the year first in two digits** gets a wrong year without a message: `19-07-05` is 2005 here (section 3). A year that begins or ends far from the others is a question about the list.
