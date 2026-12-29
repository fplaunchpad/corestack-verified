# The indicators over villages, features and the tehsil: the rule in words

For `stats_generator` of CoRE Stack at revision `d5cdc25d`. Draft of 28 December 2026. A decision that the team should confirm is marked **CHOICE**. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does. [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong. Figures of a watershed from its own lines are in [rule_1.md](rule_1.md). Sections 1 and 2 are the same as there, but for three things: the limit of an area is ten times lower here, `n` is 0 when a list of villages is missing, and the part on reading and writing is left out.

| Section | Question | Entry |
|---|---|---|
| 2 | what is missing, and why | 259 |
| 3 | distance to a bank, livestock and other figures of the villages of a watershed | 275 |
| 4 | is there a mine, a canal, a conflict; mines by sector | 277 |
| 5 | relief, and height against the tehsil | 278 |
| 6 | the gram panchayat of a village | 293 |

Each section is a question of its own, with its own input. Sections 3 to 5 use sections 1 and 2, and section 6 only `M`.

## 1. Numbers

Every input and result is a whole number. Sums, products and quotients are exact, and a result is rounded once, at the end. **R(a, b)**, for b > 0 and where a can be an exact fraction, is the largest whole number that is at most a / b + 1/2. So a half goes up, also below 0: R(1, 2) = 1, R(-1, 2) = 0, R(-3, 2) = -1.

| Quantity | Unit | Range |
|---|---|---|
| area | cm². 1 ha is 100,000,000 | 0 to 10^13 |
| height | mm | -1,000,000 to 10,000,000 |
| distance | m | 0 to 10^8 |
| animals | heads | 0 to 10^7 |
| share of people in self help groups | ten-thousandths | 0 to 10,000 |

*Code*: rounds to two decimals when it writes the workbook, calculates from these numbers, and rounds again, some figures twice.

## 2. One rule for missing values

**Missing.** `M` = -1,000,000,000,000 stands for a missing value, in inputs and results. Any other number is *known*. 0 is a known value and never stands for a missing one.

**Layers.** The figures of a watershed come from layers. A layer is *absent*, or it is a list of lines, which can be empty. A line has a key and some fields. The key is the number of a watershed or a village, 1 or more. The watersheds of the tehsil are 1 to `W`. A line with a key that is not asked for is not used.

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

- The lists with gaps below: a missing place need not make the figure missing.
- Section 4: a watershed without a line has 0 and not `M`, a layer with blank lines only is absent, and lines with a key above `W` are used to see whether the layer is there.

Everywhere else a missing cell comes before "no answer".

**Lists with gaps.** Some figures are taken over villages or watersheds, and one of these can be missing. Such a figure has the argument `gaps`, and its `n` places are looked at in order. Let `k` be the number of known ones.

- `gaps` = `strict`: if one is missing, the figure is `M`, with the reason of the first missing one.
- `gaps` = `skip`: only the known ones count, in the sum and in the divisor. If `k` = 0 and `n` > 0, the figure is `M`, with the reason of the first one.

With `n` = 0 the figure is `M` with reason 5. `k` and `n` are given out with the figure, whatever its reason, so that a reader sees what it rests on. When the list itself is missing, both are 0.

**CHOICE, `gaps`.** *Code*: `skip`, but without `k` and `n`. We recommend `skip`, as [native/indicators](../../../native/indicators/README.md) has it for years.

How marks such as -9999 are read and written is in section 2 of [rule_1.md](rule_1.md). Here they are read already.

**Examples.** `W` = 4. The layer has the lines (key 1, 50), (2, `M`), (3, 7), (3, 8), (4, 6), (4, 6), (9, 1).

| | Input | Answer |
|---|---|---|
| 2.1 | cells of 1, 2, 3, 4 | 50; `M` blank; `M` differ; 6 |
| 2.2 | 1, the layer is empty | `M`, no line |
| 2.3 | 1, the layer is absent | `M`, no layer |

## 3. Figures of the villages of a watershed

**Input.** A layer that has for each watershed the list of its villages, as one field that can be `M`. Entries below 1, and with them `M`, are no villages and are left out. A number that comes twice counts once, where it stands first. A layer of *distances* by village: to a bank agent `a`, a bank `b`, a cash machine `c`, and a cooperative `o`. A layer of *animals* by village: large `l` and small `s`. A layer of *people* by village: share in self help groups `g`.

**For a village**, each by the rule for figures: bank = the largest of `a`, `b`, `c` with `of` = `all`, and the smallest with `of` = `any`; cooperative = `o`; animals = 3 `l` + `s`; groups = `g`.

**For a watershed**, for each of the four, with `over` = `first`: the figure of the first village of the list, with its reason. With `over` = `largest`: the largest over the villages, a list with gaps. If the cell of the list is missing, that is the reason. A list without a village has reason 5. The first village is the first entry that is one. With `first`, `k` is 1 when the figure is known and else 0. `n` is the number of villages with both, counted after entries below 1 and repeats are taken out. `gaps` plays no part with `first`, but is still looked at (section 7).

**CHOICE, `over`.** *Code*: `first` for the bank and the groups, but the first line of the sheet and not of the list, and `largest` for the cooperative and the animals ([#311](https://github.com/fplaunchpad/core-stack-backend/issues/311)). We recommend `largest` for the distances, the village that is worst off. For the groups the largest share is that of the best village, so neither answer says much about the watershed.

**CHOICE, `of`.** *Code*: `all`, the farthest of the three. We recommend it only when all three services are needed. *Code* also skips a blank distance, so a village without a known bank looks closer.

**CHOICE, the weight 3** of a large animal. Only the code has it.

**Examples.** Watershed 1 has the villages 11, 12, 13. Distances `a b c o` in km: 11 has 1 2 3 4, 12 has 7 8 9 10, 13 has 1 `M` 2 `M`.

| | Question | Answer |
|---|---|---|
| 3.1 | bank, `first`, `all`; `any` | 3 km; 1 km |
| 3.2 | bank, `largest`, `all`, `skip`; `any` | 9 km, 2 of 3; 7 km, 2 of 3 |
| 3.3 | cooperative, `largest`, `skip`; `strict` | 10 km, 2 of 3; `M` blank, 2 of 3 |
| 3.4 | bank, `first`, list 13, 11 | `M` blank, 0 of 2 |
| 3.5 | list 0, 11, 11; cooperative, `largest` | 4 km, 1 of 1 |
| 3.6 | list 14; empty list; list `M`, `largest`, `skip` | `M` no line, 0 of 1; `M` no answer, 0 of 0; `M` blank, 0 of 0 |
| 3.7 | animals 10 large and `M` small in 11, 1 and 2 in 12; list 11, 12; `largest`, `skip` | 5, 1 of 2 |
| 3.8 | bank, `first`, `all`, list 0, 11, 11, 13 | 3 km, 1 of 2 |

## 4. Is there one, and how many

A layer of *features* has a line for each mine, canal, river, conflict, factory or green credit site, and none for a watershed without one. So here a missing line is an answer.

**Input.** Such a layer. Each line has a key, `full`, which is 1 when at least one of its other fields is known and else 0, and `sector`, a number from 1 to `S`, or `M`.

**Rule.**

1. If the layer is absent, or has lines and none is full, every figure is `M` with reason 1. All lines count here, also those with a key above `W`. So one full line outside the tehsil makes the layer present.
2. The number of a watershed is the number of full lines with its key. The flag is 1 when it is 1 or more, and else 0.
3. For the tehsil, over the full lines whose key is from 1 to `W`: the number of each sector 1 to `S`, and the number of those whose sector is `M`.

An empty layer that is there gives 0 everywhere. A line that is not full is not counted, also when it has a sector, and is not refused.

**CHOICE, a layer with blank lines only is absent.** With `compute=local` the workbook has a blank line for each watershed when a layer is missing. *Code*: flags all of them for five of the six kinds ([#76](https://github.com/fplaunchpad/core-stack-backend/issues/76)), and for mines in the report of the tehsil. A layer whose features really have no field is then called absent.

**CHOICE, an absent layer.** *Code*: 0, as if there were none ([#445](https://github.com/fplaunchpad/core-stack-backend/issues/445)). Here it is missing.

**Examples.** `W` = 3, `S` = 2. Lines are key, `full`, `sector`.

| | Layer | Flags of 1, 2, 3 | Numbers | Sectors 1, 2, `M` |
|---|---|---|---|---|
| 4.1 | (1,1,2) (1,1,`M`) (3,1,1) (9,1,1) | 1 0 1 | 2 0 1 | 1, 1, 1 |
| 4.2 | (1,1,2) (2,0,`M`) | 1 0 0 | 1 0 0 | 0, 1, 0 |
| 4.3 | (1,0,`M`) (2,0,`M`) (3,0,`M`) | `M`, no layer | `M` | `M` |
| 4.4 | empty | 0 0 0 | 0 0 0 | 0, 0, 0 |
| 4.5 | absent | `M`, no layer | `M` | `M` |
| 4.6 | (9,1,1) (1,0,`M`) | 0 0 0 | 0 0 0 | 0, 0, 0 |
| 4.7 | (1,0,2) (2,1,1) | 0 1 0 | 0 1 0 | 1, 0, 0 |

## 5. Relief, and height against the tehsil

**Input.** A layer of heights by watershed: lowest `lo`, highest `hi`, mean `m`. With `weigh` = `area` also a layer of areas `A`.

**Rule.**

- Relief = `hi - lo`, cells in the order `hi`, `lo`. If `hi` < `lo`: reason 5. A mean `m` below `lo` or above `hi` is used as it is.
- The mean of the tehsil is over the watersheds 1 to `W`, a list with gaps. With `weigh` = `equal` a place is the cell `m`, and the mean is `B / D` with B the sum of `m` and D = k. With `weigh` = `area` a place is the figure that names `m` and then `A`, B is the sum of `m` × `A` and D that of `A`. D is taken over the places that count. D = 0 gives reason 5, after the reasons of the list, and `k` and `n` stay as counted. The mean itself is given out as R(B, D).
- Relative height of a watershed = R(`m` × D - B, D). It is not made from the rounded mean. Its reason is that of its cell `m`, then that of the mean of the tehsil.

**CHOICE, `weigh`.** *Code*: `equal`. A sliver at the border counts as much as a large watershed. We recommend `area`, so that the heights are against the mean height of the land.

**CHOICE, no line.** *Code*: a watershed without a line has relief 0 and height 0 ([#587](https://github.com/fplaunchpad/core-stack-backend/issues/587)), and all relative heights are 0 when the mean of the tehsil is exactly 0. Here the first is missing and the second is the difference.

**Examples.** `lo hi m` in m.

| | Heights of 1, 2, 3 | Answer |
|---|---|---|
| 5.1 | 700 800 750; 600 640 610; no line; `equal`, `skip` | relief 100, 40, `M` no line. Mean 680, 2 of 3. Relative 70, -70, `M` no line |
| 5.2 | the same, `strict` | mean and relative `M` no line; relief as before |
| 5.3 | 5.1 with areas 3, 1, 1 ha, `area` | mean 715. Relative 35, -105, `M` no line |
| 5.4 | `W` = 2, means 3 and -3 | mean 0. Relative 3, -3 |
| 5.5 | `W` = 2, means of 1 mm and 2 mm | mean 2 mm (1.5). Relative 0 mm (-0.5), 1 mm (0.5) |
| 5.6 | `lo` 5, `hi` 4 | relief `M`, no answer |
| 5.7 | 5.1 with areas 0, 0, 1 ha, `area`, `skip`; `strict` | mean `M` no answer, 2 of 3; `M` no line, 2 of 3. Relative of 1 and 2 with the same reason, of 3 `M` no line |
| 5.8 | `W` = 1, `lo` 5, `hi` 8, `m` 20, `equal` | relief 3, mean 20, 1 of 1, relative 0 |

## 6. The gram panchayat of a village

**Input.** *Ours*: the list of villages of the tehsil, each a number or `M`. *Source*: a list of lines for all of India, each a village and a gram panchayat, GP for short, both a number or `M`. A number below 1 is taken as `M`.

**Rule.**

1. *Known*: the pairs (village, GP) of the source where both are known and the village is one of ours.
2. *Added*: the pairs of the source where both are known, the village is not one of ours, and the GP is in one of the pairs of step 1.
3. *Without*: each of our known villages that is in no pair of step 1. Its GP is `M`.

Each pair and each village comes once, however often it stands in the input. The answer is one list with its kind (1, 2 or 3), village and GP. It is sorted by GP, the smallest first and `M` last, and then by village. Beside it: how many of ours are `M`, each counted, and how many different villages have two or more GPs in step 1.

**CHOICE, no number.** The village number 0 stands for no village. In Chintamani 68 of 443 outlines have it. *Code*: a blank or 0 of ours is matched with a blank or 0 of the source, and brings in the whole GP that stands there.

**CHOICE, a village of two GPs** keeps both. *Code*: the same.

**CHOICE, added villages** of the source without a number are left out. *Code*: keeps them.

**Examples.** Source: (101, 9), (102, 9), (103, 10), (104, `M`), (105, 10), (`M`, 77), (301, 77), (0, 9).

| | Ours | Answer: kind, village, GP | `M`, two GPs |
|---|---|---|---|
| 6.1 | 101, 103, 104, 200 | (1, 101, 9) (2, 102, 9) (1, 103, 10) (2, 105, 10) (3, 104, `M`) (3, 200, `M`) | 0, 0 |
| 6.2 | 101, `M`, 0 | (1, 101, 9) (2, 102, 9) | 2, 0 |
| 6.3 | 101, 101, and (101, 10) added to the source | (1, 101, 9) (2, 102, 9) (1, 101, 10) (2, 103, 10) (2, 105, 10) | 0, 1 |
| 6.4 | 200, 200, the source empty | (3, 200, `M`) | 0, 0 |
| 6.5 | none | empty | 0, 0 |

## 7. What is refused

A question is refused as a whole, with the first reason that holds, and gives no figures. Each section is one question: all its figures are given at once, and all its inputs are looked at. That includes lines that are not used, and arguments and values that play no part in the answer. The inputs of other sections are not looked at. An argument that is not a whole number where one is asked for is *Argument*, and such a value is *Range*.

1. *Argument*: an argument that is not one of those named; in section 3 a watershed that is not from 1 to `W`, so every one when `W` is below 1; `S` not from 0 to 1,000.
2. *Size*: `W` above 100,000, and in sections 4 and 5 also `W` below 1; a layer or a list of section 6 with more than 10,000,000 lines; a list of villages in a field with more than 1,000 entries.
3. *Range*: a key below 1; a known value outside the range of section 1; `full` not 0 or 1; `sector` known and not from 1 to `S`. The numbers of villages in the lists of section 3, and all numbers of section 6, have no range.

The one input of a section that is not always looked at is the layer of areas: with `weigh` = `equal` it is left alone. Section 3 answers for one watershed that is asked for, and the others for the whole tehsil at once. Section 6 has no `W`.

**Examples.** `W` = 0 is *Argument* in section 3 and *Size* in sections 4 and 5. `W` = 200,000 in section 3 is *Size* when watershed 1 is asked for, and *Argument* when 300,000 is. A word for `gaps` that is not named is *Argument*, also with `over` = `first`. A share of people of -1 also refuses the distance to a bank. An area of -1 is *Range* with `weigh` = `area`, and nothing with `equal`.

## 8. What a reader of the figures has to look at

1. **Reasons 1 and 2** are not the same. No line can mean that the watershed or village is new or cut off, and no layer that nobody has made it yet.
2. **`skip`** leaves villages out. A largest value over the known ones is at least so large, not exactly. `k` and `n` tell.
3. **A village counts for each watershed that it meets**, however small the common part is. So a far village with a sliver in the watershed can give its distance.
4. **Relative height** is against the tehsil. The same hill has another number in the next tehsil.
5. **0 mines** says that the layer has none, not that there is none.
6. **Added villages** are not in the tehsil's data. Whoever counts the villages of the list counts them too.
7. **`M`, no GP** says that the source has none for this village. It can also be that the two use different numbers for it.
8. **`k` = `n` does not mean that the watershed is covered.** In 23 of the 114 watersheds of Chintamani the villages with a number cover less than a tenth of the land, as most of it is in the next tehsils. In 22 of the 23 there are such villages, and all of them can be known; one watershed has none. 68 of the 443 outlines there have no number at all.
9. **The largest value can come from a sliver.** With distances made up as straight lines to the town, the largest one comes from a village with less than 1% of the watershed in 40 to 44 of 114, depending on where in the village the distance starts. A least share for a village would avoid it (see 3).
10. **Relief is the difference of two single pixels.** In 31 of the 114 watersheds it is more than twice the range of the middle 95% of the heights (FABDEM; 29 with SRTM). A hill at the edge decides it. A wrong pixel can do so too, but none stands out there: the highest or lowest pixel alone makes up at most 9.4% of the relief.
11. **Animals are those of whole villages**, and a village in three watersheds counts in all three. The sum over watersheds is no number of animals.
12. **A mine or another feature on a border** has one line only when the layer was joined to one watershed, and the other one then shows 0.
13. **`first` is no choice of a village.** CoRE Stack makes the list from a set without an order, so the first one can be any. In 31 of the 113 watersheds of Chintamani that have a village, the first one covers less than 1% of the watershed, and in 42 with the smallest number first ([#311](https://github.com/fplaunchpad/core-stack-backend/issues/311)).
14. **Reason 3, lines that differ, can hit a town.** The town of Chintamani has 32 outlines, alike, with 32 different populations. If its lines differ in a layer of this rule too, its cell is `M`. `skip` then leaves the town out, in 4 watersheds, and `strict` gives no figure there.
