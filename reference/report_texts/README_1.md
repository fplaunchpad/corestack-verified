# A plain program for the figures in the texts of the watershed and tehsil reports

It follows the words of `experiments/coverage/report_texts/rule_1.md` of 29 December 2026 and nothing else. The files that the words link to were not opened. It is a test for other programs: it is not verification and proves nothing. All numbers are `int` or `Fraction`, there is no floating point, and only the standard library is used.

- `rule_1.py`: `group_share` (section 3), `compactness` (4), `side_of_centre` (5), `largest_features` (6), `landforms` (7), `parts_and_rest` (8), `drought_years` (9), `groundwater` (10), `latest_year` (11), `patterns` and `published_table` (12).
- `examples_1.py`: 97 checks from the worked examples, 11 from other sentences of the words, 487 worked out by hand or in another way. All agree.
- `made_up_1.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach. The usual count is 1,200 for each of 10 kinds and takes about 2 seconds. `FILE` gets the arguments and the answer of each case as JSON, about 7 MB. A comparison can import `cases(seed, count)` and `KINDS`.
- `breaks_1.py [COUNT]`: 120 mistakes planted in copies in memory, and how many checks see each. It takes 40 seconds.

Run with `.tools/venv/bin/python`.

**Form.** A cell and a figure are `[value, reason]`, with the value `'M'` when the reason is not 0, also in the JSON file. An absent list is `'absent'`. In section 9 a figure of a group has a third number, that of the years it uses. In section 12 a known value and a limit are `[a, b]` for a / b, and an absent list of the kind `any` is its reason alone. `Refused` has the reason as `reason`. Places, columns, years and figures are numbered from 1.

**Limits of size.** `most_members` (section 3), `most_features` (6), `most_watersheds` (11 and 12), `most_figures` and `most_cells` (12) are arguments with the values of the words as defaults. The made-up inputs give one only where it is lowered, to the size of the input or to one less. A program with fixed limits has to leave these cases out. The other limits (5 landforms, 100 parts, 200 years, 20 columns, 100 years, 20 sums, 100 patterns, 20 conditions, 1,000 figures) are tried with real lists.

**Numbers that are no fractions.** The compactness takes two fractions with π between them, from partial sums of 16 arctan(1/5) - 4 arctan(1/239). As k gets smaller or stays when π grows, one k at both ends is the answer. The divergence has a lower and an upper bound from the series of artanh, each term rounded down for one and up for the other, with a bound for the terms left out. In both the precision is doubled until one answer is left. That this ends rests on the words: there is no tie. P = 0, A = 0 and `limit` = 0 are decided without bounds that would have to meet.

## Where the words left room

After the first version of this list the words were settled in points 1 to 10, as they are said here. All but points 2, 6 and 7 are as this program read them before.

1. **A figure that names other figures** (sections 2, 9 and 11). The first that is missing gives its reason, also when that is "no answer". Section 9, `strict`, only (0, 0, blank, 1): `less` is no answer, and not blank (example 9.12). Example 11.8 is the same for a sum.
2. **`M` is a mark and no number.** -1,000,000,000,000 is a known value like any other, as an input and as an answer (example 9.14). With a reason other than 0 it is *Range*, as each number is, and so is `M` with reason 0. In this program `M` is the text `'M'`, which no number equals.
3. **How many years `part` uses with `years`**: all used years, also those with a ≤ 0 (example 9.9).
4. **The number of years beside a figure that is `M`** comes from the cells alone, also when a missing number of weeks makes the figure `M` (example 9.8).
5. **A sum without a column** (section 11) is *Size*.
6. **`M` in section 12** stands in place of the whole fraction. -10^12 / 1 is a known value.
7. **A limit** can be -1,000,000,000,000 in sections 3 and 12.
8. **`skip`, a group without a year, and years without weeks** (section 9): no answer (example 9.13).
9. **"All cells of the column"** (section 11): those of all watersheds and years (example 11.7).
10. **`quorum`**: c and d as they are written. 501/1,002 is *Argument*, although it is 1/2.

These are not said in words, or only in part. "Read" is what this program does.

11. **The reason of an absent list of the kind `any`** (section 12). Read: 0 or 6 is *Range*, as for a cell. A kind other than `one` and `any` is *Argument*.
12. **The number of figures** (section 12). Read: F is the length of the list of kinds, so it is known without a watershed. With F = 0 a condition is *Argument*, as no number of a figure is in 1 to F, and an empty table is *Size*.
13. **Which lists can be absent.** Read: only `members` and `areas`, and the lists of the kind `any`. For landforms, parts, years and the cells of section 11 the words name no absent list, so it is no input.
14. **Lists of a fixed form.** A year that has not four cells, watersheds with different numbers of columns or years, and a watershed whose number of figures is not F are no input here (`ValueError`), and not *Size*.
15. **`cut` with an absent list** (section 6). Read: `M`, no layer, like the three numbers. "All of them" could mean the numbers alone.

**Where the words point to another folder.** What they say themselves was enough for every calculation. It is not enough for whoever makes the inputs: how a cell is found in a layer (section 2), the perimeter on the ground (4), the centre of the outline (5), the mean of the tehsil (7), the trend (10, 12), the classes of extraction (12), and the mean of fractions for water in rabi (12).

## Do the words fit each other?

No worked example disagrees with its rule, and no sentence of the settled words was found to contradict another. Gaps in the examples:

1. None has a rounded share that is a half, or a contrast that is rounded to `limit` (contrast 200.4 with `limit` = 200 is strong).
2. Section 5: none with `single` has a place exactly north or exactly west.
3. Section 10: `plus` and `falling` stand only together.
4. Section 11: none has a common year that is earlier than the last year of every column.
5. Section 12: none has a pattern with two unknown conditions that have different reasons.

## What the made-up inputs reach

The lists of `made_up_1.py` count, for each section: values at each limit, one below and one above; ties of two and of three or more; each kind of missing value; each input missing alone and together with others; each fault of a cell; each reason to refuse, each pair of reasons, and all three. A refused case is made on purpose and made again until exactly the planned reasons hold. In section 4 some inputs lie within 1 in 10^10 of a limit, and in section 7 two inputs that differ by one unit lie on both sides of it. In section 12 a quarter of the inputs have the published table, in hectares or in cm², and every ordered pair of holds, fails and unknown comes with both `unknown`. For each argument there are cases in which another value gives another answer. Only `kinds` cannot be changed alone. -1,000,000,000,000 comes as a value, a limit and an answer. With the usual count every name is reached with the seeds 1 to 5. Seed 6 leaves out a trend one above its range. A comparison should use several seeds.

Not reached:

- **Long inputs**: 10^7 members, 10^6 areas, 10^5 watersheds, 10^4 villages. Only lowered limits stand for them, but `examples_1.py` tries 10^4 villages.
- **The program's own published table.** The inputs carry the table with them, so a wrong table in one of the programs is not seen by a comparison of answers. The mistake "at least 50 ha of lost trees" is seen by the examples only. Compare the tables themselves.
- **Closer to a limit** than one unit of the input allows in section 7, or than the best of the tried P and A in section 4.
- **No input**: what points 13 and 14 name, and values that are no whole numbers.
- Two faults with the same reason in one input come only by luck.
- **Data like real data**: most values are drawn near the limits.

## Can the checks fail?

`breaks_1.py` plants 120 mistakes. `examples_1.py` sees all of them, 85 by the worked examples of the words alone. `made_up_1.py` sees 119 with 1,200 cases of each kind, all but the one in the published table. Four are seen by three or four cases only: the rounded share compared with the quorum, and three faults that have to be refused. Twelve others were first seen by no example or by no made-up input, and checks were added for them. The mistakes were chosen by the writer of the program, so a misreading of the words is not among them.

Two answers are found in another way too: the compactness with the two sides of the words and π to 37 digits, and the divergence by comparing a product of powers with a power of e, without a logarithm.

## What a comparison with this program cannot show

That the rule is right, or that it says what CoRE Stack does. If the words are wrong, two programs that follow them agree. If both writers misread a sentence in the same way, they agree too. Where a point of the first list is read in another way the two programs differ, and then the words have to be settled, not only the programs.

## Sections 15, 16 and 17: rows of figures, names of classes, and entries from their data

Written later than the program above, from the words of sections 15 to 17, of 1, 2 and 13, and of section 5 of `experiments/coverage/report_indicators/rule_1.md`. The proof of the same words, its code and the reviews were not opened.

- `rule_1_entries.py`: `answer(question)`. It calls `rule_1.py` for the steps of sections 3, 7, 8, 9, 10 and 11. The final figures of each entry are worked out by the steps, and again from the data in one formula. `Different` is raised when the two are not the same, and `answer(question, check=False)` leaves the second way out, to try planted mistakes. The other figures (`then`), `rows` and `names` are worked out once.
- `examples_1_entries.py`: all worked examples from 15.1 to 17.28 (74 checks), 87 checks of other sentences, most of them on what is refused, and 51 worked out by hand. All agree. It takes 2 seconds and 0.3 GB, for rows and lists at the limits of size.
- `made_up_1_entries.py [SEED [COUNT [KIND ...]]]`: made-up questions, how often each case occurs, and an error when one occurs less than 20 times in 2,000. With `--write` a line of JSON for each question: `kind`, `question`, `answer`, `cases`. A comparison can import `questions(kind, seed, count, answer=None)`, which gives (question, answer, names of cases). The kinds are `rows`, `names`, `e298`, `e300`, `e304`, `e305`, `e306`, `e307`, `e308`, `e311`, `e312`, `e313`, `e316` and `e297`. 2,000 questions take 0.1 to 1.6 seconds for a kind.

### Form of the questions and answers

`M` is `"M"`. A cell is `[value, reason]`. Text arguments are the words in `code letters`. A refused question has the answer `{"refused": "Argument"}`, `"Size"` or `"Range"`.

**Section 15.** `{"question": "rows", "c": 1, "how": "mean", "gaps": "skip", "scale": 1, "crit": 384145882, "rows": [[[[1, 0]], [["M", 4]]]]}`. A row is a list of entries, an entry a list of `c` cells, x before y. The answer has for each row `[R, reason, A, B, reason, k]`: here `[[1, 0, 1, 1, 0, 1]]`. A missing figure is `["M", 4, "M", "M", 4, 0]`.

**Section 16.** `{"question": "names", "table": "aquifer", "names": [[72, 97], 2]}`. A name is the list of its characters, or the reason alone when it is absent. The answer has for each name `[code, reason, code, 1, reason]`, or `["M", reason, "M", "M", reason]`.

**Section 17.** `{"question": "e316", "Y": 5, "gaps": ..., "crit": ..., "unknown": ..., "c": 30, "d": 100, "cells": [[...], ...]}`. The arguments have the names of the table of the entry, and `cells` has one flat list for each watershed: the cells that it has once, then year by year those of the year, in the order of the table. `W` is the length of `cells`. An entry without yearly cells has `"Y": 0`. For `e311` there is also `"names": [[aquifer, class], ...]`, each as in section 16. The answer is `{"final": [...], "then": [...]}`. A figure is `[value, reason]`, in `final` of `e308` `[value, reason, years that it uses]`, and what the words call a number is the number alone.

| | `final` | `then` |
|---|---|---|
| `e307` | for each watershed its state | for each watershed `[total, mean, trend, k]` |
| `e305` | `[how many are above least, share]` | `[known areas, falling, known trends, [trend of each body]]` |
| `e311` | `[area, share]` | for each watershed `[state, extraction, class, trend]` |
| `e316` | `[area, share]` | for each watershed `[state, mean of the ratios, trend]` |
| `e308` | for each watershed `[drought years, other years]`, each `[how many, mean rain, mean change, sign, part]` | for each watershed the years in no group |
| `e306` | `[year, surface, share, rabi, zaid, drought years, other years, harder]`, each of the two groups `[fall as a share, years that it uses, fall as an area]` | `[trend, drought years, other years, years in no group, [for each year [kharif, rabi, zaid]]]` |
| `e304` | `[class of the group]` | `[in class 1, in 2, in 3, [for each year [one, two, three, rest]], [class of each watershed]]` |
| `e300` | for each watershed `[trees, shrubs, advice for farmland]` | for each watershed `[farmland, above its limit]` |
| `e312` | for each watershed and in it for each year `[weeks, drought year]` | empty |
| `e313` | `[code, five means]` | `[how many have it, known codes]` |
| `e298` | `[differ]` | `[largest, second, how many, the same three of the means, five means]` |
| `e297` | for each watershed its class | for each watershed `[mean, k]` |

The arguments and the cells of three of them:

- `e306`: `w`, `filled`, `gaps`, `weeks`, `edge` (`at_least` or `above`), `on` (`percent`, `amount` or `trend`), `crit`. Once `area`; for each year `kharif`, `rabi`, `zaid`, `whole`, `moderate`, `severe`.
- `e300`: `trees`, `shrubs`, `farms`, `single` (`kharif` or `both`). `trees`, `shrubs`, `one crop in kharif`, `one crop outside kharif`, `two crops`, `three crops`, `class`.
- `e297`: `gaps`, `first`, `second`, `third`, `fourth`. For each year `rain`.

Read from left to right without the brackets, `final` and then `then` are the numbers in the order of the words. What the words do not describe, such as a watershed with a cell too few, another argument, or an entry with no table, is a `ValueError`.

### Where the words are open or do not fit

The rule has been changed since to say what was read here.

"Read" is what this program does. The words of the first two have to be settled. The others are read in the way that seems the only one meant.

1. **The class of a watershed in 304: exact or rounded.** Section 17 says that a figure of a step "goes on as an exact fraction where that is written, and otherwise as it is given out". It is written for 316, and not for 304. Section 1 says that "a comparison uses the exact numbers and never the rounded ones". Read: exact, by section 1. Smallest case: one watershed, one year, land 200,003, two crops 60,001, the usual limits. The share is above 30 percent and is rounded to 300,000: class 2, and class 1 with the rounded one. Better: "for each watershed the mean land with two crops in its land (15, `ratio`), exact".
2. **A y below 0 with a reason** (section 15), such as `[-1, 4]`. Section 2: "a value that is a number is *known*". Then it is a known y below 0, *Argument*. When known means reason 0, it is *Range*. Read: *Argument*. Better: "a y with a value below 0, whatever its reason". The case has the name `a y of -1 with a reason`.
3. **`c` = 2 with `frequent`, `trend` or `level`.** "The last three of `how` are only for `c` = 1", but nothing says how it is refused. Read: *Argument*.
4. **`unknown` in 300.** Its step is a condition of section 12, which has the argument `unknown`, and the entry named none. Read: `open`, and the words of the entry say so.
5. **`W` = 0 in 306 and 298.** Said for section 11 only: *Argument*, as no `w` is from 1 to 0. Read: the same. All other entries: *Size*.
6. **`Y` = 1 for 298, 300 and 313, and `Y` = 0 for the others.** Read: *Size*, as `Y` is a length.
7. **`strict` in the years of 304.** "The watersheds with all four known are used" sounds like `skip`. Read: with `strict` one missing cell of the four of any watershed makes all four shares of the year missing, by "`gaps` holds in every step".
8. **The rest of a year in 304** is cut at 0 in the sums of all watersheds, not in each one. Two with 10 of land, one with crops of 20 and one with none, have a rest of 0, and not of 500,000. Read so, as section 8 gets the sums. No example has it.
9. **A fall as an area without a used year** (306). Read: no answer only when the group has no year at all. With years and none used, both falls have the first missing reason. The words say so.
10. **A quorum of 0 in 304** gives class 1, also when no watershed is in it. This follows from section 3.

Points to know for a comparison: the share of 305 has a half only from 128 known trends on; weeks of 312 never end in a half; in 307 and 297 no cell is without effect, as each counts in `k`.

### What the made-up questions reach

Two of five are refused on purpose: each reason alone, each two of them and all three, each fault of each argument, size and cell, and each given reason with each word of the arguments. A fault in a cell without effect is made by trying that other cells in its place give the same answer. The others have each argument at each word and at its least and largest value; each cell missing with each reason, with `strict` and with `skip`; each cell at both ends of its range; `crit` at the border of a trend, one below and one above, with ties and without; each limit met exactly and missed by one unit; halves in each rounding that can have one; weights with a sum of 0; one watershed; one year. The seeds 1 to 9 reach each case 20 times and more. With seed 10 two of them occur 15 and 19 times, neither in `e300`, `e306` or `e297`, which reach each of their cases 20 times and more with the seeds 1 to 10.

Some 60 mistakes were planted by hand in copies in memory, and each that can change an answer is seen by 20 or more of 2,000 questions of its kind.

For `e300` and `e306` as they are in the words with `single` and `on` 60 mistakes were planted, 19 and 41, and each was seen with seed 1. Four are seen by fewer than 20 of 2,000 questions: one crop outside kharif as the last in the order of the reasons (16), a class of 4 let through (12), severe weeks of -1 and moderate weeks of 101 let through (9), and `harder` from the rounded falls (8).

For `e297` 35 mistakes were planted, and 34 were seen by 34 or more of 2,000 questions. The other one, a mean cut to its whole part before it is compared, changes no answer, as the limits are whole. The second way to the class is built on this.

Not reached: 1,000,000 rows, 1,000,000 entries and 100,000 watersheds or names (only in the examples, where the rows are the same one many times over); more than some ten watersheds, but for 128 bodies; data like real data; two divergences closer to a limit than one unit of `limit`; two faults with one reason, but by luck.
