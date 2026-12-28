# A plain program for the indicators of the reports

It follows the words of `experiments/coverage/report_indicators/rule_1.md` and `rule_2.md` of 28 December 2026 and nothing else. The files that the words link to were not opened. It is a test for other programs: it is not verification and proves nothing. All numbers are `int` or `Fraction`. Only the standard library is used, and no code of other folders.

- `rule_1.py`: `cell_of`, `read` and `write` (section 2), `cropping_worse` (3), `tree_cover` (4), `code_of` and `name_of_landform` (5), `land_cover` (6), `upstream_and_fires` (7), `low_in_nutrient` (8), `trees` (9), `streams` (10), `ever_cropped` (11), `drought_weeks` (12).
- `rule_2.py`: `villages` (section 3), `features` (4), `relief` (5), `panchayats` (6). Sections 1 and 2 come from `rule_1.py`, as the words say that they are the same. A mistake there is in both.
- `examples.py`: 93 checks from the worked examples, 52 from other sentences of the words, and 722 worked out by hand, most of them at the two sides of a limit. All agree.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach. The usual count is 1,500 for each of 18 kinds and takes about 2 seconds. `FILE` gets the arguments and the answer of each case as JSON, about 8 MB.
- `breaks.py [SEED] [COUNT]`: 32 planted mistakes and 6 other readings, and which test sees each. The copies are in memory. It takes about 7 seconds.

Run with `.tools/venv/bin/python`. `Refused` is raised where the words refuse, with the name of the reason as its text.

**Form of the input.** An absent layer is `None`, and any other is a list of lines `(key, field, ...)`. The fields stand in the order in which the section names them, and the text of each function says which. A figure is `(value, reason)`, and one with gaps `(value, reason, k, n)`. A blank name and a blank of a column are `None`. The mark `none` is `None` too.

## Where the words left room

"Read" is what this program does. The first six can change a figure, and `breaks.py` counts the cases for those marked with *. The next ones can change a refusal or the form.

1. **Falling soil values together with a missing `C`** (rule 1, section 8). * Section 2 says that a missing cell comes before "no answer", so the area gets the reason of `C`. Section 8 gives reason 5 as soon as a value falls, and says that `C` "comes after the values", so 5 can be meant for the area too. Read: section 2, as section 8 does not say that it departs. The percent and its bounds have 5 in both readings. No example has it.
2. **An area `A` of 0 together with a missing `C`** (rule 1, section 6). * For the mean share, section 6 puts `A` = 0 before the years. For the cropped share it says "with the cells `A` and `C`, and reason 5 for A = 0". Read: `C` missing comes first, by section 2. So with `A` = 0 and all else missing, the two shares have different reasons, 5 and that of `C`. A reader may take the order of the mean share for both.
3. **What counts as a watershed upstream** (rule 1, section 7). * The list "has no range", and the figure is "how many different numbers". Read: 0, negative numbers and numbers above `W` count. In rule 2, section 3, entries below 1 are left out of the list of villages, so a reader may expect the same here.
4. **`n` with `over` = `first`** (rule 2, section 3). * "The number of villages in the list". Read: after entries below 1 and repetitions are left out, the same number as with `largest`. It could be the length of the list as it stands. Example 3.4 has a list for which both agree. The first village is also the first that is one.
5. **A full line outside the tehsil** (rule 2, section 4). * Step 1 says "has lines and none is full", of all lines. Read: a full line with a key above `W` makes the layer present, so all watersheds have 0 and not `M`. Section 2 says that "a line with a key that is not asked for is not used", which speaks for the other reading.
6. **Two lines with one key and different years** (rule 1, sections 6, 9 and 11). Read: each year is a cell of its own, so only the year that differs is missing, with reason 3. The words write `x1 ... xn` as fields. If they were one list in a field, all years would be missing. In section 11, a year that differs is skipped with `latest`, and `s` is used when no other is known.
7. **`W` that is no number of watersheds.** No `w` is from 1 to `W` when `W` is 0. Read: *Argument*, as it comes first. So in rule 1, and in section 3 of rule 2, *Size* for `W` below 1 can never be given. In sections 4 and 5 of rule 2 there is no `w`, and `W` = 0 is *Size*. With `W` = 200,000 and `w` = 300,000 it is *Argument*, too.
8. **The years of section 11.** "For a watershed a list of last years" and "cells of one layer". Read: the years are columns, the same for all lines, given beside the layer and checked also when it is absent. A year that a line lacks is `M` there. If each line had its own list, two lines with one key could differ in the list too.
9. **A year outside 2000 to 2100** (rule 1, section 11). The list of refusals names only `e`. Read: a year `y` is *Range*, "outside the range ... of its section". And "a year twice" comes before it, as it is *Size*.
10. **An argument that plays no part.** Read: it is checked all the same. So a wrong `gaps` is refused with `over` = `first`, though it "plays no part then".
11. **A value that plays no part.** Read: it is checked too. `all` with `second` = `less`, a layer of people when only the bank matters, or lines above `W`. The one exception is in the words: the areas with `weigh` = `equal`.
12. **One question or several in a section.** Read: a section is one question, and all its figures are given at once. So a wrong number of fires also refuses the count upstream, and one wrong share of people the distance to a bank. A program that answers one figure at a time can look at less.
13. **`full` = 0 with a known sector** (rule 2, section 4). By the meaning of `full` this cannot be. The list of refusals does not have it. Read: the line is not full and is not counted, and nothing is refused.
14. **`k` and `n` when the figure has no use for them** (rule 1, section 6). Example 6.5 says "`k` as counted" for `A` = 0. Read: the same when `A` is missing. Section 9 gives them once, beside the mean, and not again for the two shares that rest on it.
15. **All areas 0** (rule 2, section 5). Read: reason 5 comes after the reasons of the gaps, and `k` and `n` stay as counted. So 2 of 2 with no answer is possible. With `skip` it looks only at the places that count.
16. **The year taken** (rule 1, section 11). It is `M` for a missing area. Read: a plain number without a reason of its own.
17. **The spaces of section 5.** "Tab, line end and carriage return". Read: the signs 9, 10 and 13. The no-break space, the long dash and others stay, so such a name has no code. Only A to Z change. Usual functions for lower case and for spaces do more: the Kelvin sign becomes a k.
18. **`read` of `M`, and `write` of a blank.** The input of `read` can be blank or a number. Read: an `M` in it stays `M`. The input of `write` has only numbers and `M`, and no blank.
19. **Sizes without a limit**: the length of a column and of its marks, and the length of a name. Read: none.
20. **Numbers that no reason names.** `n` below 0 in section 6 stops with an error or gives a wrong answer. A line with too few or too many fields stops with an error. A number that is not whole is refused, as an argument by *Argument* and as a value by *Range*. The words do not say this, as "every input is a whole number".
21. **A mean height outside the lowest and the highest** (rule 2, section 5). The words do not look at it. Read: it is used.

## Where the words do not fit each other

No worked example disagrees with the words. But:

1. **"There are two such places"** (rule 1, section 2), where a section departs from the rule for figures. There are more. In section 6, `A` = 0 comes before a missing year. In sections 7 and 10, an `M` inside a list gives reason 4, though the cell is known by section 2. In section 11, a missing area of a year does not make the figure missing. In section 5 a known text can have reason 4. This matters for points 1 and 2 above, where one has to decide whether a section departs.
2. **101 years and at most 100** (rule 1, section 11). The years from 2000 to 2100 are 101. All of them, each once and each in its range, are *Size*.
3. **Two units for a percent** (rule 1, sections 1 and 8). The table says hundredths for percents in results. The bounds of section 8 are whole percents. The example writes `80.00` and `80 to 90`, so it is clear, but a program gives 8000 beside 80 and 90.
4. **Two limits for an area**: 10^14 in rule 1 and 10^13 in rule 2. The same area of a watershed can be accepted by one and refused by the other. 10^13 cm² is 1,000 km².
5. **"Every input and result is a whole number"** (rule 1, section 1), except the names. The blank of `read` and the mark `none` are exceptions too.
6. **"Sections 1 and 2 are the same"** (rule 2). The part on reading and writing is not there, and `n` is 0 when the list is missing, where rule 1 has the number of years that is asked for. Both are said in their place.

## What the worked examples do not settle

9 of the 32 planted mistakes are seen by none of the worked examples:

- a blank against a known value in two lines with one key
- fires with `quiet` = 1 without a line
- the area of section 8 from the exact and not from the rounded percent
- the earliest instead of the latest year in section 11
- letters outside A to Z
- the order *Argument*, *Size*, and that lines above `W` are looked at
- that each of our villages without a number is counted (6.2 has `M` and 0, which differ)
- that added villages do not bring in further GPs (rule 2, section 6).

None of the six other readings of `breaks.py` is settled by a worked example. An example for points 1 to 5 would do it.

## What the made-up inputs reach

With the seeds 1, 2 and 3 at the usual count, every name in the lists of `made_up.py` is reached: branches, values at each limit, ties, each reason of each figure, each reason to refuse, each value of each argument, and for each argument a case in which another value gives another answer. In each run every case with a planted fault was refused with the reason of the fault, and the earlier one when there were two. About 600 cases have two reasons. With 300 cases of each kind all is reached too, except for the Kelvin sign with some seeds.

Not reached:

- **Layers of 10,000,000 lines.** `examples.py` has a list that only says it is one longer, for *Size*. A cell from exactly 10,000,000 lines, and 100,000 watersheds in sections 4 and 5 of rule 2, were run once by hand and answered. `W` = 100,000 is among the made-up inputs of the sections for one watershed only.
- **Programs with numbers of a fixed size.** Here a number can have any size. In section 5 of rule 2 the products `m` × `A` can reach 10^20 and their sum 10^25, and in sections 6, 8 and 9 of rule 1 there are products above 10^18. The made-up inputs have the largest areas, but only a few at once.
- **Wrong types**, such as a text for a number.
- **Data like real data.** The figures are drawn near the limits.

## Can the checks fail?

`examples.py` sees all 32 mistakes, one of them only after a check was added for it, and the made-up inputs with 300 cases of each kind see all 32 with seed 1. The mistake with the letters outside A to Z is seen by one case only.

## What a comparison with this program cannot show

That the rule is right, or that it says what CoRE Stack does. If the words are wrong, two programs that follow them agree. Where they differ, look at the first list first: it can be a doubt about the words and no mistake.
