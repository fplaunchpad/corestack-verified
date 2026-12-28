# A plain program for places and shapes, and for records of villages

It follows the words of `experiments/coverage/places/rule_1.md` and `rule_2.md` of 29 December 2026 and nothing else. The files that the words link to were not opened. It is a test for other programs: it is not verification and proves nothing. All numbers are `int` or `Fraction`. Only the standard library is used, and no code of other folders.

- `rule_1.py`: `watersheds_of_tehsil` (section 3), `watershed_of_features` (4), `works_in_area` (5), `facilities_in_villages` (6), `point_of_village` (7), `nearest_facilities` (8), `group_distances` (9).
- `rule_2.py`: `records_of_rows` (section 3), `animals_of_village` (4), `numbers_allowed` and `names_allowed` (5), `summary_of_groups` (6), `large_watersheds` (7), `heights_of_watershed` (8).
- `examples.py`: 185 checks from the worked examples, 29 from other sentences of the words, and 341 worked out for this file, with each fault of `made_up.py` alone and each pair of reasons in one input. All agree.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach. The usual count is 1,000 for each of 14 kinds and takes 10 seconds. `FILE` gets the arguments and the answer of each case as JSON, 9 MB. A comparison can import `cases(seed, count)` and `KINDS`.
- `breaks.py [COUNT]`: 80 mistakes planted in copies in memory, and which test sees each. 50 seconds.

Run with `.tools/venv/bin/python`. `Refused` is raised where the words refuse, with the word of the list as its text.

**Form.** In rule 1 `M` is None (`null`), so it is not the text "M". In rule 2 it is -10^12, but None in the columns of section 5, where `"N"` is an entry that is no number and `"none"` a limit that is not set. A position is `(x, y)`, an outline a list of parts. A layer is None or a list of lines `(key, (values))`. A figure is `(value, reason)`. The argument `from` of rule 2, section 7, is `from_`. The words give the content of an answer and not its form, so the names in the answers are ours.

**Limits of *Size*.** 10,000,000 lines, 100,000,000 parts, rings and corners, and 10^9 heights cannot be tried with real lists. They are the defaults in `rule_1.LIMITS`, and each function takes `limits` to lower them: `{'lines': 3}`, `{'shapes': 20}`, `{'heights': 5}`. Some made-up cases have it, at the limit and one above. A program without such an argument has to skip these cases. The other limits are tried as they are.

**Distances.** The bounds of a cosine come from its series, whose signs alternate and whose terms fall, in whole numbers of 10^-20 with every rounding outward. Those of π come from 16 arctan(1/5) - 4 arctan(1/239). When the bounds leave two whole numbers, 20 more digits are taken. `rule_1.py` has the reasons beside each step.

## Where the words left room

The words were settled after this list was written. All readings below stand. State 4 is now allowed for a distance less than 10^-15 m from a half, and this program never gives it.

In the order of how much they matter for a comparison. "Read" is what this program does.

1. **State 4** (rule 1, section 8, *Exactness*). "If bounds 10^-9 m apart still leave two for a distance of the class, the state is 4", and "we know no such case". The four facilities of example 8.7 are such cases: they lie 0.07, 0.04, 0.10 and 0.015 millionths of a millimetre from the half, so bounds that are 10^-9 m apart (one millionth of a millimetre) can leave two whole numbers. The example wants 0, 1, 1 and 2 m. Whether they do leave two depends on where the bounds of a program lie, so two right programs could differ. Read: the bounds are narrowed until one number is left, and there is no state 4. This always ends. `h` is made of cosines of a rational number of degrees and is algebraic. The cosine of a fraction other than 0 is not (Lindemann). So a distance is never exactly at a half. The words could drop state 4, or say from which width on it is given.
2. **A known area that differs** (rule 2, section 7, `column`: "if at least one of 1 to `W` has a known one"). Section 2 calls every number that is not `M` *known*, and also has the *reason* known, which a cell with two values does not have. Read: the cell is not known. Input: `W` = 1, two lines with the key 1, `own` 5 and 6, `shape` 9 in both. Read, the area is 9. Read the other way, it is `M`, differ.
3. **-180 and 180 degrees** (rule 1). Section 8 says that they are one longitude. Sections 2 to 7 do not say it. Read: there they are different places, as edges are straight in degrees. Input: a watershed from 170 to 180 degrees and 0 to 10, a feature at (-180, 5), `first`: state 2, and with one longitude state 1.
4. **Watersheds with `a` = 0** (rule 1, section 3). Read: regions, as all lines with one number are one. Input: two lines with the number 6, both without area: 1, and by lines 2. With an area in one of them: 0, and by lines 1.
5. **Parts, rings and corners "together"** (rule 1, section 10). Read: the three numbers are added up, over all outlines of the question. Input: one rectangle has 1 + 1 + 4 = 6. With a limit of 5 it is *Size*, and not if each is counted alone.
6. **The outlines of an area** (rule 1, sections 5 and 10). *Size* names lists of tehsils, watersheds, villages, features, works, places and facilities, and not this one. Read: it is limited too, as it is made of tehsils or watersheds. Input: two empty outlines with a limit of one line: *Size*.
7. **Pieces that meet** (rule 1, section 7). Two pieces can end and begin at one place. Read: they stay two, as the words count crossings. Input: a part with the rings (0, 0, 5, 10) and (5, 0, 10, 10): the point is (2.5, 5), and for one piece (5, 5). No example has this.
8. **Another one with the same distance** (rule 1, section 8, `tie`). Read: another line, also at the same position. Input: two facilities at the place itself: 0 m, `tie` 1.
9. **`strict` and nobody lives there** (rule 2, section 6, `people`). Both reasons can hold. Read: the first missing place comes first, as section 2 says it of `strict` without exception. Input: village 1 with 0 people, village 2 without a line: `M`, no line, and not no answer.
10. **Both areas are missing with `each`** (rule 2, section 7). Section 2 gives the reason of the first missing cell in general, and section 7 that of `shape`. Section 2 lists this as a departure. Read: that of `shape`. Input: `own` differs and `shape` is blank: blank.
11. **Reason 7 in section 4** (rule 2). Section 2 gives it for the village 0 or `M`. Section 9 refuses both there. Read: refused, so it cannot occur in section 4. Input: village 0: *Argument*.
12. **A value that is not whole**. In rule 1 it is no input, and nothing is checked. In rule 2 it is *Argument* or *Range*. Read: so. A truth value is not a whole number here. An entry of a column of names that is no text is not named, and is not looked at.
13. **The length of a text** (both rules). Read: Unicode characters, so 1,000 letters of Devanagari are allowed, though they are 3,000 bytes. A program that measures bytes differs.

## Do the words fit each other?

No worked example gives another answer than its rule, except that 8.7 does not go with the sentence about state 4 (point 1). These are gaps in the examples:

1. Rule 2, example 7.1: the watershed of exactly 400 ha has the label 2, which gives 0 and 0 above the limit too. So the example does not settle that 400 ha is too small. Only the text under **CHOICE** does.
2. Rule 2, section 6: no example settles that `x` is named before `p`. None has the same mark in two rows (6.6 has `M` and 0), so none settles that such rows all stay with `once`.
3. Rule 1, section 7: no example has pieces that meet, or a hole whose corners move the level. In 7.2 and 7.3 it is 5 with and without them.
4. Rule 1, section 6: no example has a repeat without a place.

Not checked, as they need data or another program: the numbers for Chintamani, the comparison with the ellipsoid, the 200 made-up cases of a search index, and all that is said of the code, but for the 11,120 m of example 8.1.

## What the made-up inputs reach

Each name in the lists of `made_up.py` is reached with the seeds 1, 2 and 3 at the usual count: branches, both sides of the limits, ties, missing values, every fault, each reason to refuse, and each set of reasons in one input. Every fifth case of a kind is to be refused, and all of them are, for the reason that was planned. For each argument there are cases in which another value gives another answer. `F` and the `K` of section 9 cannot be changed alone, as the lists have to fit. They are tried at their limits.

Not reached:

- **Long inputs**: lists above ten lines, with the exceptions of 128 rows, 100 names, 1,000 classes and 1,000 groups. The time of a shared area grows at least with the square of the number of edges. `W` = 100,000 is in `examples.py` only.
- **Shapes like real ones**: rings have at most 8 corners, on a grid of 8 by 8 steps, and a few have narrow parts. Borders with small gaps and overlaps along them are not there.
- **Distances very near a half**, but for one to the north. Those are tried at the last unit below the half and the first above. For other directions the nearest case is one that luck brings.
- **Data like real data**: most values are drawn near the limits.
- **Inputs that the words call no input**: in rule 1 numbers that are not whole, and `M` where it is not named.
- **An asked text that is blank in its first place** is only in `examples.py`.

## Can the checks fail?

`breaks.py` plants 80 mistakes. `examples.py` sees all 80, and `made_up.py` sees all 80 with 200 cases of each kind. Two of them are seen by a single one of those made-up cases: range before size in section 4 of rule 1, and `lo` above `hi` without a column. So a comparison should use the usual count and more than one seed. The mistakes were chosen by the writer of the program, so a misreading of the words is not among them.

The shared areas are compared in `examples.py` with a count of cells and with the formula for a triangle. The touching and the shared area were also compared once with the library shapely on 1,500 pairs of made-up outlines, and the distances with the usual formula in floating point on 1,500 pairs of positions: no difference. That run is not part of this folder. For shapely the inside of a ring was taken from here.

## What a comparison with this program cannot show

That the rule is right, or that it says what CoRE Stack does. If the words are wrong, two programs that follow them agree. Where a point of the first list is read in another way, the two programs differ, and then the words have to be settled, not only the programs. Where both read it in the same way, nobody notices that the words were open. And agreement on made-up inputs says nothing of the kinds of input that are not among them.
