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
