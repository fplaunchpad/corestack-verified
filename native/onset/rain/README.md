# The onset of the monsoon and the deviation of the rain

A program in Vox (OCaml with refinement types, proofs by Z3) for [rule_1.md](../../../experiments/coverage/drought/rule_1.md): the region of each rain cell, the day on which the monsoon sets in, the rain of four weeks against the normal, its class, and the zone and the day of the older onset.

| Section of the rule | Entry | Here |
|---|---|---|
| 2 regions and India | 52 | all |
| 3 onset | 51 | all |
| 4 deviation, 5 class | 53, 54 | all |
| 6 older onset, step 1, the zone | 50 | all, both picks. The table is an argument, and `files.py` has that of the rule |
| 6 older onset, step 2, the day | 50 | all, and `percent` is an argument |

The two steps are two questions. Step 1 gives the `percent` that step 2 takes, and the caller passes it on.

The folder above, `native/onset`, is another and older proof. It reads one series of rain and shares nothing with this one.

    ./build.sh                                   # proofs, program, examples, tests: 3 minutes. What the area of a zone is stays unchecked
    ./build.sh lean                              # the same, and the area in Lean: 2 minutes more; unpacks Mathlib (3 GB) and removes it
    python3 breaks.py                            # deliberate mistakes: 5 minutes
    python3 lean/check.py breaks                 # the area in Lean alone, and mistakes in it: 3 minutes
    ../../build/onset_rain/onset IN OUT

## Input and output

IN is a row of whole numbers of 8 bytes, the lowest byte first, with a sign. They are counted from 0. OUT is text. `files.py` writes such files and reads the answer.

**Regions.** `2, row, col, down, across`, how many marks for land, the unit u, how many areas, how many outlines of the mainland. Then the marks (1 land, 0 none) row by row, the areas (code, then its outline), and the outlines of the mainland. An outline is: how many parts; for each part how many rings; for each ring how many corners, then x and y of each. Positions are in 1/u of a degree, u from 1 to 10^16. Answer: a line `region india` for each cell. Region 0 is no land.

**Onset.** `3, Y, season, row, col, down, across`, then nine numbers: how many regions, marks, lines of the table, years of rain, days, cells, years of stations, days, stations. Then the table (limit or -1, speed, margin for the regions 1 to 7), the regions, the marks for India, the rain at the stations (year, day, station), the rain of the cells (year, day, cell). The season is a calendar year. Answer: a line with the Kerala day, then a line `e day week mark` for each cell, or `-` for a cell of region 0. Days count from 0 for 7 May.

**Deviation and class.** `4, mean (0 totals, 1 ratios), gaps (0 skip, 1 strict), limits (0 manual, 1 older), P`, how many cells, lists for each cell (P + 1), numbers in each (28). Then the weights, and for each cell the season and the P past years. Answer: one line `deviation class numerator denominator`. The last two are the exact q, not in lowest terms. `-1000000 -1 0 0` is missing.

**Zone.** `61, pick (0 first, 1 largest), u, v`, how many boxes, how many parts. Then for each box `west, south, east, north, percent`, and then the parts of the outline as above. The corners are in 1/u of a degree and the sides of the boxes in 1/v, both from 1 to 10^16. With v = 10^15 all sides in the rule are whole. `percent` is a whole number. Answer: one line `zone percent`, the number of the box from 1 on and its percent.

**Older onset.** `6, percent, rank (0 line, 1 step), bins (0 eight, 1 seven), day (0 before, 1 on), own`, how many years, how many lists. Then for each year how many numbers and the numbers. Answer: one line `i day passed rose`.

A refused file has the one line `refused N`, and the program ends with 2. N is the number of the reason in the rule. It is 0 when the file does not fit: another first number, an argument that is not 0 or 1, or more or fewer numbers than it says.

## What is proved

From the characters of the input to the characters of each line, in total functions (`plan`, `lines`, `text_of`; the step between them that makes arrays is not total, see below):

- `Program.plan` ends for every input (`plan_told`), and what it gives is what the next two need. `Program.lines` gives the lines of `Program.output`, which is the definition, and `Program.text_of` their characters.
- The answers, the refusals and the characters are said a second time, on the numbers of the file by their place, in the files `*_told.ml`. A few words are in both statements: see below.

| File | What it says in other words |
|---|---|
| `numbers_told` | a number is read from its last byte to its first, without a bound; beyond 63 bits it counts as -2^62, which no range has |
| `region_told` | the outlines are what makes the numbers of the file when it is written down; the code is that of an area with no other behind it; the nearest cell comes before every other cell with a code by distance, then row, then column; India; which line is which cell, and how many there are |
| `onset_told` | the Kerala day by the stations that are dry; the box as a sum over all cells of the part with distance at most 10; the search; the way as the least whole number; the median by how many lags are below; e as the first day that is late enough; week and mark; which line is which cell |
| `deviation_told` | each daily number with the weight of its cell and its place; the exact q by products; the nearest hundredth by inequalities; the classes as 81, 41 and 40 percent of the normal |
| `older_told` | the place of each list as a formula; bins by a condition on the day; the limit by how many bins are below; the first bin and the first rise with none before |
| `zone_told` | for each box of the table: with `first` a box before the zone shares nothing, with `largest` no box shares more and one before it shares less; the zone shares something; the percent is that of its line; the outline is what makes the numbers of the file |
| `fraction_told` | the denominator of every shared area is above 0, so that products compare the areas |
| `*_faults_told` | each fault by name; an accepted file has none, a refused one has one of the reason that is written, and none of an earlier reason |
| `text_told` | the numbers are read back from the characters of a line, without a zero in front and without a minus before 0. No other characters are read back as these numbers |
| `program_told` | which question is asked, and that a refused file has one line |
| `shared_told` | what a sum and the larger of two numbers are |
| `unique_told` | the second statement leaves one answer |

[last_theorems.txt](last_theorems.txt) has the 58 last theorems word for word. `last.py` compares it with the sources, without comments, and with a checksum of the definitions that the statements are made of. The compiler has to know each of them.

### One answer

For an accepted file, each of these is a theorem of `unique_told.ml` or `text_told.ml`: what satisfies the second statement is what is given out.

| Theorem | |
|---|---|
| `region_only` | the region and the mark of a cell. The areas are any that make the numbers of the file, and the nearest cell any that comes before every cell with a code |
| `kerala_only`, `onset_only` | the Kerala day, and e, day, week and mark of a cell, for e from 0 to 3,000, a week from 0 to 116 and lags within 10^18, which the answer has |
| `deviation_only` | the deviation, the class, and the value of q. **Not the two numbers of q**: every pair with this value satisfies the statement, such as both doubled |
| `older_only` | the four numbers, for a limit that `is_limit` allows, with rain within 10^18 |
| `zone_only` | the zone and its percent. The outline is any that makes the numbers of the file, and the zone any box that wins against every box |
| `text_once` | the characters of a line |

The reason of a refusal is fixed by the `*_faults_told`: there is a fault with this reason and none with an earlier one.

### Words that both statements share

A mistake in such a word is in both statements. Each has laws of its own:

| Word | Fixed by |
|---|---|
| `Map_spec.byte`, `num`, `count` | `byte_in`: a byte is the code of the character at its place; `number_told`, `count_told` |
| `sum`, `larger` | `sum_told`: the last number and the sum of those before it; `larger_told`: one of the two, and none is above it |
| `behind`, the end of the lists of the older onset | `chain_is`, `chain_back` |
| `some_code`, whether any cell has a code | `no_area_told`, `some_area_told` |
| `refused`, by which a file is an accepted one | `none_before`, `one_said` |
| `output`, by which a question has its answer | `question_told` |
| `amount`, the area | nothing in Vox, Lean alone. Its arguments are the units and the sides of the box as their bytes in the file say, on both sides of the equator: `box_told` |

Without a second statement stay: the types of a line, a corner and an area; that a character is a whole number from 0 to 255 (trusted); and `parts_with`, the number of parts of an outline with a point, which `native/outline` proves to fit its definition. The words that only the second statement has, such as `none`, `at_place` and `is_first`, are short, and are read.

### The area of a zone

The area is `shared` of [native/overlaps](../../overlaps/README.md), used as it stands: slabs between the heights of corners and crossings, with the width on the middle line. The second shape is the box, as a ring of four corners. [zone_area.ml](zone_area.ml) only brings corners and boxes to one unit.

[lean/Zone.lean](lean/Zone.lean) proves for `amount` and `more` of that file, for every outline, every u and v above 0 and every box that is not turned round:

| Theorem | |
|---|---|
| `amount_is_area` | the amount is 100,000 times the area in square degrees (Lebesgue measure on the plane, from Mathlib) of the points that are in the outline and between the four sides. In the outline: in at least one part, by an odd number of rings, each by an odd number of sides to the east |
| `more_is_larger` | `more` of two boxes holds exactly when the area of the first is larger |
| `more_than_zero` | a box shares something exactly when that area is above 0, so a border alone does not count |

So the numbers that the choice compares are the real areas. This has limits:

- Lean speaks of `zone_area.ml` and `area_spec.ml` as the translator of native/overlaps writes them in Lean. That it writes them faithfully is by reading, and so is that `lean/check.py` puts the two files together rightly: it takes away one `open` and the prefix `Area_spec.`.
- Vox does not see these theorems, and Lean does not see the file. That both speak of the same `amount` with the same arguments is by reading. Vox proves which numbers of the file are given to `amount`: `box_told` in `zone_faults_told.ml`.
- Vox itself knows of the area only that its denominator is above 0. **A mistake in the area that the definition and the code share passes `./build.sh` unless a test hits it.** `./build.sh lean` rejects it when it is one of `zone_area.ml` or `area_spec.ml`: Lean then proves `amount` as they have it, within the first two limits. Without `lean` the last line of `build.sh` says that this is not checked.

`Bigint`, without a bound: areas, distances, corners, q and all sums over cells in the deviation, limits of the older onset, the length that a file should have. Machine numbers of 63 bits: numbers of the file, days, places, the rain of a box, the sum of a week, the sum of a bin. For these the ranges of the rule keep every sum far below 2^62, and the laws show it for the weeks and the bins.

## What is only tested

- `run.ml` (13 lines): opening files, writing, the exit code. `runner_test.py` compares bytes: files of 0 to 2,049 zeros and up to 120 MB, an error channel that is closed or full, one file for both, a pipe, limits on the size of the file as a full disk, a million lines, a stack that is too small, and that OUT is as it was when there is no answer.
- That the examples of the rule come out: `examples.py` has 1,063 inputs, those of sections 2 to 6, and others for ties, exact limits, every refusal and their order, parts of 1 to 40 and of 600 rows or columns, nine years of rain, rain of 1 to 2 m a day, 100,000 cells in 46, 90 and 112 MB, an answer line of more than 5,000 digits, and outlines south of the equator, with rings of 5 to 120 corners and with up to 61 parts.
- Time and memory.

The program has not been run on real rain.

`against_reference.py` compares every number of the answers and the reason of each refusal with [reference/dry_weeks](../../../reference/dry_weeks), a second program that another author wrote from the rule alone: 22,500 made-up cases with three seeds, the zone among them, no difference. All of twelve mistakes planted in the second program outside the zone show as differences, and so do all of four in the zone. For the zone `examples.py` has also 150 made-up tables and outlines of triangles, each with both picks, whose exact shares are found in another way, north and south of the equator and with a corner in the middle of each side: the triangles are cut at the four sides, and the area is the sum of products of the corners. Parts with up to 12 holes and rings that cross themselves are there too, also within one strip of a hundredth of a degree.

## What is trusted

- Vox, Z3, the OCaml compiler and its `Bigint`, and the array library of Vox. `build.sh` ends when that library is another one. It prints the paths and checksums of the compiler and of Z3, and ends when they are not those that the proofs were made with, unless `OTHER_TOOLS=1` is set. It also ends when `native/areas/voxc`, which calls the compiler, or `native/library/fill.ml` is another one, and takes away the variables that would change the libraries or flags of the compiler or leave out tests of Python.
- For the area of a zone also Lean, Mathlib and the translator of native/overlaps.
- One line in `land_cover_years/map_spec.ml`: the code of a character is from 0 to 255.
- `Program.space` makes the arrays for the onset. It has three lines, which `build.sh` wants word for word: three calls of `Fill.blank`, with lengths from `sizes`, which is total and proved. What it gives has the right lengths, which is proved. That it ends is not.
- That a point is in an outline by the even-odd rule is the definition of `native/outline`. Its laws are proved there. Here it is said again only as a part with an odd number of rings around the point.

## Not said

- Whether the rule is a good one, or is what the CoRE Stack computes.
- The accepted answer of the regions names one nearest cell. That the code finds it by columns is proved, but not how long it takes.
- That a box of the table lies on the earth is not asked, as the rule does not ask it.
- With `ratios` the denominator grows with each cell, and the time with the square of their number: 4 seconds for 5,000 cells. 100,000 are allowed and would take about half an hour.
- What happens without enough memory. Seen: with 490,000 lines and a stack of 1,000 words the program ends with 3. With a stack of 50 words or less OCaml ends it itself by signal 6, and so it does for a file of 2^47 bytes that has nothing in it but its length. With a file of 2^40 bytes the system ended it by signal 9. None of these is the code of a refusal or of an answer.

## Inputs without effect

A proof cannot show that an input was forgotten in every statement. `effects.py` changes each number of an input alone, 6,746 numbers in 19,239 runs. Each has an effect. These can only lead to a refusal, never to another answer, and the test names them one by one:

- how many things there are, in every file: with another number the file has another shape;
- `Y` of the onset: more years are more numbers. Which years count is said by the season;
- the first column of the part in the onset: only the row is on the way north;
- the corners of an area with code 0;
- rain and stations of the years after the season (point 5 of section 7);
- stations before 21 May, day 14, as the first pair can end on 22 May;
- stations on 30 and 31 August: without one of them there is no other pair behind;
- rain of the cells before day 14;
- days 365 and 366 in the older onset, which are in no bin.

## Deliberate mistakes

`breaks.py` has 196:

- 113 in the definition and in the code alike, so that only a second statement can see them: a file of laws fails for each. Seven of them are in a word that both statements share, at the end of a file, in the characters, or in the box in both statements.
- 38 in the code alone, and its proof fails.
- 2 in `plan`, which raises or does not end for a file of 512 bytes. Only `plan_told` fails.
- 7 in the area of a zone. **Vox accepts them**, and `examples.py` fails: holes that are lost when there are three or more, crossings within one part that are not looked for, parts that are lost behind a far one or behind the first twenty, corners behind the fourth, strips that begin too late south of the equator, a box that is too high.
- 15 in `run.ml`, `space` and `Fill.blank`, which are not proved, and `runner_test.py` or `examples.py` fails.
- 21 in the sources or tools of `build.sh`, which ends: steps on trust, a theorem that is gone, stands in a comment, says less or need not be total, a definition that says nothing, a file off the list, an old compiled file, another compiler, solver, `voxc` or `fill.ml`.

`lean/check.py breaks` has 22. Lean rejects 18 of them: 14 are in `zone_area.ml`, such as other units, x and y changed or square centimetres, and 4 in a copy of `area_spec.ml`. The seven of the area above are among them. In the other 4 Lean finds nothing wrong, and the comparison with [lean/Said.txt](lean/Said.txt) refuses them: a hidden notation, names of our own in the place of real ones, a statement that says less, and a second `more` behind a definition so deep that the translator drops what follows it. That file has the theorems and the translated definitions as Lean has read them, without notations and with the full names, and was read beside the files that it comes from.

## How unclear places were read

- A side of a box that is a number beyond 63 bits, or -2^62 itself, is refused with 2. A number of boxes below 0 is refused with 0, and none or 21 with 2.
- The zone has its percent beside it. The rule asks for the number alone.
- The rule has no reason for a file that is cut off. Here it is 0, and comes before all others.
- e is rounded up once for the way and once for the lag, and then the larger is taken. This is the same as the larger one rounded up.
- An unknown first number, and an argument that is not 0 or 1, are refused with 0 too: the rule names them in no reason.
- For a cell that is no land the mark for India is 0, also inside the mainland.

## Reused

`Area_spec` of `native/overlaps`, with `Ground_spec` that it names, and its proofs in Lean, `Digits`, `Map_spec`, `Rounding`, `Fill`, `Product` and the window of `native/outline` fit as they are. `trees/made.ml` did not: its argument `ok` has no mode, so it takes no array of arrays. `arrays.ml` is a copy with `ok : 'k @ total immutable -> ...`, and that is the smallest change that `made.ml` would need. `Digits.write` needs a long division for each digit. `writing.ml` takes 18 at once and is proved to give the same characters.

## Speed

On an Apple M-series Mac mini with other work on it, by `speed.py`: 700 by 700 cells with 4,900 areas of 200 corners 1.3 s; the onset for 4,900 cells and 45 years 2 s; the deviation of 5,000 cells and 44 past years 0.1 s for `totals`, 4 s for `ratios`; the zone of an outline of 50,000 corners 5 s, and of 200 parts with 500 corners that overlap 6 s. The area is found in strips of a hundredth of a degree, so the time grows with the height of the outline.
