# The onset of the monsoon and the deviation of the rain

A program in Vox (OCaml with refinement types, proofs by Z3) for [rule_1.md](../../../experiments/coverage/drought/rule_1.md): the region of each rain cell, the day on which the monsoon sets in, the rain of four weeks against the normal, its class, and the day of the older onset.

| Section of the rule | Entry | Here |
|---|---|---|
| 2 regions and India | 52 | all |
| 3 onset | 51 | all |
| 4 deviation, 5 class | 53, 54 | all |
| 6 older onset, step 2, the day | 50 | all, and `percent` is an argument |
| 6 older onset, step 1, the zone | 50 | **missing** |

Step 1 needs the exact area of a union of outlines inside a box. No proof in this repository has one.

The folder above, `native/onset`, is another and older proof. It reads one series of rain and shares nothing with this one.

    ./build.sh                                   # proofs, program, examples, tests: 1.5 minutes
    python3 breaks.py                            # deliberate mistakes: 3 minutes
    ../../build/onset_rain/onset IN OUT

## Input and output

IN is a row of whole numbers of 8 bytes, the lowest byte first, with a sign. They are counted from 0. OUT is text. `files.py` writes such files and reads the answer.

**Regions.** `2, row, col, down, across`, how many marks for land, the unit u, how many areas, how many outlines of the mainland. Then the marks (1 land, 0 none) row by row, the areas (code, then its outline), and the outlines of the mainland. An outline is: how many parts; for each part how many rings; for each ring how many corners, then x and y of each. Positions are in 1/u of a degree, u from 1 to 10^16. Answer: a line `region india` for each cell. Region 0 is no land.

**Onset.** `3, Y, season, row, col, down, across`, then nine numbers: how many regions, marks, lines of the table, years of rain, days, cells, years of stations, days, stations. Then the table (limit or -1, speed, margin for the regions 1 to 7), the regions, the marks for India, the rain at the stations (year, day, station), the rain of the cells (year, day, cell). The season is a calendar year. Answer: a line with the Kerala day, then a line `e day week mark` for each cell, or `-` for a cell of region 0. Days count from 0 for 7 May.

**Deviation and class.** `4, mean (0 totals, 1 ratios), gaps (0 skip, 1 strict), limits (0 manual, 1 older), P`, how many cells, lists for each cell (P + 1), numbers in each (28). Then the weights, and for each cell the season and the P past years. Answer: one line `deviation class numerator denominator`. The last two are the exact q, not in lowest terms. `-1000000 -1 0 0` is missing.

**Older onset.** `6, percent, rank (0 line, 1 step), bins (0 eight, 1 seven), day (0 before, 1 on), own`, how many years, how many lists. Then for each year how many numbers and the numbers. Answer: one line `i day passed rose`.

A refused file has the one line `refused N`, and the program ends with 2. N is the number of the reason in the rule. It is 0 when the file does not fit: another first number, an argument that is not 0 or 1, or more or fewer numbers than it says.

## What is proved

From the characters of the input to the characters of each line, in total functions:

- `Program.lines` gives the lines of `Program.output`, which is the definition, and `Program.text_of` their characters.
- Everything is said a second time, on the numbers of the file by their place, in the files `*_told.ml`:

| File | What it says in other words |
|---|---|
| `numbers_told` | a number is read from its last byte to its first, without a bound; beyond 63 bits it counts as -2^62, which no range has |
| `region_told` | the outlines are what makes the numbers of the file when it is written down; the code is that of an area with no other behind it; the nearest cell comes before every other cell with a code by distance, then row, then column; India; which line is which cell, and how many there are |
| `onset_told` | the Kerala day by the stations that are dry; the box as a sum over all cells of the part with distance at most 10; the search; the way as the least whole number; the median by how many lags are below; e as the first day that is late enough; week and mark; which line is which cell |
| `deviation_told` | each daily number with the weight of its cell and its place; the exact q by products; the nearest hundredth by inequalities; the classes as 81, 41 and 40 percent of the normal |
| `older_told` | the place of each list as a formula; bins by a condition on the day; the limit by how many bins are below; the first bin and the first rise with none before |
| `*_faults_told` | each fault by name; an accepted file has none, a refused one has one of the reason that is written, and none of an earlier reason |
| `text_told` | the numbers are read back from the characters of a line |
| `program_told` | which question is asked, and that a refused file has one line |

`Bigint`, without a bound: distances, corners, q and all sums over cells in the deviation, limits of the older onset, the length that a file should have. Machine numbers of 63 bits: numbers of the file, days, places, the rain of a box, the sum of a week, the sum of a bin. For these the ranges of the rule keep every sum far below 2^62, and the laws show it for the weeks and the bins.

## What is only tested

- `run.ml` (13 lines): opening files, writing, the exit code. `runner_test.py` compares bytes: one file for both, a pipe, limits on the size of the file as a full disk, a million lines, a stack that is too small.
- That the examples of the rule come out: `examples.py` has 358 inputs, those of sections 2 to 6 but for the zone, and others for ties, exact limits, every refusal and their order.
- Time and memory.

The program has not been run on real rain.

`against_reference.py` compares every number of the answers and the reason of each refusal with [reference/dry_weeks](../../../reference/dry_weeks), a second program that another author wrote from the rule alone: 18,000 made-up cases with three seeds, no difference. All of twelve mistakes planted in the second program show as differences. The zone is left out, as this program does not make it.

## What is trusted

- Vox, Z3, the OCaml compiler and its `Bigint`, and the array library of Vox. `build.sh` ends when that library is another one.
- One line in `land_cover_years/map_spec.ml`: the code of a character is from 0 to 255.
- `Program.space` makes the arrays for the onset. What it gives has the right lengths, which is proved. That it ends is not.
- That a point is in an outline by the even-odd rule is the definition of `native/outline`. Its laws are proved there. Here it is said again only as a part with an odd number of rings around the point.

## Not said

- Whether the rule is a good one, or is what the CoRE Stack computes.
- The accepted answer of the regions names one nearest cell. That the code finds it by columns is proved, but not how long it takes.
- With `ratios` the denominator grows with each cell, and the time with the square of their number: 4 seconds for 5,000 cells. 100,000 are allowed and would take about half an hour.
- A file that is too large for the memory, or a stack that is too small, ends with 3. No law says when.

## Inputs without effect

A proof cannot show that an input was forgotten in every statement. `effects.py` changes each number of an input alone, 6,697 numbers in 16,365 runs. Each has an effect. These can only lead to a refusal, never to another answer, and the test names them one by one:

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

`breaks.py` has 121, all rejected. 76 are in the definition and in the code alike, so that only a second statement can see them: a file of laws fails for each. 33 are in the code alone, and its proof fails. 7 are in `run.ml`, and `runner_test.py` fails. 5 are steps on trust, or a search for them that fails, and `build.sh` ends.

## How unclear places were read

- The rule has no reason for a file that is cut off. Here it is 0, and comes before all others.
- e is rounded up once for the way and once for the lag, and then the larger is taken. This is the same as the larger one rounded up.
- An unknown first number, and an argument that is not 0 or 1, are refused with 0 too: the rule names them in no reason.
- For a cell that is no land the mark for India is 0, also inside the mainland.

## Reused

`Digits`, `Map_spec`, `Rounding`, `Fill`, `Product` and the window of `native/outline` fit as they are. `trees/made.ml` did not: its argument `ok` has no mode, so it takes no array of arrays. `arrays.ml` is a copy with `ok : 'k @ total immutable -> ...`, and that is the smallest change that `made.ml` would need. `Digits.write` needs a long division for each digit. `writing.ml` takes 18 at once and is proved to give the same characters.

## Speed

On an Apple M-series Mac mini with other work on it, by `speed.py`: 700 by 700 cells with 4,900 areas of 200 corners 1.3 s; the onset for 4,900 cells and 45 years 2 s; the deviation of 5,000 cells and 44 past years 0.1 s for `totals`, 4 s for `ratios`.
