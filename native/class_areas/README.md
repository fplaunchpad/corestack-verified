# Areas of classes in a watershed, proved in Vox

The rule in words is [rule.md](../../experiments/coverage/class_areas/rule.md). For any table of figures, and for each table of its section 4, the program gives the area, what is open, the area below and the share in every watershed.

```
native/class_areas/build.sh             # checks every proof, builds the runner, runs the 61 worked examples
python3 native/class_areas/check.py     # random cases against plain Python
python3 native/class_areas/breaks.py    # deliberate mistakes, each has to be rejected
native/class_areas/speed.py             # time and memory on 20 maps of 25 million pixels; needs numpy
```

## What is proved

- **Every table** (`area_spec.ml`, `area_sheet.ml`). For every input the program returns nothing when the input is outside the ranges of section 2, and otherwise the area, open, below and rounded share of every figure in every watershed. No number overflows: areas reach 2 x 10^18, and products with 1,000,000 are made without a limit.
- **The same in other words** (`plain.ml`, `says.ml`). Selections are said by counting tests, areas as pixels in a row times the area of one, and a share as the nearest millionth.
- **Every entry** (`entries.ml`). The figures of 31, 117, 118, 201, 208, 211, 214, 241, 337 and 338 are said from the raw classes ("class 6 or 7, with trees in most years"), without fills, tests or selections. This is proved from the table in `tables.ml`, for all its figures and arguments.
- **118 with every year known** (`known_years.ml`). Nothing is open, and the intensity is 1, 2 or 3 crops for each pixel times its area, over the area ever cropped.
- **Laws for any table** (`laws.ml`). Take any way to fill in the classes that are missing after step 1. The new area is at least *area*, and at most *area* plus *open* times the sum of the weights; for one term of weight 1 that is *area* + *open*. Exchanging two pixels of a row changes nothing. Neither do the classes of pixels with id 0, one more such pixel in every row, or one more row of them. An input has one answer.
- **Refusals** (`refusal.ml`). A refused input has a fault, with its place. An accepted input has none, wherever one looks. The limits are written a second time there.
- **Files** (`program.ml`, `format_laws.ml`, `told.ml`). What is read was written so, and what is written is read. The proof covers which row of the file is which row of which map, and which place of an output line has which result.
- `run_told` in `told.ml` states the second wording, the entry and the refusals for the result that the program itself returns. The laws of `laws.ml` and `known_years.ml` hold for every sheet or column with that meaning; they are not repeated there.

## What is not proved

- `run.ml`: opening files, bytes to numbers, and writing characters.
- `Program.run` and `run_text` are not `@ total`. `Fill.blank` makes arrays and stops the program without memory, and lists too long to count raise `Out_of_memory`. All else in the proof is `@ total`.
- The depth of the stack. Lists of the header, of the output line and of a text file are built by recursion.
- That the maps have the meaning that the table expects, or the right order.
- Vox, Z3, the OxCaml compiler, and the array primitives of the Vox library.

## Input and output

`run HEADER PIXELS` reads two texts of whole numbers with blanks or line ends between them. The header is a table and then `W H D K`, the numbers of watersheds, rows, columns and maps, and then `H` areas of a pixel, one for each row.

| Table | Numbers |
|---|---|
| any | `0`, `K` and `K` fills, the number of figures, and the figures |
| 31, 201, 208, 211, 241 | the number of the entry |
| 117 | `117 LAST`, the last year |
| 118 | `118 LAST N` and `N` wanted years |
| 214 | `214 1` density, `214 2` height, `214 3` change |
| 337 | `337 N` and `N` ranges, each `LOW HIGH` |
| 338 | `338 YEARS N` and `N` ranges |

A figure is the number of terms, each a weight and a selection, and then `0`, or `1` and the selection below. A selection is `1` for *all* or `2` for *any*, the number of tests, and the tests. A test is a map from 0 on, the number of ranges, and the ranges.

`PIXELS` has the `H` rows of ids, and then the `H` rows of each map, `D` numbers in a row. A missing class, fill or result is -1,000,000. `run -b HEADER PIXELS` takes the same numbers as 32-bit integers with a sign, lowest byte first.

The output is `refused`, or a line for each watershed: its number, its area, and `area open below share` for each figure in the order of the table. Shares are in millionths.

Example: `0 1 -1000000 1  1 1 1 1 0 1 8 8 1 1 0  1 1 4 1 1000000` with the pixels `1 1 1 1  8 8 6 -1000000` gives `1 4000000 2000000 1000000 4000000 500000`.

## Kinds of holes

| Kind | What holds it |
|---|---|
| Refuses everything | `refusal.ml`: a refusal has a fault that is named, in limits written a second time |
| Empty after a refusal | there is one stage; a refusal gives no results at all |
| Same mistake twice | `plain.ml` for the figures and entries, `refusal.ml` for the limits, `header_says` and `line_says` for the files. Not for the words of a figure in the header of any table, nor for 117, 118, 337 and 338 there: these are held by round trips and by `check.py`, which is a test |
| One direction | refusals, missing results and *open* are stated as equalities |
| Length or outside | lengths of all columns and the number of figures are proved; id 0 is held by `outside`, `wider` and `longer` |
| Empty hypothesis | arrays that the caller gives are asked for only by length, and `run` makes them |
| Claims too much | nothing but reading: the README was compared with the statements by its author only |
| Unlinked argument | `is_input` ties the input to the header and the rows; `bad_shape` says when they do not fit |
| The runner is not proved | `run.ml` has 29 lines of code; `check.py` tests it with both forms of pixels; `edges.ml` tests the proved part only |
| May stop or never end | all but `run` and `run_text` is `@ total`; nothing holds the depth of the stack |

## How unclear words are read

- 117 gives only *ever*; 118 gives the list of section 7.2.
- A figure whose entry names no "of" has no share: *eligible* of 201, loss and degradation of 208, the first four of 211, and all of 214 and 241.
- Water of the classes 2, 3 and 4 in 211 makes three figures.
- A missing class that has a fill is known. "Every way to fill in" is about the others.
- The grid is a rectangle, so a pixel with id 0 is added as a column or a row.

## Speed

20 maps of 25 million pixels and 10,000 watersheds on an Apple M-series Mac mini with other work running: entry 118 with 20 wanted years (121 figures) took 32 to 47 seconds in three runs with different classes, and 338 about 5 seconds. Both used 5.3 GB. The maps are made up.
