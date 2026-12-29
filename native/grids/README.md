# Grids and tables

The [rule](../../experiments/coverage/shapes/rule_2.md) in Vox, sections 2 to 12 with section 1, with all choices as arguments: cells of a grid over a tehsil, share of crops in a cell, tables joined by a key, area of a pixel, most frequent class over years, soil values on wanted land, greenness without its bad dates, fire figures of a watershed, ranges of a profile as intervals, curve number of dry soil, slope as a gradient.

All eleven sections are **one program and one proof**, one question per line. No section became so large that it needed a program of its own.

```
native/grids/build.sh     # proves everything, links the runner and tests it, about 5 minutes
native/grids/breaks.py    # deliberate mistakes, two at a time, about 47 minutes
```

Run `build.sh` by its name, not as an argument of a shell: its first line keeps functions of the shell and `BASH_ENV` out.

## Input and output

`native/build/grids/grids IN OUT` writes one line for each line of IN. A line is one question. Its words are whole numbers, decimal and of any size, with blanks, tabs or returns between them. The first is the section of the rule.

A *list* is its length and then its members. A *maybe* is `0`, or `1` and a number. A *text* is its length and the numbers of its characters in Unicode, and `-1` when it is missing. An *outline* is a list of parts, a part a list of rings, a ring a list of corners, and a corner is `x y`. A *table* is a list of texts, the columns, and a list of lines, each a text, the key, and a list of texts, the values.

| Line | Arguments |
|---|---|
| `2 by holes side least` outline | `by`: 0 `whole`, 1 `parts`. `holes`: 0 `keep`, 1 `fill` |
| `3 over`, list of crops, list of cells | a cell is a list of maybes |
| `4 join twice clash` table, list of tables | `join`: 0 `inner`, 1 `left`. `twice`: 0 `all`, 1 `refuse`. `clash`: 0 `first`, 1 `last`. A further table is `0`, absent, or `1` and a table |
| `5 a b d e` | nanometres |
| `6 gaps tie Y`, list of pixels | `gaps`: 0 `vote`, 1 `skip`. `tie`: 0 `low`, 1 `middle`, 2 `late`, 3 `none`. A pixel is a list of Y maybes |
| `7` list of land, list of values, list of classes | values and classes are maybes |
| `8 end first last`, list of dropped weights, list of dates | `end`: 0 `without`, 1 `with`. A date is `day` and two maybes, value and weight |
| `9 Y least`, list of pixels | a pixel is `part` and three maybes: `power`, `peak`, `days` |
| `10` text | |
| `11` maybe | |
| `12 0`, or `12 1 n d` | T is n / d, with d above 0 |

An answer is `0` and then:

| Section | |
|---|---|
| 2 | the number of shapes; for each the number of its kept cells, `i j share` for each, and `left`, a maybe |
| 3 | for each cell its pixels, b, the share, a maybe, and 1 when it is kept |
| 4 | list of columns; the number of lines; for each its key, its values, and the list of its columns in doubt; list of the numbers of the absent tables |
| 5 | the area |
| 6 | for each pixel the class, a maybe, the votes of a leader, the known years, and 1 when tied |
| 7 | for each pixel a maybe, and then the five numbers |
| 8 | for each date a maybe; the mean, a maybe; k; n |
| 9 | mean power, peak and days a year, maybes; the two sums of `part` |
| 10 | list of cuts, and then the labels, one more than cuts |
| 11, 12 | a maybe |

Any other line is a reason. In section 4, *Twice* has the place of the table behind it, and in section 10 all but *Long* have the place of the piece.

| Number | Reason |
|---|---|
| 1, 2 | a word is no whole number; the numbers are no question |
| 20 to 24 | *Long*, *Side*, *Least*, *Corner*, *Large* |
| 30 to 33 | *Long*, *Over*, *Crops*, *Code* |
| 40 to 44 | *Long*, *Names*, *Fields*, *Twice*, *Large* |
| 50, 51; 60, 61 | *Grid*, *Flat*; *Years*, *Code* |
| 70 to 74 | *Long*, *Map*, *Land*, *Code*, *Value* |
| 80 to 84 | *Long*, *Window*, *Day*, *Value*, *Weight* |
| 90 to 94 | *Long*, *Years*, *Least*, *Part*, *Value* |
| 100 to 104 | *Long*, *Text*, *Number*, *Single*, *Order* |
| 110; 120 | *Number*; *Slope* |

The program ends with 0 when OUT is written, also when lines are refused; with 1 for wrong words behind its name; and with 3 when a file cannot be read or written, a reader goes away, the stack is full or anything else that it is told of fails.

## Proved

For every input, from its characters to those that are given out. The statements are written out in `build.sh`, the *contract*, and in [words.ml](words.ml), which has an equation with full names for each word of the second statement. `build.sh` holds `words.ml` to a checksum. A script wrote its equations down from the sources, so they show that a word is not changed later; that they are right was read, not proved.

1. **The definition.** The pieces that [program.ml](program.ml) gives, one after the other until there is none, are the text of the definition.
2. **The second statement.** Each line is also right by the files `plain*.ml`.
3. **One answer only.** Two lists of lines that are both right by the second statement for one input are equal, character by character, also for refusals and lines that are no question. The input can be cut into lines, and a line into words, in one way only.

| Figure | Definition | Second statement |
|---|---|---|
| 2, cells | by i and j, from the frame | numbered from 0 through the columns; frame from the list of all x and of all y |
| 2, `left` | whole less the sum of the kept areas | the kept areas taken away one by one |
| 3, a and b | pixel by pixel | class by class, from 1 to 13 |
| 4, lines | for each first line the ways through all tables | table by table, all lines so far replaced |
| 4, values and doubt | from the first known value | the list of known values: its last or first, and whether two of them differ |
| 5 | the amount without its sign | the larger product less the smaller |
| 6, leaders | the largest number of votes, and who has it | who has no other above |
| 6, `middle` | the smallest distance while going through the years | distances from 0 up, the earlier year first |
| 7, five numbers | five cases, each counted | two counted, the others by what is left |
| 8, window | first ≤ day and before the end | all less those before and those after |
| 9, sums | over pixels with a number | over all, less those without |
| 10, reading | from left to right, digit by digit | by commas and points, digits by their places |
| 10, cuts | sorted limits, those where the label changes | each time the smallest change above the last |
| 12 | halving between 0 and 1.6 · 10^10 | adding powers of two |
| refusals | what is inside each range, one `if` after the other | what is outside; the first in a list of reasons that holds |
| nearest | one division | the quotient, and one more when half or more is left |

### Areas in section 2

What an outline and a square share is worked out from **cells** in both statements: the plane is cut at the height of each corner and each crossing, and between two heights by the sides. The contract says what they are, for points (x / n, y / n) with whole numbers x, y and n above 0. When a point is in an outline is said anew there: an odd number of sides of one of its parts is passed to the east.

- `one_cell`: a point is in at most one cell. `all_of_cell`: the points of a cell are all in the outline and the square, or none is, and its area counts exactly in the first case. `no_cell`: a point in no cell is not in both, or it is on one of the lines of `lines_of_both`, and `true_lines` says that each of these is a true line and not the whole plane.
- `cell_areas`, `areas_of_both`: the area of a cell is half the sum of its widths at the bottom and the top times its height, and is not below 0. `added_right`: areas are added as fractions.
- `shared_is`, `sum_none`, `sum_one_more`: the area that two outlines share is the sum of those of the cells in both. `shared_is` alone only gives the sum a name: it says something together with the other two, and with `one_cell` and `all_of_cell`, which say what the cells are.
- `rectangle_is`: the points of a square. `square_there`, `squares_apart`: each point of the shape is in one of the squares of its grid, and only in one.

That the area between two level lines and two straight sides is that of the trapezium, that finitely many lines have no area, and that areas of cells may be added, is **not proved in Vox**: Vox has no areas of the plane. `left` is measured against what the frame shares with the shape. That this is the sum over all squares is not proved either; it is plane geometry.

### Other laws of the contract

`division` and `one_quotient`: what `/` and `mod` give, for each divisor above 0; `nearest_is`; `none_given` and `first_given`, the first reason that holds; `cuts_right`, the cuts grow and the labels give each value its own, and `no_other_cuts`, there is no other way to write this, so also no shorter one; `few_lines`, a joined table that is not refused has at most 10,000,000 lines after each of its tables, with those that met none among them (it does not say that every table within this limit is answered: that *Large* refuses no more is in the equation of `one_large`); `gradient_is`, the two inequalities of the rule; `largest_divides`, lowest terms. The laws `any_...` make a thing of each type from any parts, so no type leaves something out, and `all_questions`, `no_pixels`, `one_pixel_more`, `one_letter_more`, `no_character`, `one_line_more`, `tables_are_asked`, `slopes_are_asked` and their like say what is a question. `is_asked` and `only_asked` say that a line is one exactly when it is what `asked` writes for one.

Every function is total: `marks.py` asks the compiler for each one, and `native/total.py` lists no theorem. So the program has an answer for every input if there is room for it.

**To read**, if one wants to know what is stated: the contract in `build.sh`, between `cat > $out/contract.ml` and `END`, and `words.ml`. The same words with explanations are in the `plain*.ml` files, [asked_spec.ml](asked_spec.ml), [text_laws.ml](text_laws.ml) and at the end of [whole_laws.ml](whole_laws.ml).

| Word without an equation | Why, and what says what it is |
|---|---|
| types | a type has no equation; the laws `any_...` |
| `Said_laws.question_in` | it looks for a question; `is_asked` and `only_asked` |
| `Text_spec.lines_from`, `output` | the way of cutting, and the lines of the definition; `no_other_lines`, `no_other` |
| `Program.next`, `first`, `is_place` | how `run.ml` asks; `contract` asks in the same way |
| `Vox_iarray.at`, `Vox_string_view.contents`, `Maps_spec.code_of`, `Bigint`, `Iarray.length` | trusted |

**Shared by both statements**, so a mistake in one of these would be in both:

| Shared | What fixes it |
|---|---|
| the cells of an outline and a square, `cell_area`, `both_sum`, `shared_area` | the laws of areas above, but for what is said there not to be proved; `shared_is`, `sum_none` and `sum_one_more`: the shared area is the sum over the cells that are in both, for any number of cells |
| `asked`, which number of a line is which | its equation, and the table above, by reading. `effects.py` |
| the types of a question; `Join_spec.gift` and `row`, a line so far; `Profile_spec.form`, a piece that is read | types only, without a function |
| `wanted_below` in the laws of cuts | `no_other_cuts` |

By reading only: that both statements say what the rule says. **A mistake made alike in both passes every proof.** Against that there are the examples; `ALIKE` below checks how much they are worth.

## Where each input is used

`effects.py` changes each of 378 numbers of 17 questions alone, and lists the 36 that never lead to another answer, with the reason. Some of them follow from the rule and may surprise:

- `side` and `least` of section 2 decide on every cell. With `fill` the corners of holes are looked at for *Corner* and counted for *Long*, and play no other part.
- `twice` changes no answer; it can only refuse. `clash` matters only where a column is in doubt or a value is missing.
- Y of section 6 is the number of maybes in each pixel, so another Y alone makes the line no question.
- A weight of section 8 plays no part when no weight is dropped or its value is missing, but it is looked at for *Weight*.

## Which lines a join lost

An answer of section 4 does not say how many lines of the first table met none. With `inner` they are missing without a word. In Chintamani 78 of 2,676 water bodies are lost when they are joined to the layers of crops, drought or wells by the watershed, and 10 of the 20 largest are among them. With the layer of greenness, which has as many watersheds but six others, 218 are lost.

The question can be asked so that they are seen, with the same program and the same rule. Give each further table one column more, its *mark*, with a value on each line, and join with `left`. The lines with a value in each mark are the lines of `inner`, in the same order, and the others are those that `inner` leaves out. The contract has this as `left_and_inner` and `mark_seen`, with the equations of all words in it, and `one_table_more` says that a column in front with one value on all lines is enough, for tables of any size. `examples.py` has an example, *4, which lines met none*. The conditions:

- The name of a mark is in no other table, the first one included, and it has a value on every line. An absent table has no mark: it takes no line away.
- With `all` and several further tables a line that met none in one can come several times, once for each line that it met in another. So to count lost lines, give the first table a column with the number of the line, and count each number once. With `refuse` each comes once.
- A table of 1,000 columns is *Long* with one more, and `left` can be *Large* where `inner` is not, as the lost lines are counted too.

## How the rule was read

The rule left room in these places. None changes an example.

1. **2.8 has one entry for two choices.** For no part the table says "`parts`: no shape" and `left` "missing". Without a shape there is no `left`, so *missing* is read as that of `whole`.
2. *Area of the shape*, the base of `left`, is what its frame shares with it. A shape has points only within its frame.
3. *Long* in section 2 counts the outline itself as one: 100,000,000 with it are allowed.
4. *Fraction* in section 12: T can be given in any terms and is reduced first, so 2/200 is 1/100. A denominator of 0 or below makes the line no question.
5. *A list that is longer or shorter than the one it belongs to* in section 6: a pixel with another number of years than Y makes the line no question, whatever else would be refused. With Y below 1 a pixel has no year, and the reason is *Years*.
6. *Characters of Unicode*: 0 to 1,114,111 without 55,296 to 57,343. A text with another number makes the line no question.
7. *The first `-` after a digit*: any digit earlier in the piece, also in a piece that has none of the forms. For these forms it is the same as directly behind a digit and blanks.
8. *Text* for each other blank, such as a tab or U+00A0, in section 10.
9. *Twice* gives the place of the table, and not of the line or the key. A key twice in the first table is no reason.
10. The rule names no limit for the lists of crops, of land and of the texts of a table, so there is none.
11. *Peak* needs no `part` of a certain size, as the rule says; `power`, `peak` and `days` of a pixel are each missing for itself.
12. In section 4 a line of the first table whose key is missing meets nothing, also when a further table has missing keys.

No other contradiction was found in the rule.

## Tested only

- [run.ml](run.ml), which opens, reads and writes: `runner_test.py`, 424 checks, byte for byte. Among them are a full disk, pipes and a reader that goes away, one file for both, names of files and settings of the caller of many kinds, 270,000,000 bytes to read and as many given out, a full stack and standard error closed.
- Time, stack and memory, of which the proofs say nothing.
- `examples.py`: 550 lines, with all examples of the rule, the limits on both sides, neighbours in the order of the refusals in one question, values below 0, characters that look like others, and each figure of section 9 missing alone.
- `model.py`, the rule once more in Python, with areas from strips that go from north to south: 10,000 made-up questions in each run of `runner_test.py`. The same author wrote it, so it finds slips and no wrong reading.
- [against_reference.py](against_reference.py) asks a [second program](../../reference/shapes/README.md), which another author wrote from the rule alone, the same made-up questions, and compares every number, text and reason: 66,027 questions, no difference. It sees all of 32 mistakes planted in a copy of the second program. Lists that are too long are not compared.
- `breaks.py` plants mistakes:

| Kind | Mistakes | Found by |
|---|---|---|
| BOTH, SHARED: in the definition; in what both statements use | 129, 16 | a proof, or the equations of `words.ml` |
| CODE, LOOSE: in the code; in the second statement | 34, 47 | a proof, or the equations |
| ALIKE: those of BOTH and SHARED, alike everywhere, so that no proof fails | 142 | `examples.py` |
| LIMITS: a number of the refusals one higher or one lower | 136 | `examples.py` or `runner_test.py` |
| TESTS, RUN: only for large inputs; in `run.ml` | 14, 16 | the test that is named, or `runner_test.py` |
| HELD: alike everywhere, with all files but one taken as proved | 4 | the law of the contract or of `few_laws.ml` that is meant for it |
| BUILD: false steps, weak laws, files left out, other tools, emptied tests | 52 | `build.sh` |
| SAME, CONTROL: no mistake | 4, 1 | nothing, as it should be |

Three of the 145 mistakes of BOTH and SHARED are not in ALIKE, as no example can find them: for two the answers are the same, and for the third (lines that meet none are not counted for *Large*) a table must be too large for an example. The third is in HELD, and `runner_test.py` has a table that shows it; the wrong program needs 4.6 GB for that, so it is not run by `breaks.py`.

These limits are held by the proofs and the equations alone, as an input at them is too large for a test here: 100,000,000 things of an outline and 1,000,000,000 pixels or values.

**The first review**, of version 1, found no wrong answer, and none of its 60 changes was accepted. Two of them were held by the equations of `words.ml` alone and seen by no test when made alike everywhere: that `over` has to be passed by more than a whole pixel in a cell above 100,000 pixels, and that exactly 10,000,000 lines after a table are refused. `runner_test.py` has inputs for both, and `breaks.py` plants both. The laws `shared_is` and `few_lines` and the checksum of the library of the compiler are from this review too. It also ran real data of Chintamani: a border of 866 corners with 7,875 cells took 1.2 s, and the kept cells were those that another library for shapes gives. The table of 2,676 water bodies, joined to its watersheds, was that of a join by dictionaries.

**The second review**, of version 2, found no wrong answer, and none of its 60 changes was accepted with a wrong result. It found a way past the proof from outside the folder: a file with settings beside the library of the compiler can name a preprocessor, which the checksum of the library did not cover, and a false law compiled. `build.sh` refuses this file. Emptied test files ended the build without an error, so each of them has a checksum. Two mistakes that only proofs held have examples: a pixel without years when Y is below 0, and texts that are equal in their first 40 characters. The laws of lost lines are the reviewer's. One change to the code, by which all keys get the same place in the tree of keys, gives the right answers and takes time with the square of the lines: no proof speaks of time, and `runner_test.py` waits for it.

Times on a Mac mini (M-series), with other work running:

| Question | Time | Memory |
|---|---|---|
| a ring of 10,000 corners, 0.4 degrees wide, cells of 0.004 degrees | 14 to 16 s | 0.3 GB |
| another such ring, by the reviewer, on a busy machine; with a rougher border | 56 s; 130 s | 0.5 GB; 0.6 GB |
| 443 villages of Chintamani as one outline, 13,791 corners, by the reviewer | 181 s | 0.9 GB |
| the same with a rougher border, which goes to and fro through each row of cells | 224 s | 0.6 GB |
| a rectangle of 1,000,000 kept cells; 10,000,000 cells of which none is kept | 12 s; 44 s | 0.5 GB |
| a joined table of 100,000 lines from four tables | 5 s | 2 GB |
| the same key on 1,000 lines on both sides, so 1,000,000 lines; with a key of some 30 characters the answer has 116 MB | 5 s; 27 s | 0.9 GB; 2.9 GB |
| 1,000,000 lines of the first table | 18 s | 2.3 GB |
| 100,000 pixels of ten years; 1,000,000 soil values; 1,000,000 pixels with fires | 2 s; 3 s; 2 s | 1 GB |

**Where it is slow.** In section 2 each cell of the grid looks at all sides of the outline that pass its row, and compares these with each other. With 1,000 upright sides in each row and 100 cells beside each other it did not end within 300 s. So it is for the border of a tehsil with some 10,000 corners, not for a map of fields as one outline, and not for the 100,000,000 corners that the rule allows. In section 4 the time for a line grows with the square of the number of columns. For a map of villages, `parts` is much faster: each village then has its own grid, and the 443 villages took 1.2 s. That is another question, with other cells.

## What was taken from other folders

| From | |
|---|---|
| the array library of Vox, and `real_spec`, `walk_spec`, `maps_spec` of [zones](../zones/README.md) | as they are, with checksums |
| [shapes](../shapes/README.md), which is the proof of the other rule and was not finished then: `text_spec`, `text_laws`, `scan`, `program`, `whole_laws`, `same_laws` | copied; only the name of one file that is opened differs |
| the same folder: `cell_spec`, `parity_laws`, `sort_laws`, `slab_laws`, `row_laws`, `cell_laws`, `good_laws` | adapted from three ways of being in an outline to two outlines, odd and even: of 70 to 93 in 100 of the longer lines nothing was changed |
| the same folder: `side_laws`, `held_laws`, `in_laws`, the plan of `quick_area`, `marks.py`, the frames of `build.sh`, `breaks.py`, `effects.py` and `runner_test.py` | adapted |

What did not fit, and the smallest change that would have made it fit:

- `library`: the blocks work on machine numbers in arrays with a known length. Section 3 is `shares.ml` and section 6 nearly `mode.ml`, where the ties of `low` are a list of codes and those of `middle` and `late` a key for each year. It gives the winner and its votes. It would also have to give how many codes have as many votes, for `tied` and `none`. Sections 7 to 9 fit `means.ml` and `ratios.ml` by their form, but the rule allows sums above 2^62: 10^6 pixels with parts of 10^6 and 6 · 10^8 for the power. All would have to take whole numbers without a bound. As this program reads lists of such numbers for its other sections, each of these small sums was written for lists.
- `overlaps`: the area that outlines share, but on the ellipsoid, in strips of a hundredth of a degree, and for a whole outline each time. For a million squares the sides of a row have to be chosen once.
- `outline`: tells for the centres of pixels whether they are inside. Section 2 asks for areas.
- `village_records`: joins by a key, but tables whose columns are fixed, with one line for a key. It would need names of columns and each line with a key. Its idea of a tree of keys was taken.
- `regrid` and `sites` have the most frequent class too, inside larger calculations on maps, without `middle` and `late`.

## Not said

- That outlines, classes, tables or series are right or belong together, or that a map was brought to the grid of another before.
- Which pixels have their centre in a cell, for section 3, and which part of a pixel is in a watershed, for section 9.
- What a cell or a pixel of a map has on the ground: section 2 is in square degrees, and section 5 on the map.
- How texts become lists of characters and coordinates whole numbers of 10^-15 degree.
- That the rule is what the team wants, or what CoRE Stack does.

## Trusted

- Vox and Z3, the OCaml compiler and its system. `build.sh` holds the compiler, `native/areas/voxc`, Z3, the library and runtime of the compiler and the test files to checksums, and refuses a file with settings of the compiler, but not the assembler and linker of the system.
- The array library of Vox, ten files with a checksum, and `code_of` in `native/zones/maps_spec.ml`: that a character has the number of its byte is tested.
- `build.sh`, `trusted.py` and `marks.py`, which are not checked themselves, and the tools that they call from `/opt/homebrew/bin`, `/usr/bin` and `/bin`, `/opt/homebrew/bin/python3` among them.
