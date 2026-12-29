# Where to recharge ground water

The [rule](../../experiments/coverage/sites/rule_1.md) in Vox, all of its sections: the length of streams in a watershed by order, and its drainage density (2), a number of an outline as a map of pixels (3), the class of a rock from the aquifer that fits it best (4), the recharge potential (5), the CLART class (6), with `T` from heights, and the yield of an aquifer from a text (7). These are entries 157, 32, 158, 159, 160, 161 and 22 of the catalogue. The choices with a name in the rule, `times`, `edge`, `take` (twice), `how`, `skip`, `once`, `may`, `limits`, `gap` and `top`, are arguments. The others are fixed as the rule has them: a line on a common side belongs to the east or north, orders outside 1 to 11 are in L(other) alone, a pixel without a value is missing, the first of equal aquifers is chosen, an aquifer without a factor gives no class, a missing density or rock under a lineament gives no potential, flat land keeps its potential, 20%, 25% and 30% of the steepest slope fall as the rule says, and an unknown text stops the list.

```
native/recharge/build.sh             # proves everything, links the program and tests it
python3 -I native/recharge/breaks.py # deliberate mistakes, two at a time, after build.sh
```

`native/build/recharge/recharge` has four forms.

| Words | Asks |
|---|---|
| `recharge IN OUT` | questions of sections 2, 3, 4 and 7, one on a line |
| `recharge potential IN OUT` | one question of section 5 |
| `recharge clart IN OUT` | one of section 6 |
| `recharge heights IN OUT` | one for `T` from heights |

A file of lines that is called `potential`, `clart` or `heights` has to be given as `./potential` and so on.

| Exit code | Meaning |
|---|---|
| 0 | OUT is written, and `done` is printed. A refused line is an answer like others |
| 1 | the words behind the program are not one of the four forms |
| 2 | a file of sections 5 or 6 is refused. The reason is printed, and OUT is not touched |
| 3 | a file cannot be read or written, the stack is full, or anything else fails. OUT is then as it was. When writing itself failed it is not complete. When only `done` cannot be printed, OUT is complete |
| 134 | the system has no more memory. The runtime of OCaml then ends the program. This has no test here |

A pipe that nobody reads any more is a failure like others, and ends with 3. OUT is opened when the whole answer is there, so IN and OUT can be one file.

## Lines: sections 2, 3, 4 and 7

Numbers are whole, decimal, of any size, with an optional minus, and with blanks, tabs or returns between them. One line is written for each line of IN, also for an empty one. `M` = -1000000000000000000 is a value or a pixel that is missing.

A list begins with how many there are. Below, `[...]` is such a list.

| Part | Written as |
|---|---|
| corner | `x y`, in 10^-15 degree |
| ring | `[corner]`, a list of corners |
| part of an outline | `[ring]` |
| outline | `[part]` |
| line | `order [part]`, where a part is a list of corners |
| text | `-1` when it is missing, or the number of its characters and each of them as its Unicode number |
| aquifer | `principal major age factor`, three texts and a number, -1 for a factor that is missing |

| Question | |
|---|---|
| `2 kx ky area times total outline [line]` | section 2 |
| `3 side edge take total [value outline]` | section 3. `edge`: 0 `cut`, 1 `whole`. `take`: 0 `centre`, 1 `touched` |
| `4 how skip once group name age [aquifer] [number]` | section 4. `how`: 0 `word`, 1 `part`. The last list is `may` |
| `7 take [text]` | section 7. `take`: 0 `top`, 1 `middle` |

`total` is how many lines or outlines, parts, rings and corners there are together. It is there so that a question with too many is refused before it is read: with `total` above 100,000,000 nothing behind it is looked at. In section 3 the two marks in front of it are.

An answer begins with 0:

| Section | Behind the 0 |
|---|---|
| 2 | 25 numbers: L(1) to L(11) and L(other) in mm, the plain density, the densities of orders 1 to 11, the weighted density. A density is in millionths of a km per km2, and -1 when it is missing |
| 3 | rows, columns, and the pixels row by row from the north |
| 4 | the number of the aquifer, its score, the class or -1, and `open` as 0 or 1 |
| 7 | a yield or -1 for each text |

Any other line begins with the reason, and has nothing more but for 72:

| Number | Reason |
|---|---|
| 1 | a word of the line is no whole number |
| 2 | the numbers are no question: another first number, a mark that is not 0 or 1, a count below 0, fewer or more numbers than the counts ask for, or a `total` that is not right |
| 21, 22, 23, 24, 25, 26 | section 2: *Long*, *Scale*, *Area*, *Corner*, *Times*, *Order* |
| 31, 32, 33, 34, 35, 36, 37 | section 3: *Long*, *Side*, *Corner*, *Value*, *Empty*, *Small*, *Large* |
| 41, 42, 43 | section 4: *Long*, *May*, *Factor* |
| 71, 72 | section 7: *Long*, *Text*. Behind 72 stands the place of the text, from 1 |

1 comes before all others. Then a `total` above 100,000,000 gives 21 or 31, also when the rest of the line is no question: `2 1 1 1 7 100000001` gives 21. In section 3 the two marks are looked at before that, and one that is not 0 or 1 gives 2. Then comes 2, and then the first of the other reasons in the order of the table, which is that of the rule.

## Files: sections 5 and 6

Numbers have the lowest byte first. They have 8 bytes and a sign where nothing else is said (numpy `<i8`). Marks have one byte.

| Form | IN | OUT |
|---|---|---|
| `potential` | 32 bytes: 0 for `own` or 1 for limits that are given, `lo`, `hi`, how many pixels. Then for each pixel 11 bytes: density (-10^18 is missing), region (0 or 1), lineament (0, 1, or 2 for missing), rock (1 to 3, or 0 for missing) | a byte for each pixel: 1, 2, 3, or 0 for missing |
| `clart` | 32 bytes: 0 for `leave` or 1 for `fill`, 0 for `own` or 1 for a `top` that is given, `top`, how many pixels. Then for each pixel 34 bytes: region, potential (0 for missing), and `T` as numerator and denominator, 16 bytes each without a sign. A denominator of 0 is a `T` that is missing | a byte for each pixel: 1 to 5, 0 for no class, 255 for missing |
| `heights` | 48 bytes: H, W, how many numbers `east` has, how many `south` has, rows and columns of the map. Then `east` and `south`, and the heights with 4 bytes each (`<i4`), row by row; -1,000,000 is missing | for each pixel 32 bytes: `T` as `clart` takes it, 0 and 0 for missing |

`lo` and `hi` with `own`, and `top` with `own`, may be any numbers. `T` need not be in lowest terms.

| Printed | `potential` | `clart` | `heights` |
|---|---|---|---|
| 1 | fewer than 32 bytes, a first mark that is not 0 or 1, or fewer than 0 pixels | the same | the length of the file is not what its first numbers ask for |
| 2 | the length is wrong, or a mark of a pixel is none | the same | |
| other | 51 *Long*, 52 *Bounds*, 53 *Limits*, 54 *Density* | 61 *Long*, 62 *Top*, 63 *Slope* | 81 *Size*, 82 *Lists*, 83 *Ground*, 84 *Map*, 85 *Height* |

The reasons are looked at in the order 1, 51, 2, 52, 53, 54, and so on.

## What is proved

**From bytes to bytes.** [build.sh](build.sh) writes out what has to be proved, with full names. This is the contract. [meanings.ml](meanings.ml) goes with it: it has 275 equations that say what the words of the second statement and of the laws below are, and `build.sh` holds this file to a checksum. So the tables, the limits, the numbers of the reasons and their order stand there once more, and a word with an equation cannot say something else. An equation does not see a condition inside a type: with an outline whose value may not be 1,237, "every map" would mean fewer. So the contract also builds each type that a law or an equation ranges over from any numbers, lists and texts (the laws `free_...`). Seven words have no equation, as the contract says of each what it does: `grid_of`, `enters`, `share`, `length_of`, `is_plain`, `read` and `cut`. The words of the definition alone have none either, as the second statement does not use them. The program is asked for one piece of the answer after the other until there is none, as `run.ml` does. What comes is the answer of the definition, and it is right by the second statement, for every input, accepted or refused. This code ends and raises nothing, as long as there is memory and stack.

**One answer only.** Two outputs that are both right by the second statement for one input are equal, character by character or byte by byte, refusals included. This does not say that the one answer is what the rule means. That is by reading, and the examples test it.

| Section | Definition | Second statement |
|---|---|---|
| 2 | [stream_spec.ml](stream_spec.ml), in fractions | [stream_plain.ml](stream_plain.ml), in real numbers |
| 3 | [raster_spec.ml](raster_spec.ml) | [raster_plain.ml](raster_plain.ml): the value of an outline that takes the pixel while none behind it does |
| 4 | [rock_spec.ml](rock_spec.ml): texts are cut into words | [rock_plain.ml](rock_plain.ml): a word is a place in a text where one begins |
| 5 | [potential_spec.ml](potential_spec.ml) | [potential_plain.ml](potential_plain.ml): limits that no density is outside of, and that are densities |
| 6 | [clart_spec.ml](clart_spec.ml), [heights_spec.ml](heights_spec.ml) | [clart_plain.ml](clart_plain.ml): each class with all that holds for it. [heights_plain.ml](heights_plain.ml): `T` by the words of the rule |
| 7 | [yield_spec.ml](yield_spec.ml): characters by their numbers | [yield_plain.ml](yield_plain.ml): the table again, spelled in signs |
| all | [question_spec.ml](question_spec.ml), [text_spec.ml](text_spec.ml), [bytes_spec.ml](bytes_spec.ml) | [plain.ml](plain.ml), `line_right` in [whole_laws.ml](whole_laws.ml), parts of [text_laws.ml](text_laws.ml), [bytes_plain.ml](bytes_plain.ml) |

**What is measured in section 2.** For an edge of a line, the length of the whole edge is the whole number that the rule gives, `length` in `build.sh`. Its share is the part of the edge that is in the outline. The share is an exact fraction, and these theorems say what it is, for every outline and every edge:

- `cut_so` and `cut_right`: there is a way to cut the edge into pieces, one behind the other from its start to its end. Each piece says that it is in the outline or that it is not. This is so for each place strictly between two cuts that is at a fraction of the way, by the count of edges of section 1. The pieces that are in have the share as their length together.
- `no_other_share`: every way to cut with this property gives the same number.

The figures are the sums of share times length, exact, and rounded once. A place at an irrational part of the way is not spoken of.

**Two points on which the science turns.**

- *The steepest slope.* With a given `top` the class of a pixel comes from its own bytes, `top` and the marks alone: two files that agree in these give it the same class, whatever other pixels they have (`fixed_top`, and `fixed_top_plain` in the words of the second statement). With `own` it does not: a slope of 0.1 with potential 1 has class 4 beside a steepest slope of 0.4, and class 1 beside one of 3 (`own_top`, `own_top_plain`). Example 4 of section 6 runs both as files.
- *No aquifer fits.* Then the answer is number 0, score 0, no class, and not `open` (`no_class`). A rock without any text is one of these for every list of aquifers (`some_rock_fits_none`).

**Shared by both statements.** What a mistake here means is not caught by comparing the two. Each has laws of its own in the contract:

| Shared | What is proved of it |
|---|---|
| `read`, the numbers of a line as a question | a line is read as a question exactly when it is what [put_spec.ml](put_spec.ml) writes for this question (`read_as`, `read_all`) |
| `length_of` | (2d - 1)² ≤ 4q < (2d + 1)² (`length`), and one number has this (`no_other_length`) |
| `share` and `edges_of` | above |
| `grid_of`, the map | there is a map exactly when `side` is at least 1 and there is a corner (`grid_there`), all corners are in the box, one is on each of its sides, and rows and columns are the numbers of whole or of needed pixels (`grid`, `no_other_count`) |
| `enters`, an edge has a point strictly within a square | there is such a point, at a fraction of the way (`point_in`), or no fraction of the way gives one (`no_point`) |
| `is_plain`, the denominator of `T` in lowest terms | it is at most 1.6 10^25 exactly when some number goes into both numbers of `T` and leaves at most that of the denominator (`small_shown`, `small_enough`) |
| `lines_from`, `cut` | no other way to cut the input into lines, or a line into words, is right |

Without a law of their own are: the types; `some_enters`, `part_enters` and `region_enters`, which ask for some edge of some ring; `at_share`, the place at a share; the number of a character, `code_of`; and the whole numbers, lists and real numbers of Vox.

## What is only tested

[run.ml](run.ml) is not proved: files, exit codes, messages, and the loops that ask for one piece after the other and put them one behind the other. A loop that does something else from some size on, or at one size, passes every proof. `runner_test.py` asks for potentials and classes of some 200 sizes from 1 to 10,000,000 pixels, for the slopes of some 90 maps of up to 2,500 by 4,000 pixels, and for a file of lines with an answer of 340 MB. The pixels and heights there have no pattern. Every slope is worked out again, and each file of pixels is asked twice, the second time with another answer at every place. Other sizes, and larger ones, are not tried, and for them the loops are only read.

- [examples.py](examples.py): all examples of the rule and others worked out from its words, 766 lines and 194 files. Each reason has an example. These limits have one on them and one on each side: `kx`, `ky`, `area`, the orders, `side`, values, corners, `may`, factors, the length of a text, the limits of section 5 and 6, `top`, `T`, the ground and the heights. A half is tried in L(k), L(other), a length, the plain density, that of an order and the weighted one. All 37 texts are asked, alone, between blanks and with a character more or less.
- [model.py](model.py): the rule once more in Python with fractions, by the same author. It agrees with each example.
- [against_reference.py](against_reference.py): the same made-up questions for a [second program](../../reference/sites/README.md), which another author wrote from the rule alone. Every number is compared, and the reason of each refusal.
- Of two reasons in one input the examples have each pair of neighbours that can hold together.
- [effects.py](effects.py): changes each number of 9 questions alone, and has a list of those that do not show.
- [runner_test.py](runner_test.py): 2,884 checks of runs of the built program on exact bytes, made-up questions, large files, links, pipes, also closed ones, a full disk, a full stack, and closed or full standard output and error.
- [breaks.py](breaks.py): 179 changes, each made alone in a copy, all with the result that was expected: 81 mistakes in a definition, the code or a second statement that a proof rejects; 20 made alike in all of them, which `meanings.ml` rejects and, but for the limit of 10^9 pixels of a map, `examples.py` finds without it; 6 words, laws or types that are made to say or hold less; 28 in `run.ml` or in a program built without checking proofs, which a test finds; 33 that `build.sh` refuses; 7 with settings and old files; and 4 other ways to write the same, which pass.

The limit of 10^9 pixels of a map is tested from above only, and so is that of 100,000,000 corners. Both stand in `meanings.ml`, so a proof holds them.

## How the rule was read

- *What is no input* has the reason 1 or 2 in lines, and 1 or 2 in files. The rule has no reason for it. In files it comes after *Long*, as marks can only be looked at when the pixels are there.
- *A `total`* is no part of the rule. It lets *Long* be decided without reading.
- *A list of `east` or `south` with a wrong number* and a map of another size can be written in `heights`, so that *Lists* and *Map* can be given.
- *A place in a list of texts* counts from 1.
- *A character* is any whole number in this format. One that is no Unicode character is like any other that is in no word of the table.
- *`factor`*: -1 is missing, and -2 is *Factor*.
- *Once*: of a word that comes twice one is counted. Which one makes no difference.
- *`T` in lowest terms*: `T` = 0 has the denominator 1.

## Not said

- That `kx`, `ky` and `area` are those of the watershed. Lengths on the ground are those of a plane with these two numbers.
- That the lines are streams, or that the orders, densities, slopes, texts and heights are right.
- That the answer of one section is what the next one takes. Between 2, 3, 5 and 6 somebody has to put the numbers into the next file, and no theorem joins them. `T` from `heights` has the form that `clart` takes, but the limit on its denominator is asked for by `clart` alone.
- That the rule is what the team wants, or what CoRE Stack does.

## Trusted

Vox and Z3, the OCaml compiler and its system, and the array library of Vox with its real numbers, `vox_real`. `build.sh` compares ten of its files with one checksum and the two of `vox_real` with another. The real numbers are those of the solver and are used in proofs only. One step on trust is compiled here, `code_of` in `native/zones/maps_spec.ml`: a character has a number, always the same. That it is the number of the byte is tested, for all 256.

`build.sh` ends with an error when `trusted.py` finds another such step, when `marks.py` finds a function that is not total or a step that runs at the start, also in `open struct ... end`, when the contract does not follow, when a file holds a module with the name of another, when `order.txt` has other files, when a file of this folder has another attribute than the four in use or an extension, when one of the three files of `native/zones` is not the known one, or when the compiler, `areas/voxc` or Z3 has not the known checksum. `OTHER_VOX=1` allows another, and the last line says so. It clears old files, takes no words, and runs itself again with an empty environment and with `/opt/homebrew/bin:/usr/bin:/bin` as its only folders of programs. The Python at `/opt/homebrew/bin/python3` has a fixed place and no checksum. `build.sh`, `trusted.py` and `marks.py` are checked by nobody, and `build.sh` has to be started as a program and not with `bash build.sh`.

A mistake that was in both statements and in `meanings.ml` from the start is caught by none of this. So a reader has to read `meanings.ml` with the contract, or, with comments and in short names, the same in

- [plain.ml](plain.ml), [stream_plain.ml](stream_plain.ml), [raster_plain.ml](raster_plain.ml), [rock_plain.ml](rock_plain.ml), [yield_plain.ml](yield_plain.ml), [bytes_plain.ml](bytes_plain.ml), [potential_plain.ml](potential_plain.ml), [clart_plain.ml](clart_plain.ml) and [heights_plain.ml](heights_plain.ml), all of them, with the types in the files that they open;
- `line_right` and `all_right` in [whole_laws.ml](whole_laws.ml);
- [put_spec.ml](put_spec.ml), and in [question_spec.ml](question_spec.ml) the types;
- `is_length` and `square` in [stream_laws.ml](stream_laws.ml);
- `piece`, `total`, `follow`, `said_at`, `agrees`, `is_cutting`, `zero` and `one` in [share_laws.ml](share_laws.ml), `is_inner` there, `at_share` and `way` in [stream_spec.ml](stream_spec.ml), and `real` and `value` in [real_laws.ml](real_laws.ml);
- `is_laid`, `outlines_are` and what stands above it from `face` on, and `is_count` in [raster_laws.ml](raster_laws.ml);
- `square_of`, `is_within`, `is_share` and `point_at` in [touch_laws.ml](touch_laws.ml), and `some_enters`, `part_enters` and `region_enters` in [raster_spec.ml](raster_spec.ml);
- `none_fits` in [rock_laws.ml](rock_laws.ml), and `goes` and `same` in [clart_laws.ml](clart_laws.ml);
- in [text_laws.ml](text_laws.ml) how the input is cut: `sort_of`, `bytes`, `stop_of`, `no_feeds`, `glued`, `cut_into`, `solid`, `after` and `is_cut`; what a word is worth: `places`, `value`, `stands_for`, `some_bad` and `values`; and how a line is written: `neat`, `bare` and `one_line`;
- `append`, `at` and `cut` in [text_spec.ml](text_spec.ml), which these use.

## Library, lines and speed

`areas/voxc` is used, and `code_of` from [native/zones](../zones). No block of [native/library](../library/README.md) is. This is by reading its descriptions, and no block was tried:

- `best` takes scores of the machine from an array. The scores here come from lists of texts. It would fit with a function for the score.
- `spelled` reads words of the machine from arrays. The numbers of a line have no bound here. It would need words of type `Bigint.t`.
- `rounding` has the same bound, and a half of a fraction in section 2 has hundreds of digits. `levels` could give the score of section 5, where two comparisons do.

 `scan.ml`, `text_spec.ml`, `program.ml`, `text_laws.ml`, `same_laws.ml`, `marks.py` and `build.sh` come from [native/farm_water](../farm_water/README.md) with changes.

Lines by [count.py](../../experiments/reuse/count.py), without blanks and comments. `build.sh`, with the contract in it, is not counted.

| Definitions and second statements | Laws | Code, proved | Not proved | Tests |
|---|---|---|---|---|
| 1,395 | 2,447 | 725 | 46 | 922 |

Of the laws 722 lines are `meanings.ml`.

Measured on a Mac mini that was also doing other work:

| Input | Time | Memory |
|---|---|---|
| section 2, a stream of 100,000 corners, an outline of 2,000 | 8.4 s | 36 MB |
| the same, an outline of 10,000 corners | 34 s | |
| section 3, 10,000,000 pixels, `centre` | 9.8 s | 1.7 GB |
| the same, `touched` | 10.5 s | 1.7 GB |
| section 5, 10,000,000 pixels | 0.24 s | 133 MB |
| section 6, classes of 10,000,000 pixels | 15.7 s | 364 MB |
| section 6, `T` of 10,000,000 pixels | 39 s | 375 MB |

- The time of section 2 grows with the edges of the streams times those of the outline. For one edge that crosses the outline many times it grows with the square of the edges of the outline: each piece between two crossings is looked up in the whole outline. A single edge over an outline of 4,000 corners took the reviewer of this folder 16.5 s, and one of 10,000 corners 104 s. The time of section 3 grows with the pixels.
- In section 4 it grows with the aquifers times the numbers in `may`. How many a state has was not looked at.
- The solver has steps that go by the clock. On a machine with much other work a proof with products can therefore fail that holds otherwise. No such proof here took more than 0.7 s when measured one at a time.
- The input and the answer are in memory. A map of section 3 takes about 170 bytes for a pixel, so the largest that the rule allows, 10^9 pixels, would need some 170 GB. The largest map of section 3 that was run has 10,000,000 pixels, for the times above. The largest whose values were compared has 4,000,000, all of one value.
