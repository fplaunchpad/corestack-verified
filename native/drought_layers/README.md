# From pixels to watersheds

The [rule](../../experiments/coverage/drought/rule_2.md) in Vox, sections 2 to 6 with section 1 and what section 10 says about them, with all choices as arguments: the pixels of a watershed and its area, mean, ratio and median of a group, what is stored in 16 bits, the mask of India, and a map from tiles. Sections 7 to 9 are in [native/dry_weeks](../dry_weeks/README.md).

```
native/drought_layers/build.sh     # proves everything, links the runner and tests it, about 5 min
native/drought_layers/breaks.py    # deliberate mistakes, two at a time, 45 to 80 min
```

## Input and output

`native/build/drought_layers/drought_layers IN OUT` writes one line for each line of IN. A line is one question. All numbers are whole, decimal and of any size, with blanks, tabs or returns between them.

An outline is the number of its parts, for each part the number of its rings, and for each ring the number of its corners and then `x y` for each. Lengths and positions are in units of 10^-15 m on the plane of the MODIS images, x to the east and y to the north.

| Line | Asks |
|---|---|
| `1 W`, then W outlines | their areas |
| `2 claim s x0 y0 down across W`, then W outlines | their pixels. `claim`: 0 `each`, 1 `last` |
| `3 figure turn times G n`, then n members | figures of groups. `figure`: 1 mean, 2 ratio, 3 median. `turn`: 0 nearest, 1 down, 2 up |
| `4 half kind scale limit a b n`, then n times `given p q` | what is stored of p / q. `half`: 0 even, 1 up. `kind`: 0 `int16`, 1 `uint16`. `limit`: 0 none, then a b is `0 1`; 1 `below` a / b; 2 `upto` a / b |
| `5 s x0 y0 reach`, then one outline | the mask |
| `6 size down across row0 col0 gap m`, then m marks, the number of tiles T, and T times `h v made rows cols` with rows · cols values | a map from tiles |

A member is `group weight given value`, and for the ratio also `given2 value2`. `given` is 1, or 0 for a missing value, which then has to be `0 0`; in question 4 it is `0 0 1`. Numbers under a fraction are above 0.

An answer begins with 0. Any other line is one number, which says why there is no answer.

| Asked | Behind the 0 |
|---|---|
| 1 | for each outline its area in hundredths of a square metre |
| 2 | for each watershed: 1 when its pixels are only touched, else 0; how many they are; their places, growing |
| 3 | for each group `1 figure`, or `0 0` for missing |
| 4 | for each value: the stored number; 0 missing, 1 low, 2 high, 3 kept; 1 when storing moves it to the other side of the limit; and what is read back, `1 k` for k / `scale` or `0 0` |
| 5 | first row, first column, rows, columns, and 1 or 0 for each pixel, row by row |
| 6 | the values row by row, the number of missing tiles, and `h v` for each |

| Number | Reason | | Number | Reason |
|---|---|---|---|---|
| 1 | a word is no whole number | | 40 | *Scale* |
| 2 | the numbers are no question | | 50 | *Grid* |
| 10, 11 | *Corner*, *List* | | 51 | *Corner* |
| 20, 21, 22 | *Grid*, *Corner*, *List* | | 52 | *Reach* |
| 30, 31, 32 | *Size*, *Group*, *Weight* | | 53, 54 | no corner, *Size* |
| 33, 34 | *Value*, *Times* | | 60, 61, 62 | *Size*, *Mask*, *Tile* |

Of several reasons of a question the one with the smallest number is given. That is the order of the rule.

| Code | |
|---|---|
| 0 | OUT has all lines, is closed, and `done` is printed. Lines can be refusals |
| 1 | not two words behind the name. No file is touched |
| 3 | a file could not be read or written, `done` could not be printed, or the stack was full. A reader of a pipe that goes away is such a failure |

When IN cannot be read or the stack is full, OUT is left as it was. In the other cases of 3 OUT can be cut short, or be complete when only `done` failed. An ending by a signal, as when somebody stops the program or the system takes its memory away, has a code of the system and says nothing about OUT; what happens without memory was not tested.

IN and OUT can be one file. **On a full disk its lines are then lost**, as the file is emptied before the answers are written.

### Real coordinates

The program takes no degrees. A user has to

1. bring each corner to the plane of the MODIS images. The rule names `flat` in [cells_spec.ml](../source/season/cells_spec.ml) for this. No proof here speaks of that step, and the result for a watershed is only as good as it is;
2. write x and y as whole numbers of 10^-15 m, so metres times 10^15, without a machine number of 64 bits on the way, which keeps only about 16 digits. The program rounds no position and reads no decimal point;
3. give the side of a pixel as 463312716527777750, and the corner of the images in the same unit: x0 = -20015109354000000000000 and y0 = 10007554677000000000000 for the whole grid, or the corner of a part that begins on a line of the grid;
4. take the edges as straight on the plane, not on the globe.

## Proved

For every input, from its bytes to those that are given out. The theorems that count are written out in `build.sh`, which has Vox prove them from the laws. A law that has become too weak for one of them ends the build; a change of another law can go unseen, and so does nothing to them. [words.ml](words.ml) goes with them: for each of the 140 words of the second statement that they rest on it has the equation that says what the word is, and `build.sh` holds that file to a checksum. So a word that is made to say less, or nothing, ends the build too. A law can also be made to speak of fewer inputs, by a type or a premise. So the contract writes each of its premises out in numbers, takes points, sides and outlines as plain numbers and lists, and names each half, kind and limit by a number; a narrower law then ends the build. It also has theorems that these premises are met: by each grid in the limits of the rule, for a pixel touched by a side of any length and direction (`touched_met`), for one at exactly the reach from such a side (`masked_met`), and for points in and out of a square of any size (`square_met`). What the words of the *definition* are is not written out again: they are held by the second statement.

These theorems use full names and open nothing, and no file of the proof may hold a module, with a name or without one, or an attribute besides the four in use, so nothing can stand in front of the program that they speak of.

1. **The definition.** The pieces that [program.ml](program.ml) gives, one after the other until there is none, are the text of the definition ([figure_spec.ml](figure_spec.ml), [geometry_spec.ml](geometry_spec.ml), [map_spec.ml](map_spec.ml), [question_spec.ml](question_spec.ml), [text_spec.ml](text_spec.ml)), and there is always a last piece.
2. **The second statement.** Each line is also right by [plain.ml](plain.ml), [plain_figures.ml](plain_figures.ml) and [plain_maps.ml](plain_maps.ml), which name each number of a line by its place alone.
3. **One answer only.** Two lists of lines that are both right by the second statement for one input are equal, character by character, with refusals and lines that are no question (`only_one` in [same_laws.ml](same_laws.ml)).

| Figure | Second statement |
|---|---|
| in an outline | for one of its parts the number of edges that pass east of the point is odd |
| pixels | each place of the grid from 0 on is the next number exactly when it is chosen, and nothing else is there |
| mean, ratio | two sums by the places in the line, and an inequality on both sides for `nearest`, `down` and `up` |
| median | it is one of the values; those below it have less than half of the weight, and those up to it half or more |
| stored | which of `low`, `high` and `kept` by inequalities on p / q itself; for a half the even one or the upper one |
| mask, map | each pixel by its place |
| missing tiles | each tile of the part by its number: it is in no list, and a pixel with mask 1 lies between its sides |
| refusals | the numbers just outside each range |

What a map means is said in points, also in the contract:

- a pixel is *touched* exactly when its centre is in the outline, or some point of a side is strictly within its square. The square is written out in numbers;
- a pixel *of the part* that the answer covers is 1 exactly when a point that is in the outline or on a side, and a point of the square with its sides, are at most `reach` apart. The part is that of the rule, and it leaves out squares that only touch the reach from outside, see below;
- between a point in an outline and one that is not in it there is a point of a side, on the straight way. The ray to the east plays no part in this. That a point far away is out is not in the contract as a theorem.

All points are fractions. A point of the plane that is no fraction is not spoken of.

Reading back: the code for missing is read as missing and no other stored number is, and a number that was `kept` is at most 1 / (2 `scale`) from the value (`read_again` and `missing_again` in the contract).

Every function is total. `marks.py` asks the compiler for each one, so the program has an answer for every input if there is room for it.

**Shared by both statements**, so a mistake in one of these would be in both:

| Shared | What fixes it |
|---|---|
| `outline_enters`, `outline_near`, `pixel` | the points above, in the contract |
| `/` and `mod` of Bigint | x / s = q exactly when q s ≤ x < q s + s, in the contract |
| `append`, `together` | their equations, in the contract |
| `lines_from`, `cut` | glued together the pieces are the text, and none has a line feed or a blank |
| `Area_spec.area` | a theorem in Lean, [native/overlaps/lean](../overlaps/lean), says that it is the area. It was not built again here; `build.sh` holds the text of the file to a checksum. No second statement in Vox, so only the examples and `model.py` show that it is used as it should be |
| types of outlines, corners and tiles | names only |

The areas of [areas.ml](areas.ml) are not worked out as `Area_spec.area` does it. Each part of the sum is put between two whole numbers of 10^-30 square metres; when both ends round to the same hundredth of a square metre that is the answer, and else the definition is used. That this gives the area of the definition is proved for every outline.

By reading only: that both statements say what the rule says. **A mistake made alike in both passes every proof.** Against that there are only the examples, worked out by hand from the words of the rule: for each limit but one a number on both sides of it, each pair of neighbouring reasons that can be there together, values below 0 where values are compared, the form of a number, and the same for each thing in the table above. `breaks.py` checks how much that is worth, see `ALIKE` and `LIMITS` below.

## Tested only

- [run.ml](run.ml), which opens, reads and writes. **It is tested and not proved**: a mistake in it for some input that no test has would not be seen. `runner_test.py` makes 355 checks, byte for byte. One of them sends each number from -33,000 to 66,000 through the reading and the writing. Among them are a full disk, pipes, one file for IN and OUT, a relative path, a full stack with standard error closed, more than 200,000,000 bytes of input and of output, and one answer of 112 MB.
- Time, stack and memory, of which the proofs say nothing.
- `examples.py`: 430 lines worked out by hand, with all examples of sections 2 to 6. **That more than 10,000,000 members are refused is in no test**, as such a line takes 5 to 7 GB. It was tried once by hand on both sides. 2,000,001 members are tested.
- `model.py`, the rule once more in Python on fractions: 20,000 made-up questions in each run of `runner_test.py`. The same author wrote it, so it finds slips and no wrong reading. The made-up questions are small, and none has reason 11 or 22; `examples.py` has those.
- `effects.py` changes each of 281 numbers of 11 questions alone. Those that never lead to another answer are listed there with the reason. A test with 11 questions does not show that a number matters wherever it should.
- [against_reference.py](against_reference.py): the program that another author wrote from the rule alone ([reference/dry_weeks](../../reference/dry_weeks/README.md)) gives the same answers and refusals for 36,000 made-up questions. Of 20 mistakes in a copy of that program all are seen.
- `breaks.py` plants mistakes:

| Kind | | Rejected by |
|---|---|---|
| `BOTH`, in the definition, with the proofs of the code passed over | 116 | a law, in Vox |
| `SHARED`, in what both statements use | 18 | a law, in Vox |
| `CODE`, in the code alone | 27 | the contract of the code, in Vox |
| `LOOSE`, in the second statement, which then says less | 21 | a law, in Vox, mostly that one answer is right |
| `HOLLOW`, a word of the second statement emptied, and its laws made to fit | 2 | `words.ml` or the contract, in Vox |
| `NARROW`, a law that speaks of fewer inputs, by a type or a premise | 18 | the contract, in Vox |
| `ALIKE`, all of `BOTH` and `SHARED` with the definition itself run, as if every statement had the same mistake | 134 | `examples.py` |
| `LIMITS`, each number in the refusals one higher and one lower | 78 | `examples.py` |
| `RUN`, in `run.ml` | 15 | `runner_test.py` |
| `TESTS`, in a program built without proofs | 9 | the test that is named |
| `BUILD`, steps on trust, weaker or missing laws, modules, other tools, settings of the caller | 36 | `build.sh` |

Three changes that are no mistake are accepted, and the definition without a mistake passes the examples. That a proof fails does not show that the law is false. The mistakes are those that the author thought of; when `ALIKE` first ran, 9 of them passed the examples of that time, so others may pass these.

It has seen no real watershed but in the test of speed for areas, and no real tile.

### The first review

A reviewer read version 1 of this folder and planted mistakes in copies of it. No wrong answer of the program was found.

| What was changed | Result for version 1 |
|---|---|
| the proved code alone | none of 13 was accepted |
| the definition with its code, the second statement left alone | none of 20 was accepted |
| the same mistake in the definition and in the second statement | 7 of 26 were found by nothing: the order of two reasons (3), the form of a line (2), the limit of 10,000,000 members lowered to 2,000,000, and two moments below 0 compared without their sign |
| `run.ml` | 2 of 7 were found by nothing: answers cut at 100 MB, and the exit code when memory runs out |
| the second statement emptied, in two ways | `build.sh` passed both |
| another `python3` first in `PATH` | `build.sh` passed |

Each of these is a plant in `breaks.py` and is refused there, but for memory that runs out, which is untested.

### The second review

Another reviewer read version 2. No wrong answer of the program was found, and none of 40 changes to statements was accepted.

| What was changed | Result for version 2 |
|---|---|
| a premise of the laws about touched pixels, so that it left almost no grid, and with it sides of 10 km and more ignored | the proofs and the contract passed. One pixel of 26 is lost for such a side |
| `run.ml` writes -9999 as 0 | found by nothing |
| a module without a name in a file of the proof | not refused, though this text said so |

These are plants in `breaks.py` too and are refused there. No one has reviewed version 3.

## How the rule was read

- A watershed without any pixel has `touched` 0, as the rule says for one outside the grid.
- `last` looks at later watersheds only by their centres inside, also when these are given what they touch.
- An outline without a part or a corner is allowed in questions 1 and 2, with the area 0 and no pixels.
- A mask of 0 rows or columns has no bits. Rows and columns are given all the same.
- A missing value that is not written as `0 0` is no question, reason 2, and so is a choice that the rule does not list.
- Second values are neither given nor looked at but for the ratio.
- `gap` out of range is refused as *Tile*, as the rule says "others are refused as *Tile* too".
- The area is rounded with a half going up, as *nearest* in section 1.

## Not said

- That outlines are those of real watersheds, that members are the pixels of question 2, or that tiles are of one date. Whoever writes the questions has to see to it.
- That a square just outside the part of the mask is at the reach. The rule begins and ends the part with rounded quotients, so a square that is exactly at `reach` from the outline and lies beyond that line is not in the answer. Example 2 of section 5 says it for `reach` 0. With `reach` 5, pixels of 10 and the one corner (35, 35) the answer has one pixel, though four squares beside it are also exactly 5 away.
- That a stored number keeps its side of a limit: the answer says when it does not.
- That the rule is what the team wants, or what CoRE Stack does.

## Trusted

Vox and Z3, the OCaml compiler and its system, and the array library of Vox, whose ten files `build.sh` holds to a checksum. `code_of` in `native/zones/maps_spec.ml` is a step on trust: a character has a number, always the same. That it is the number of the byte is tested. The interpreter of `marks.py`, `trusted.py` and the tests is `/opt/homebrew/bin/python3`, which is named and not held to a checksum. `build.sh`, `trusted.py` and `marks.py` themselves are not checked. `build.sh` takes no words, starts again without the settings of the caller and with `/opt/homebrew/bin`, `/usr/bin` and `/bin` as its only `PATH`, and accepts another compiler, solver or interpreter only with `OTHER_VOX=1`; its last line then says so.

## Speed

On a Mac mini, one run each, with other work beside it. The whole input and output are in memory.

| Input | Time | Memory |
|---|---|---|
| 3,000 watersheds with 1.5 million corners, 402,000 pixels, `each` | 6.7 s | 0.7 GB |
| the same on 8.6 million pixels, `last` | 25 s | 1 GB |
| mask of 11 million pixels, 40,000 corners, `reach` 10 km | 5.3 s | |
| median of 3 million members in 3,000 groups | 8.3 s | 2.2 GB |
| 2 million values to store | 11.5 s | |
| a map of 2,200 by 2,200 pixels from four tiles of 1,200 by 1,200 | 13 s | 3.5 GB |
| areas of 114 real watersheds | 0.7 s | 0.3 GB |
| the same 114 repeated to 3,000 | 18 s | 0.6 GB |

The time for an area grows with the number of corners and of places where sides cross:

| Outline | Corners | Time |
|---|---|---|
| simple and jagged, a star | 400 | 0.01 s |
| | 800 | 0.03 s |
| | 1,600 | 0.14 s |
| | 3,200 | 0.9 s |
| corners at random, so most sides cross | 100 | 0.9 s |
| | 200 | 6.5 s |
| | 400 | 67 s |

By the definition alone the star of 800 corners took 20 s. An area that is exactly half way between two hundredths of a square metre is worked out by the definition, so it takes that long. This is so for coordinates that are round numbers of a certain kind, and not to be expected of measured ones.

## Library

`areas/voxc`, `zones/real_spec`, `walk_spec` and `maps_spec`, `ground/ground_spec` and `overlaps/area_spec` are used as they are. `scan.ml`, the text files, `same_laws.ml`, the shape of the tests and of `build.sh` come from [native/dry_weeks](../dry_weeks/README.md) with changes; `marks.py` is an earlier version of the one there, and `build.sh` itself refuses modules and names that stand twice. No block of [native/library](../library/README.md) is used, as they work on arrays of machine numbers, and here numbers have no bound and stand in lists. The smallest change would be a form over a list of Bigint for the mean, the median and rounding.
