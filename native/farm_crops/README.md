# The outline of a tehsil, its farms and their crops

The [rule](../../experiments/coverage/farms/rule_1.md) in Vox, sections 2 to 6 with section 1, with all choices as arguments: which points belong to a tehsil when small gaps are closed, which of several records is the farm, the crop year of a period, one crop for each farm and year, and the windows of a series of NDVI.

```
native/farm_crops/build.sh     # proves everything, links the runner and tests it, about 2 min
native/farm_crops/breaks.py    # deliberate mistakes, two at a time, about 40 min
```

Run `build.sh` by its name, not as an argument of a shell: its first line keeps functions of the shell and `BASH_ENV` out. It uses `/opt/homebrew/bin/python3`, which is trusted for the checks that are made in Python.

## Input and output

`native/build/farm_crops/farm_crops IN OUT` writes one line for each line of IN. A line is one question. All numbers are decimal and of any size, with blanks, tabs or returns between them. The first number is the section of the rule. `M` is -1000000000000000000.

| Line | Asks |
|---|---|
| `2 t W`, then W watersheds, then `N` and N times `x y` | what each of N points is. A watershed is the number of its parts, for each part the number of its rings, and for each ring the number of its corners and then `x y` for each |
| `3 cut blank n`, then n times `farm inside when sure area` | which records are kept. `blank`: 0 `drop`, 1 `one` |
| `4 start end shift` | the crop year of a period |
| `5 shift first n`, then n times `farm start end c1 c2 c3 s1 s2 s3` | one crop for each farm and year. `first`: 0 `long`, 1 `sure` |
| `6 first last` | the windows and dates of a series |

An answer begins with 0. Any other line is one number, which says why there is no answer.

| Asked | Behind the 0 |
|---|---|
| 2 | for each point 1 on the land, 2 in a closed gap, 0 outside |
| 3 | for each record 1 or 0; farms with more than one record; records left out for want of a number |
| 4 | `0` for no year, or `1 year overlap` |
| 5 | 13 numbers for each farm and year: farm, year, place in the list, `c1 c2 c3 s1 s2 s3`, first day, last day, overlap, usable predictions |
| 6 | the number of windows; `first last cover` for each; the day reached; the dates |

| Number | Reason | | Number | Reason |
|---|---|---|---|---|
| 2 | the numbers are no question | | 41, 42 | *Time*, *Shift* |
| 21, 22, 23 | *Width*, *Empty*, *Shape* | | 51, 52, 53 | *Shift*, *Farm*, *Time* |
| 24, 25 | *Corner*, *Point* | | 54, 55 | *Crop*, *Sure* |
| 31, 32, 33 | *Farm*, *Inside*, *Value* | | 61 | *Day* |

Of several reasons the one with the smallest number is given. That is the order of the rule. A word that is no whole number, such as `1.5` or `x`, stands for 10^30, which is out of every range here, so it is refused by the reason for the number in its place. In the place of a count, of `cut`, `blank` or `first`, or of the section it makes the line no question.

The program ends with 0 when OUT is written, also when lines are refused; with 1 for wrong words behind its name; and with 3 when a file cannot be read or written, a reader goes away, the stack is full or anything else that it is told of fails. When there is too little memory the system of OCaml ends it with 134. That was not tried here.

## Proved

For every input, from its bytes to those that are given out. The statements are written out in `build.sh`, the *contract*, and Vox proves them from the laws. Each word of the second statement is written out there too, down to numbers and characters, by an equation with full names. So a weaker theorem in the laws ends the build, and so does a second statement that is made empty or says something else. The types that these statements speak of carry no condition: the contract makes a thing of each from any parts. The words without an equation are listed below. The contract opens only `Bigint`, a module of the compiler. A file of the proof may hold no module or structure, open nothing but a whole file, and have no attribute but `[@def]`, `[@def transparent]`, `[@@decreases]`, `[@@inductive]` and `[@inline]`; `build.sh` refuses any other. `plain.ml` and `plain_answers.ml` are compiled before `crop_spec.ml`, `question_spec.ml` and `text_spec.ml` are there, so they cannot use them.

1. **The definition.** The pieces that [program.ml](program.ml) gives, one after the other until there is none, are the text of the definition, and there is always a last piece.
2. **The second statement.** Each line is also right by [plain.ml](plain.ml) and [plain_answers.ml](plain_answers.ml), which name each number of a line by its place alone.
3. **One answer only.** Two lists of lines that are both right by the second statement for one input are equal, character by character, with refusals and lines that are no question. The input can be cut into lines, and a line into words, in one way only.

| Figure | Definition | Second statement |
|---|---|---|
| on the land | odd or even, edge by edge and ring by ring | the number of edges of a part that pass east of the point, by the x at which they do, is odd; or a side has the point |
| a record is kept | the first of the list, from its end | it is left, and no other one of its farm that is left comes before it |
| farms with more than one record | counted at the last but one | counted at the second |
| the calendar | year by year from 1970 | one formula |
| a crop year | the largest of the overlaps, year by year | the period without what lies before and behind; larger than for each earlier year, and at least as large as for each later one |
| the crops | lines for all keys in order | a walk over each farm and each year: a line exactly when there is a usable prediction, for one that none comes before |
| the windows | one after the other | window k begins 364 k days on, and their number by inequalities |
| refusals | the numbers inside each range | the numbers just outside |

### Section 2: what a point in the closed outline is

Take any square with sides along the axes and the side 2 · `t` that has the point P within it or on its border. It may stick out of the map. When `t` is 0 the square is one point, P itself, which is given by whole numbers. P is outside when one of these squares has no point of the land. The contract says this in points, with exact numbers and no rounding:

- `free_has_it`, `free_is_free`: when the answer is 0, there is such a square, its corner is given by fractions, it has P, and no point (x / m, y / m) of it is on the land, for whole numbers x, y and m above 0;
- `none_is_free`: when the answer is 2, every such square with its corner at fractions has a point of the land, and the theorem gives one.

These speak of fractions, and the rule of all points of the plane. The step between them is **not proved in Vox** but short. (a) *Suppose a square at any place has P and no point of the land.* The land is closed and bounded, so the square has some distance from it. The corners of squares that have P fill a square with corners at fractions, or are the point P alone when `t` is 0, so there is one at fractions as near as one likes. It is free too, and by `none_is_free` the answer is not 2. (b) *Suppose the square that is found has a point of the land that is no fraction.* If the point is on an edge of the outline, then the piece of this edge in the square ends at fractions, and an end is land. If not, a small piece of the plane around it is land, and it has fractions in the square. This uses that odd or even does not change between points that no edge parts, also at points that are no fractions, for which Vox has no theorem here. Both are against `free_is_free`.

Also proved: a larger `t` never changes the answer for a point that belongs to the tehsil (`wider`), and of several reasons that hold the smallest is given (`smallest`).

Every function is total. `marks.py` asks the compiler for each one, so the program has an answer for every input if there is room for it.

**To read**, if one wants to know what is stated: the contract in `build.sh`, between `cat > $out/contract.ml` and `END`, about 340 lines. It has all words of the second statement, helpers included, but these, which have no equation there:

| Word | Why, and what else says what it is |
|---|---|
| the types `characters`, `text`, `corner`, `ring`, `part`, `shed`, `spot`, `point`, `sort`, `place`, `step` | a type has no equation. The laws `any_...` make a thing of each from any parts, so none leaves something out |
| `Gap_spec.free_square` | it is a search. The three theorems of section 2 say when it finds a square, and what this square has |
| `Text_spec.cut`, `lines_from` | the way of cutting. `is_cut` and `cut_into` say what is right, and that only one way is |
| `Text_spec.output` | the lines of the definition. The contract says of them that each is right, and `no_other` that no others are |
| `Program.next`, `first`, `is_place`, `to_come` | how `run.ml` asks. `contract` asks in the same way, and says only what the pieces are together |
| `Vox_iarray.at`, `Vox_string_view.contents` | the array library of Vox, trusted: character i, and the characters of a text |
| `Maps_spec.code_of` | a step on trust: the number of a character |
| `Bigint` and `Iarray.length` | the compiler |

The same words with their explanations, easier to read, are in [plain.ml](plain.ml), [plain_answers.ml](plain_answers.ml), [text_laws.ml](text_laws.ml) and at the end of [whole_laws.ml](whole_laws.ml).

The definition says the same once more: all of [land_spec.ml](land_spec.ml), [gap_spec.ml](gap_spec.ml), [crop_spec.ml](crop_spec.ml), [question_spec.ml](question_spec.ml) and [text_spec.ml](text_spec.ml), and what is marked `[@def]` in [half_planes.ml](half_planes.ml) up to `solve` and in [squares.ml](squares.ml) up to `search`. As the second statement leaves one answer only, one may read either.

**Shared by both statements**, so a mistake in one of these would be in both:

| Shared | What fixes it |
|---|---|
| `Gap_spec.free_square`, with `around`, `search`, `misses`, `solve` and `land_edges` | the three theorems of section 2, in the contract |
| `land_point`, the land by the second statement, which these theorems speak of too, so that a mistake in it is in the statement and in the theorems | its equation, in the contract, and the proof that `on_land` of the definition is the same. That this is what the rule calls land is found by tests only |
| `land_by`, the land with all corners m times as large, in these theorems | its equations, in the contract |
| `/` and `mod` of Bigint | x / s = q exactly when q s ≤ x < q s + s, in the contract |
| `append`, `together` | their equations, in the contract |
| `lines_from`, `cut` | each is the only way to cut, in the contract |
| `at`, a character by its place | its equation, in the contract, down to `code_of`, which is trusted |
| the types `corner`, `ring`, `part`, `shed`, `characters` and `text`, and in the theorems of section 2 also `spot`, a corner of a square at fractions, and `point` | the laws `any_...`, in the contract: no condition leaves out a thing of them. Without these laws a wrong program passed, see below |

The formula of the calendar stands in the second statement only, and the contract says what it is: day 0 is 1 January 1970, a year has 365 or 366 days, and 1 July is 184 days before the next 1 January.

By reading only: that both statements say what the rule says. **A mistake made alike in both passes every proof.** Against that there are only the examples, worked out by hand from the words of the rule. `breaks.py` checks how much that is worth, see `ALIKE` and `LIMITS`.

## Tested only

- [run.ml](run.ml), which opens, reads and writes: `runner_test.py`, 361 checks, byte for byte. Among them are a full disk, pipes and a reader that goes away, one file for IN and OUT, a relative path, a file named `-`, 210,000,000 bytes to read, 220,000,000 bytes given out, a missing IN beside an empty OUT, a full stack, standard error closed, and long answers; also 300,000 farm numbers, the first and the last 100,000 among them, each with its line and its record, and each whole point in and around a square with a hole. A special case for one number that is not among these would be found by no test, only by the proofs.
- Time, stack and memory, of which the proofs say nothing.
- `examples.py`: 1,479 lines, with all examples of the rule. For each range of the refusals the last good number and the first bad one, at both ends; the examples of section 2 but one also in a mirror and with x and y exchanged, so each width of 2 · `t` is tried along both axes; each tie of sections 3, 4 and 5; both days around 1 January and both seconds around 1 July for 198 and 199 years; lists of 20 to 200 things in each section that has a list; and for each list and each number of an item one that is wrong only in the last of sixty. Each two reasons of a section that can hold together are tried at once, for records and predictions in one item and in two, in both orders. Squares that stick out of the map are tried at its four edges.
- `model.py`, the rule once more in Python, with the calendar of Python and another way for section 2: 12,500 made-up questions in each run of `runner_test.py`. The same author wrote it, so it finds slips and no wrong reading. When it was first run, 53 answers of section 2 differed; the mistake was in `model.py`.
- [against_reference.py](against_reference.py) asks a [second program](../../reference/farms/README.md), which another author wrote from the rule alone, the same made-up questions, and compares every number and the reason of each refusal.
- `effects.py` changes each of 146 numbers of 6 questions alone. Those that never lead to another answer are listed there with the reason.
- `breaks.py` plants mistakes:

| Kind | | Rejected by |
|---|---|---|
| `BOTH`, in the definition, with the proofs of the code passed over | 121 | a law, in Vox |
| `SHARED`, in what both statements use | 17 | a law, in Vox |
| `CODE`, in the code alone | 17 | the code's own proofs, in Vox |
| `LOOSE`, in the second statement, which then says less | 20 | a law, in Vox, mostly that one answer is right |
| `ALIKE`, those of `BOTH` and `SHARED` but two with the definition itself run, as if every statement had the same mistake | 136 | `examples.py` |
| `LIMITS`, each number in the refusals one higher and one lower | 56 | `examples.py` |
| `RUN`, in `run.ml` | 12 | `runner_test.py` |
| `TESTS`, in a program built without proofs | 8 | the test that is named |
| `BUILD`, whole wrong programs of [attacks.py](attacks.py), steps on trust, weaker or missing laws, an emptied second statement, modules, other tools | 40 | `build.sh` |

Three changes that are no mistake are accepted, and the definition without a mistake passes the examples. Two mistakes are not in `ALIKE`, as no answer can show them: a leap year each fourth year changes nothing between 1900 and 2099, and `misses` is never run. In `ALIKE` section 5 runs through the tree of `picks.ml`, as the definition goes over 10^13 keys. When `ALIKE` first ran, two mistakes passed the examples of that time: the length of a period in the place of its overlap, and a check that looks at the first two records only. Others may pass these.

That a proof fails does not show that the law is false. The mistakes are those that the author thought of.

Times on a Mac mini (M-series), with the peak of memory:

| Question | Time | Memory |
|---|---|---|
| one watershed of 100,000 corners, 100,000 points in its box | 1.2 s | 0.35 GB |
| the same, each point within 10 µdeg of a corner in x and in y | 2.8 s | 0.35 GB |
| 100 watersheds of 1,000 corners, 100,000 points | 1.3 s | 0.35 GB |
| 24,964 watersheds of 4 corners in rows, 100,000 points | 8.2 s | 0.35 GB |
| 500,000 records of 100,000 farms | 2.6 s | 0.63 GB |
| 500,000 predictions for 100,000 farms | 3.6 s | 1.3 GB |

200,000 lines of section 5 with one prediction each take 3.1 s.

**Many edges at one height are slow.** Section 2 puts the edges on shelves by their y, and a point looks at all edges of its shelf, so there the time grows with the product of the two. A comb with 8,000 teeth that all point north, 16,002 corners, takes 19 s for 8,000 points, and the same comb with teeth to the east 0.12 s. One with 25,000 teeth did not end in 60 s. The same holds when the whole outline is lower than some 10^10 units, or 10 µdeg, which no watershed is.

It has seen no real watershed, farm or prediction.

## What reviews found

Two reviews by readers who had not written it found no wrong answer of the program. They did find wrong programs that `build.sh` accepted:

- The first: a second statement that was replaced by the definition, or made empty; a false law, with another solver or `shasum` in `PATH`; another compiler with a blank behind its name; and a `run.ml` that cuts the output at 200 MB.
- The second, on the repaired version: none of 60 planned changes was accepted, but **two wrong programs passed the unchanged `build.sh` with every proof and test**. In one, `Text_spec.at` took a last character 7 for a line feed, and the contract had no equation for `at`. In the other, the type `spot` had a condition that left out squares with their corner south of 20 S and west of 20 W, so "every such square" said less, and a point there far from the land got 2 in place of 0. It also found that `open struct ... end` and longer names of attributes passed a check that was said to refuse modules, and that without the contract the tests let two special values through: one farm number without a line, and one point of a gap.

Each of these is refused and planted in `breaks.py`. That two rounds found some does not mean that there are no others.

## How the rule was read

- *Below 0* is no number of things, so a count below 0 makes a line no question, and so do a `cut`, `blank` or `first` that the rule does not name.
- A ring with 3 corners may have them all at one place. *Shape* counts corners as they stand.
- *Any other of its farm* in section 3: the two numbers behind the marks speak of the records after step 2, as the rule says in its answer.
- Records with `farm` 0 and `blank` = `one` are one farm, and count as one with more than one record.
- *No year* in section 4 is `0 0`, and an answer with a year has a 1 in front of it.
- `end` at most `start` is looked at after the refusals.
- The crop year is searched from 1899 to 2099. No other has a part of a period that is not refused.

## Not said

- That outlines, records or predictions are right or belong together. Whoever writes the questions has to see to it. Coordinates have to be written as whole numbers of 10^-15 degrees, without a machine number on the way that keeps only 16 digits.
- How the texts of farm numbers are made numbers from 0 to 10^9.
- The outline of the closed tehsil as a list of corners. The program answers for points.
- That the rule is what the team wants, or what CoRE Stack does.

## Trusted

- Vox and Z3, the OCaml compiler and its system. `build.sh` holds the compiler, the script `native/areas/voxc` and Z3 to checksums, but not the library of the compiler or what the compiler calls: the assembler and linker of the system.
- The array library of Vox, whose ten files are held to a checksum.
- `code_of` in `native/zones/maps_spec.ml`, a step on trust: a character has a number, always the same. That it is the number of the byte is tested.
- `build.sh`, `trusted.py` and `marks.py`, which are not checked themselves, and the tools that they call: `/bin/bash`, `/opt/homebrew/bin/python3`, and `env`, `tr`, `sed`, `grep`, `shasum` (a program in Perl), `cut`, `cat`, `cp`, `rm`, `mkdir`, `find`, `sort`, `uniq`, `dirname` and `basename`. They are looked for in `/opt/homebrew/bin`, `/usr/bin` and `/bin` alone, in this order, whatever `PATH` is. Who can write to these folders can deceive `build.sh`.
