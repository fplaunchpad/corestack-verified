# From the stored images to the figure, in one question

The [rule](../../experiments/coverage/images/rule_9.md) in Vox, sections 2 to 6. Nearly all steps of these calculations were proved before, in native/image_values, image_areas, images, image_fits and stored_forest. A script or the caller carried the numbers from one step to the next. Here one question takes the stored numbers and gives the figure. The hand-over is inside the contract, all between is exact, and a figure is rounded once.

**For 36 nothing checks the place of the pixel between the four cells.** The caller works it out. Beside a missing cell its last digit can decide the figure: at a place that is exactly 0 a cell does not count, and one billionth further it does.

```
native/image_chains/build.sh                       # proves everything, links the three runners and tests them, about 6 min
python3 -I native/image_chains/lean/check.py       # the theorems on tanh, about 1 min, and 3 GB of the disk while it runs
python3 -I native/image_chains/breaks.py           # deliberate mistakes, two at a time, about 17 min. For its Lean part run lean/check.py keep first
```

## The six calculations

| No. | Folder | Question | |
|---|---|---|---|
| 155 | [dates](dates) | the file of a series with class maps | in full, from the finished NDVI (entry 84) on |
| 80, NDMI | [values](values) | `what` = 1 | in full |
| 81, 227 | values | `what` = 2 | in full |
| 35, the NDVI half | values | `what` = 3 | in full for this half |
| 175 | values | `what` = 4 | in full. A figure closer than 10^-30 to a half may be `M` with the reason 5. Both statements take its numbers from one file, `pair_spec.ml`, so Lean alone holds that these are right |
| 36 | [cells](cells) | a month between four cells | in part: the caller works out the place of the pixel |

The arguments that the code of the project has for each entry are in [section 2 of the rule](../../experiments/coverage/images/rule_9.md), and for 36 in section 6.

These are three programs, since the folders that they take their proofs from cannot be linked into one. See *Names* below.

**A shared day of 155.** Where a value is missing under the map of the window, the code of the project takes the value of the next window, by the map of the next year. Here such a day is `M` with the reason 2, as the rule says since its correction. So the two differ on a day that two windows share, when the map of the first has no pixel of the group.

**What stays an input**: the weights of the pixels (155), the place between four cells (36), and which stored pixel an output pixel takes its number from.

**The place, for the caller of 36.** The rule says it so, and nothing here proves or checks it: for the centre of the output pixel at longitude λ and latitude φ in degrees, C = (180 + λ · cos φ) · 240 - 1/2 and L = (90 - φ) · 240 - 1/2. The whole parts of C and L, rounded down, are the left column and the upper row of the four cells. `right` is the rest of C, and `up` is 1 less the rest of L. Both are then taken in billionths, nearest, so each is from 0 to 10^9 and both ends can be met. When all four cells are there, a place that is wrong by one billionth moves the value of an image by at most 7 · 10^-5 stored units. Beside a missing cell, with `leave`, there is no such bound.

## Input and output

`native/build/image_chains/image_chains_values IN OUT`, and the same for `_cells` and `_dates`. For the first two each line of IN is one question: whole numbers with blanks between them, and `M` for a missing one. OUT has one line for each.

**values**: `what`, *windows*, `zone below zero a b`, the number of sensors and these, the number of images and these.

| Part | The words |
|---|---|
| `what` | 1 the index of the two means, 2 the median of the indices, 3 their mean, 4 `kernel` |
| *windows* | the way and five numbers, as in [native/images](../images/README.md): `0 from to 0 0 0` one window, `1 year month count 0 0` months, `2 year 0 0 0 0` a year from July, `3 from to step length end` steps |
| `below`, `zero` | 0 `none`, 1 `use`. 0 `none`, 1 `zero` |
| a sensor | the number of masks and these; the number of lines for p and these; the same for q; and `0`, or `1 lo hi under` for limits |
| a line | `0 m c d` for `forth`, `1 m c d` for `back` |
| an image | the time in milliseconds, the number of its sensor, the number of quality numbers and these, and `N e` for p and for q, each N / 2^e. A missing N is `M`, and its e has to be from 0 to 149 too |

`zone` is in minutes, from -720 to 840, east of Greenwich above 0. The answer is `0`, and then for each window the figure, its reason, n and k, or for `what` = 1 the figure, its reason, n, n_p and n_q.

**cells**: *windows*, `right up lo hi short by what least a b`, the number of images, and for each its first day, its span and the numbers lower left, lower right, upper left, upper right. `short`: 0 `none`, 1 `leave`. `by`: 0 `start`, 1 `days`. `what`: 0 `total`, 1 `mean`. The answer is `0`, and for each window the figure, its reason, n and C.

**dates**: a file of whole numbers with 8 bytes each, the lowest byte first: `5 A length`, then the numbers of question 3 of [native/image_areas](../image_areas/README.md) without the map of each image, then the year of each map, then the day of each image. A missing number is -10^18. OUT has one number in each line, and `-` for a missing one: `0`, the year of the map of each image, and then the answer to question 3 without the `0` that stands in front of it there.

**The scale.** Each figure is a value times `a` / `b`, rounded to the nearest whole number.

| | The value | For example |
|---|---|---|
| values | an index has no unit. `kernel` is from 0 to 1 | `a` = 1,000,000 and `b` = 1 give millionths |
| cells | the unit of the stored numbers: for the mean per day, for the total over the days of the window | for 36 a stored number is in tenths of a mm for 8 days, so 100 / 1 gives thousandths of a mm per day |
| dates | the mean of a group in the unit of the series. The areas have a scale of their own, `a'` and `b'`, for the unit of the weights | a series in millionths and 1 / 1000 give thousandths |

A question that is refused has its number alone:

| | 1, 2 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| values | 2: no question | Window | Zone | Size | Sensor | Time | Quality | Value | Scale | | |
| cells | 2: no question | Window | | Size | Place | Image | Value | Least | Scale | | |
| dates | 1: another kind, 2: another length | Size | Weight | Class | Limits | Value | Least | Scale | Map | Unit | Date |

Example 1, example 6 and example 8 of the rule for `values`, and example 10 for `cells`:

```
2 0 0 1 0 0 0 0 0 0 1000000 1 1 0 0 0 0 2 0 1 0 3 0 1 0 0 1 0 2 0 1 0
1 0 0 1 0 0 0 0 0 0 1000000 1 1 0 0 0 0 2 0 1 0 2 0 1 0 0 1 0 1 0 1 0
4 0 0 1 0 0 0 0 0 0 1000000 1 1 0 0 0 0 1 0 1 0 3 0 1 0
0 0 31 0 0 0 250000000 500000000 0 32700 1 0 1 1 1 1 1 0 8 80 160 80 160
0 416667 0 2 2
0 200000 0 2 2 2
0 244919 0 1 1
0 13 0 1 8
```

A program prints `done` and ends with 0, also when questions are refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, the stack is full or anything else fails. OUT is opened when all answers are there.

## Proved

**The programs** (`contract` in [build.sh](build.sh), once for each). For every input the program gives the text of the definition, and it is right by a second statement, from the numbers of the question to its figures. Two right answers are equal (`no_other`, `no_other_for_it`). All proved code is total: it ends and raises nothing, as long as there is memory and stack. Numbers are of any size.

**The hand-overs.** The second statement never takes a number from the step in front of it. It says each figure from the question itself:

| Hand-over | Definition | Second statement |
|---|---|---|
| stored number to value | one more line that divides by 2^e, and then the lines, one by one | one quotient, (slope · N + shift · 2^e) / (base · 2^e) |
| quality to value | the bits that are in the mask, as a number | a bit is in both, looked for among 16 |
| p and q to the index | both values are put into one record for the image | each band is worked out again from the image |
| image to window | windows from the first, a list for each | the images whose local day is one of its days |
| values to a mean | one sum from the first on | upper and lower numbers apart, from the last on |
| indices to the median | put in order | the one with enough others on both sides |
| indices to `kernel` | the sizes without sign, put in order | the index whose square has the middle place among the squares |
| four cells to an image | that of native/stored_forest | each cell by its side, its part, and the sum of the parts that are there |
| image to a month | days by native/images | days, one by one |
| day to window | a division | the windows one after the other from A |
| window to year | the first map whose year has the day | the year is counted from 1970, and then its map is looked for |
| map to the series | the number of the map stands in a row for question 3 | the same row, put together from the end of the file, and the second statement of native/image_areas for it |

So p for q, another image or map, a rounded number or a wrong date fails a proof: `breaks.py` plants each.

| Law | |
|---|---|
| `chain_is_read`, `line_is_written` | a question is read from a line exactly when the line is the one that is written for it |
| `its_windows` | the days of the windows are the answer of native/images to its own question, and no other answer is right for that |
| `the_two` | the two indices of `kernel` are those whose squares have the places in the middle |
| `for_lean` | what goes into the numbers of `pair_spec.ml` meets the premises of the theorems below |
| `order_has_no_effect` | two neighbouring images of `values` that change places leave the whole answer as it is, refusals included. Every order comes from such steps |
| `sensor_alone` | another sensor leaves the values and the index of each image of the others as they are |
| `figure_between` | with `what` = 3, when the index of each image of a window is from l to h, the figure is from the whole number nearest to l · `a` / `b` to the one nearest to h · `a` / `b`. This is about each figure that is right, so about the one that is given |
| `mean_between` | the same before the rounding, for any list of fractions |
| `its_map` | image t names the map whose year has the first day of the window of the image |

**The real tanh**, in Lean with Mathlib. The statements are in [lean/Asked.lean](lean/Asked.lean), about `Real.tanh`, for (tanh((n/m)²) + tanh((p/q)²)) / 2 · a / b, with m and q not 0 and a and b from 1 to 10^9:

| Theorem | |
|---|---|
| `pair_between` | the nearest number is between `low_pair` and `high_pair` |
| `pair_right` | when both are one, it is the nearest number |
| `pair_open` | when they differ, a half is at most 10^-30 away |
| `pair_of_one` | the same number twice gives the nearest number to its own tanh |
| `order_kept` | the order of the squares is that of their tanh |

`lean/translate.py` writes the text of `pair_spec.ml` in Lean. [Said.txt](lean/Said.txt) has what the theorems, the statements and the translated definitions say as Lean has read them, without notations and with the full names. It was read beside the files that it comes from, and `lean/check.py` refuses any other text. As in [native/image_values](../image_values/README.md), no theorem spans both systems: that the figure is the nearest number to the real one follows for a reader who believes the translation. That a figure of two indices is never exactly at a half is argued in the rule and not proved.

**The reason 5** comes from ordinary numbers too. With `use`, the images (3, 3) and (11, -9) have the indices 0 and 10, and the mean of the two tanh is just below 1/2. So with `a` = `b` = 1 the answer is `M` with the reason 5, as the rule allows.

**The conditions are met** (`premises.ml`). There are questions with any number of images up to the limit that are not refused, and each file of `dates` has a right answer.

**What the words mean.** `words.ml` and `letters.ml` have an equation for each word of the format and the second statement, 752 when a word of two programs counts twice, and `marks.py` holds each against the text of its definition, sign by sign.

**Not said.** That the rule is right, or that both statements read it right. For `cells`, that the mean of a month lies between its smallest and largest value, or that one image leaves the other months alone. For `dates`, that the order of the images or of the maps has no effect. In `cells` the images have to be in order, so there is no such law.

## Reused, and what is glue

No finished folder was changed. 85 files of others are used as they are, by `order.txt`, with a checksum for each. Lines without blanks and comments, by [count.py](../../experiments/reuse/count.py), from a script:

| | Definition | Law | Code | Not proved | All |
|---|---|---|---|---|---|
| a step that no folder had, and laws on the order, one sensor and means | 145 | 486 | 9 | 0 | 640 |
| the format of a line | 122 | 109 | 0 | 0 | 231 |
| glue: which number goes where, and which question is refused | 335 | 355 | 100 | 0 | 790 |
| not proved | 0 | 0 | 0 | 47 | 47 |
| taken over, with `Tanh.lean` | 2051 | 2554 | 680 | 0 | 5285 |

- **A step that no folder had**: the map of a date (155), and the half sum of two tanh (175). The first also has the reading of its file.
- **Glue** is a little less than half of the new text. It has little mathematics: that two ways to pass a number on are one, and that the refusals of two folders come in one order.
- **Proved again**: only that the years of the calendar begin where native/images says, for 155. Its own laws for this cannot be linked with native/image_areas.
- `dividing.ml` proves nothing new about the figure. It is a quicker way to the same rounding, as the division of Vox takes a time that grows with the square of the length of a number.

### Names

A file of OCaml is a module with the name of the file, and one program cannot have two of one name. [names.py](names.py) looks for this in the `order.txt` of all folders of native/, with the files that each takes from others. It reads the files of a commit and not those of the working folder. [names.txt](names.txt) is the whole table for commit `05ab48d` of 30 December 2026: of 1,275 pairs of lists 810 cannot be linked in full. The build does not use it. The pairs that matter here:

| Folders | Names that both have, with different texts |
|---|---|
| image_areas and image_fits | `asked_spec`, `heart_laws`, `place_laws`, `plain`, `plain_rings`, `program`, `series_laws`, `text_laws`, `whole_laws` |
| image_areas and image_values | `asked_spec`, `heart_laws`, `pixel_spec`, `place_laws`, `plain`, `program`, `text_laws`, `whole_laws` |
| image_areas and images | `figure_laws`, `heart_laws`, `place_laws`, `plain`, `program`, `text_laws`, `together_laws`, `whole_laws` |
| image_areas and stored_forest | `asked_spec`, `heart_laws`, `place_laws`, `plain`, `program`, `text_laws`, `whole_laws` |
| image_areas and watershed_texts | `circle_laws`, `group_laws`, `group_spec`, `place_laws`, `plain`, `program`, `text_laws`, `whole_laws` |
| image_fits and image_values | `answer_laws`, `asked_spec`, `heart_laws`, `index`, `question_spec`, `reading_laws`, `rule_laws`, `rule_plain` |
| image_fits and images | `heart_laws`, `index`, `question_spec`, `rule_laws`, `rule_plain`, `sorting` |
| image_fits and stored_forest | `asked_spec`, `heart_laws`, `index`, `question_spec`, `reading_laws`, `rule_laws`, `rule_plain` |
| image_fits and watershed_texts | `index`, `question_spec`, `rule_laws`, `rule_plain`, `sorting` |
| image_values and images | `heart_laws`, `index`, `question_spec`, `rule_laws`, `rule_plain` |
| image_values and stored_forest | `asked_spec`, `heart_laws`, `question_spec`, `reading_laws`, `rule_laws`, `rule_plain` |
| image_values and watershed_texts | `index`, `question_spec`, `rule_laws`, `rule_plain` |
| images and stored_forest | `heart_laws`, `index`, `question_spec`, `rule_laws`, `rule_plain` |
| images and watershed_texts | `index`, `question_spec`, `rule_laws`, `rule_plain`, `sorting` |
| stored_forest and watershed_texts | `index`, `question_spec`, `rule_laws`, `rule_plain`, `side_laws` |

`program` stands in the most pairs. But if each folder had its own name for it, 750 pairs would be left, and with `plain`, `question_spec`, `whole_laws` and `text_laws` too still 589. So names one by one are no way out.

Single files of them do link, and that is how these programs are made. Two ways around it work in Vox on a small case: `-for-pack` with `-pack`, and a prefix for each file with a file of short names (`-open`, `-no-alias-deps`). The prefix is in use for finished folders in [native/shape_chains](../shape_chains/PREFIX.md). So a library needs a prefix for each folder, and no renaming.

### What was hard

- **The types of a question.** native/image_values asks one question and gives one rounded answer. Its exact value inside had to be taken, and not its answer, and its laws speak of the value too, so they could be used.
- **A sum of 10,000 fractions** has very long numbers. The proof did not mind. The program was slow at the last division alone.
- **The order for `kernel`** is one of squares, and the code sorts sizes. That both have the same two in the middle is the only law on orders that was missing.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones and `blank` of native/library; Lean and Mathlib, by checksum, and `translate.py`; and the three `run.ml`, with a checksum of the text that was read and tested. [trusted.py](../trusted.py) has a checksum too.

## Tested only

- `examples.py`: 8,246 questions, among them all examples of the rule for sections 3 to 6, both ends of each range with the next number outside, each fault of a name beside each of every later name, ties, and questions made by chance. The answers are worked out from the words or are those of `model.py`. A mistake made in all texts and in `model.py` shows only in an answer by hand. The first review found twelve such mistakes, and eleven of them showed in none. So [every_change.py](../every_change.py) changes each sign and number of `model.py` alone, and swaps such as min and max, 1,461 changes, and answers were added for those that no answer by hand found. 57 are left. When the swaps came in, the 6 changes that they added to the list were read: each altered an answer, and each has one by hand. The 57 were read before that, and by that reading, which is no proof, they change nothing, or lie in how close tanh is worked out, or are the limits of 10,000 and 1,000 images, which have answers by hand that this check left out for their length.
  Such a change cannot show a mistake that adds a condition, as that one known image of eleven is too few. The second review found ten of these that no answer by hand showed. So `many_and_few` has 31 answers by hand with many images, windows, maps, pixels or groups where the last one decides, with one known of many, and with two rare things at once. 18 of them are from the review.
- `model.py`: the rule once more in Python with fractions, by the same author. It finds slips and no wrong reading.
- `effects.py` changes each number of 172 questions alone. Each has an effect on an answer, but for those that say the layout, the three behind one window that have to be 0, the `least` of a month by `start`, and the year of a map, where any other year is refused.
- `long_lines.py`: 25 questions as large as the rule allows, or larger by one.
- `runner_test.py`: 2,951 runs. Each byte in front of a number and in its place, files, pipes, names, signals, a full disk, a full stack, and each number with a power of two added.
- `breaks.py` plants 215 mistakes and settings, and each is found where it should be. 3 more changes are no mistake and are accepted.

| Kind | | Rejected by |
|---|---|---|
| in the definition, which is the code | 61 | a proof |
| in the second statement, which then says less | 12 | a law |
| in both alike, or in the format, which both share | 38 | `words.ml`, and `examples.py`. A law refuses five of them too: `figure_between` one in which `b` is left out, `sensor_alone` two in which an image is read by the lines of another sensor, and a law of `dates` two, for which there is then no program |
| the twelve of the first review and the twenty of the second, in `model.py` alone | 32 | an answer by hand |
| in a `run.ml` | 17 | `runner_test.py` |
| in `pair_spec.ml`, or in the texts of Lean | 8 | `lean/check.py` |
| in the statements of Lean, with proofs that fit: a notation behind `//-`, a name of its own in the place of a real one, a statement that says less | 3 | `lean/check.py`, by `lean/Said.txt` |
| steps on trust, laws that are false or say less, names hidden, a changed file of another folder, emptied tests, another compiler, solver or interpreter | 44 | `build.sh` |

  A mistake that is made alike in the definition, the second statement, `words.ml` and `model.py` passes when no answer by hand shows it.
- `against_reference.py`: made-up questions, answered by [a second program](../../reference/image_chains/README.md) that another author wrote from the words of the rule alone. For the seeds 1, 4 and 5, 42,120 questions of seven kinds, no answer differs. In 120 of them a half is closer than 10^-30: 30 get the reason 5, which the rule allows there, and 90 the figure. `build.sh` asks 50 of each kind, and ends when the file has another checksum than the one it knows.

## Speed

Once each on a Mac mini (arm64) with other work on it. All of this was run on arm64 only.

| Question | Time |
|---|---|
| 10,000 images, median or `kernel` | 0.1 s |
| 10,000 images, mean of the indices | 0.8 s |
| 10,000 images, index of the means | 1.0 s |
| the same with e = 149 for each number: mean, index of the means | 12 s, 40 s |
| 1,000 images between four cells, 1,000 windows | 0.3 s |
| 1,000 images and 230 maps of 1,000 pixels | 0.8 s |

## How the words were read

- **Two maps with one year** are *Date*, and other numbers of quality numbers than masks make no question, unless the image names no sensor. The rule says both since.
- **Each window** of a list has its own answer, and the list of the windows itself is not in the answer.
- **`e`** is looked at also when N is `M`.
- **More than 1,000 windows** are *Size* before the sensors are looked at, as the windows come first.
- **`a` and `b`** are from 1 to 10^9, but in `dates` b is to 10^12, as in rule 3.
