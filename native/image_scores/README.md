# Scores of a season against past years

The [rule](../../experiments/coverage/images/rule_7.md) in Vox, sections 1 to 3: how far the rain of a season is from that of past years, for the rain of an area or as the mean of the scores of its cells, and where its greenness lies between the lowest and the highest. A question goes from the stored numbers of the days, or of the pixels and images, to the figure of the watershed. Everything between is exact, and the answer is rounded once. Only the mean of the cells rounds twice: each cell to 1 / `fine`, and then the mean.

**The method `gamma` is not here.** The score of the rain is that of `deviation`, and a line cannot ask for the other. [GAMMA.md](GAMMA.md) says what a proof of `gamma` needs.

```
native/image_scores/build.sh                # proves everything, links the runner and tests it, about 3 min
python3 -I native/image_scores/breaks.py    # deliberate mistakes, two at a time, about 20 min
```

## Input and output

`native/build/image_scores/image_scores IN OUT`. Each line of IN is one question: whole numbers with blanks between them, and `M` for a missing one. OUT has one line for each. A window is `d e`, the days from d to e - 1.

| Question | The words |
|---|---|
| rain, `deviation` | `1 least spread flat a b`, the window `now`, the number of past windows and these, the number of cells and their weights, the number of days, and for each day its number and the rain of each cell |
| the mean of the scores of the cells | `3 least spread flat short fine a b`, and then as for rain, from the window `now` on |
| greenness | `2`, *inside*, `third lo hi zero clouds figure past least flat one gone round a b`, the number of windows and these, the last one the season, the number of images and their first days, the number of pixels, and for each its weight and then `red near third quality` for each image |

| Word | |
|---|---|
| *inside* | `0` for `start`, or `1 n` for n days |
| `spread` | 0 `n`, 1 `n-1` |
| `third` | 0 `shortwave`, 1 `green` |
| `zero`, `flat` | 0 `none`, 1 `zero` |
| `clouds` | 0 `last`, 1 `never`, 2 `all` |
| `figure` | 0 `largest`, 1 `mean` |
| `past` | `past clouds`: 0 `count`, 1 `leave` |
| `one` | 0 `other`, 1 `none` |
| `short` | 0 `leave`, 1 `none` |
| `gone` | 0 `leave`, 1 `zero`, 2 `always` |
| `round` | 0 `down`, 1 `nearest` |

The answer to 1 is `0`, the score, the reason, the number of past totals that are there and that of those above 0. The answer to 3 is `0`, the mean, the reason, the weight of the cells with a score, and that of the flat cells: those whose season is there and whose past years are all there, at least `least` of them, and all equal. The answer to 2 is `0`, the VCI, the reason, the weight of the pixels with a condition, and that of those of them whose season was cloudy. A question that is refused has one number alone: 2 when the line is no question, else 11 *Size*, 12 *Window*, 13 *Day*, 14 *Rain*, 15 *Band*, 16 *Quality*, 17 *Weight*, 18 *Least* or 19 *Scale*, the first that holds in the order of the rule.

Example 1 of the rule, eight past days with 2 4 4 4 5 5 7 9 and a season with 9, example 10, three windows with one image each, and example 36, the first one as a mean of one cell:

```
1 3 0 0 100 1  8 9  8 0 1 1 2 2 3 3 4 4 5 5 6 6 7 7 8  1 1  9 0 2 1 4 2 4 3 4 4 5 5 5 6 7 7 9 8 9
2 1 4 0 0 16000 0 0 0 0 2 0 0 0 0 100 1  3 0 8 8 16 16 24  3 0 8 16  1 1  2 3 2 0  1 4 1 0  3 7 3 0
3 3 0 0 0 100 100 1  8 9  8 0 1 1 2 2 3 3 4 4 5 5 6 6 7 7 8  1 1  9 0 2 1 4 2 4 3 4 4 5 5 5 6 7 7 9 8 9
0 200 0 8 8
0 5000 0 1 0
0 200 0 1 0
```

The program prints `done` and ends with 0, also when questions are refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, a reader goes away, the stack is full or anything else fails. OUT is opened when all answers are there.

## The two calculations

*In full*: one question takes the stored numbers and gives the figure, with one contract.

| No. | | |
|---|---|---|
| 62, Earth Engine | in full | with the choices of the table of the rule. `gone` = `always` gives the 0 of the code for an area without a value, and for one without cropland, which is asked with the weight 0 for all its pixels. A season without an image stops the code, and `always` gives 0 for it here |
| 62, local | in part | the code rounds each index to 1/10,000 and each pixel to a whole percent. The rule rounds once, and so does this |
| 57, Earth Engine | in full, with four differences | the score of a cell with `flat` = `zero`, and the area as question 3 with `short` = `leave`. The code takes the mean of a day for `now`. It adds up a window with days missing. It gives 0 for a single past year, and `least` begins at 2 here. It does not round the scores of the cells. With `fine` = 10^12 each is at most 5 · 10^-13 from the exact one |
| 57, local | not here | it is the method `gamma` |

The calendar, the choice of the pixels and their weights are inputs. On Earth Engine a cell or pixel of the code is one of the grid of longitude and latitude, 5,566 m and 500 m wide, and not one of the rain data or of MODIS. See *Code* in sections 2 and 3 of the rule.

## Files

| | |
|---|---|
| [asked_spec.ml](asked_spec.ml), [range_spec.ml](range_spec.ml), [rain_spec.ml](rain_spec.ml), [cells_spec.ml](cells_spec.ml), [green_spec.ml](green_spec.ml), [question_spec.ml](question_spec.ml) | the definition: the questions and how a line says one, the refusals, sections 2, 2b and 3, and the answer to a line. It is also the code |
| [index.ml](index.ml) | the name by which the reused program asks for an answer |
| [plain_range.ml](plain_range.ml), [plain_rain.ml](plain_rain.ml), [plain_cells.ml](plain_cells.ml), [plain_green.ml](plain_green.ml), [rule_plain.ml](rule_plain.ml) | the second statement |
| [reading_laws.ml](reading_laws.ml), [range_laws.ml](range_laws.ml), [score_laws.ml](score_laws.ml), [rain_laws.ml](rain_laws.ml), [cells_laws.ml](cells_laws.ml), [part_laws.ml](part_laws.ml), [green_laws.ml](green_laws.ml), [rule_laws.ml](rule_laws.ml) | that both say the same, that one answer is right, and that a line has one question |
| [order_laws.ml](order_laws.ml), [green_heart.ml](green_heart.ml), [green_order.ml](green_order.ml), [green_more.ml](green_more.ml), [rain_heart.ml](rain_heart.ml), [cells_heart.ml](cells_heart.ml), [cells_order.ml](cells_order.ml) | what a reader would expect |
| [run.ml](run.ml) | opens files and writes, not proved |
| [build.sh](build.sh), [marks.py](marks.py), [said.txt](said.txt) | the checks, and the contract written out once more. `build.sh` also writes `contract.ml`, `words.ml`, `letters.ml` and `premises.ml`, which are named below |
| [model.py](model.py), [examples.py](examples.py), [effects.py](effects.py), [runner_test.py](runner_test.py), [long_lines.py](long_lines.py), [breaks.py](breaks.py) | tests |

## Proved

**The program** (`contract` in [build.sh](build.sh)). For each file it gives one line for each line, and each is right by the second statement for the line in its place. All proved code is total: it ends and raises nothing, as long as there is memory and stack. All numbers are of any size, so there is no bound to prove for the sums. What ties the program that runs to this is the type of `Program.next`, which [run.ml](run.ml) asks for one line after the other and which `said.txt` has in full: the lines from a place on are the one that it gives and then those from the later place on, which is further on in the input, and it ends only where no line is left. `Program.first` is the start of the input. The loop in `run.ml` that asks it and writes each line is read and tested, and not proved.

**The format** (`written_is_read`, `read_is_written`). A question is read from a line exactly when the line is the one that is written for it. So no line has two questions.

**The second statement** says the rule in another way:

| | Definition | Second statement |
|---|---|---|
| total of a window | the days of the list are looked at once, and those in the window are counted | each day of the window is looked for in the list |
| spread | n Σp² - (Σp)² | the sum of the squares of n p - Σp |
| score | a whole root, and one division | the inequalities of the rule without a root, for k and for k + 1 |
| one cell of many | the days are taken apart, one cell after the other | the cell is looked for by its number on each day |
| score of a cell | as above | the largest whole number that is reached, looked for from above |
| days of an image in a window | the later beginning and the earlier end | the 8 days, one by one |
| clear | digits, by division | what the last 2, 3 and 11 digits make |
| value of a window | one pass, with a pool of all values and one of the clear ones | the list of the values, and then its largest or its mean |
| lowest and highest | one pass over the windows, from the first | the list of the values of the range, from the last |
| condition | the season is compared with both ends first | the quotient, and then the cut |
| area | from the first pixel on | from the last pixel on |
| rounding | a division | an inequality |
| refusals | what is in its range | what is outside |

Both use the types of the question.

**One answer only** (`no_other`, `no_other_values`). Two answers that are right for a line are equal.

**What a reader would expect of the greenness**:

| Law | |
|---|---|
| `clear_first` | with a clear value in the window its value is that of the clear images, and it is the same when each image that is not clear has no bands. With `never` this holds without a clear value too, and it says nothing about `all` |
| `cloudy_last` | a window is cloudy only with `last`, with a value, and without a clear one. Its value is that of all its images |
| `ends_of_range`, `range_from_windows` | the lowest and the highest value of the range are values of windows that count, no value of the range is beyond them, and there are at least `least` of them |
| `condition_at_ends` | when the lowest value is below the highest: the condition is from 0 to 1, is 0 exactly when the season is not above the lowest value, and 1 exactly when it is not below the highest |
| `smaller_of_two` | the pixel has the smaller of two conditions. With one alone it has that one with `other`, and none with `none` |
| `score_within` | for an answer with the reason 0: the VCI is from 0 to 100 · a / b, rounded, and the cloudy weight is at most the weight of the pixels with a condition. A number has such a pixel behind it, but for the 0 of `always` |
| `none_behind` | when no pixel has a condition the answer is 0 with the reason 0 for `always`, and else `M` with the reason 1 |
| `no_cropland` | when all weights are 0 no pixel counts, whatever its images hold: the answer is that of `none_behind` |
| `empty_pixel` | one pixel more with the weight 0 gives the same answer, when both questions are not refused |
| `never_clouded` | with `never` and `all` the cloudy weight is 0 |
| `order_of_pixels`, `order_of_past` | another order of the pixels or of the past windows gives the same answer, also when it is a refusal |
| `order_of_images` | images in another order are refused, as their days do not rise. But for this the same answer is right |
| `outside_counts_nothing` | one image more that is outside all windows changes nothing, whatever its bands are and wherever it stands, when both questions are not refused |

**And of the rain**:

| Law | |
|---|---|
| `score_at_mean` | a season with the mean of the past years has the score 0 |
| `score_rises` | with the same totals of the past years, more rain in the season gives no lower score |
| `more_each_day` | more rain in a cell on a day makes the total of no window less |
| `score_when_level`, `level_is_spread` | when all past totals are equal a score is there only with `flat` = `zero`, and it is 0, whatever the season is |
| `common_factor` | all rains times one whole number, 1 or more, give the same answer, when neither question is refused |
| `order_of_years` | another order of the past windows gives the same answer, also when it is a refusal |

**And of the mean of the cells**:

| Law | |
|---|---|
| `cell_is_near` | the score of each cell, as a number of 1 / `fine`, is at most half of such a unit from the exact score |
| `weight_behind` | the weight of the cells with a score is at most that of all cells. A number has at least 1 behind it, and with `short` = `none` all of them |
| `mean_between` | when the scores of all cells that have one lie between two numbers, so does the mean, all rounded alike |
| `one_cell` | one cell of the weight 1, with `a` for `fine` and `b` = 1, has the score of question 1 |
| `order_of_cells`, `order_of_cell_years` | another order of the cells, each with its weight and its rains, or of the past windows gives the same answer, also when it is a refusal |

That the mean is as near as its cells follows from `cell_is_near`, but is not a law here: the exact mean is a sum of roots, and no word of this folder says one.

An order is given by places: each thing is put at its place among the later ones. That each order of a list has such places is not proved here.

**The conditions are met** (`premises.ml`). There are questions that are not refused and have a figure, for each choice of `clouds`, `past clouds`, `one`, `gone` and `round`, with any quality number in the season, and for rain with any scale and any rain of the season. Each condition of a law above has such an input.

**What the words mean.** `words.ml` and `letters.ml` have an equation for each of 291 words of the format, the second statement and the laws, and `marks.py` holds each against the text of its definition, sign by sign.

**What the statements are read as.** [said.txt](said.txt) is what the compiler reads in all statements of `contract.ml`, with every name in full. It has the 26 types that they reach, all types and laws of `program.ml`, the names of the 227 words, and checksums of the statements of `contract.ml` and `premises.ml`, of the equations and of the definitions of all words. [said.py](../said.py) makes it anew in each build and compares it with the text that is kept here. So when a statement, a type or a word gets another meaning, the build stops, however the change is written. One word with a star is an exception, the answer to a question: its definition is neither in it nor in its checksums. `right_values` and `no_other_values` say what it is. One word has no equation and stands there with its definition: `code_of`, which is a step on trust. After a wanted change the new text is `native/build/image_scores/said.txt`, and `said_whole.txt` beside it has in full what the checksums stand for.

None of this says that the rule is right, or that both statements read it right.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones, which takes a character as its number; and [run.ml](run.ml), with a checksum of the text that was read and tested. [trusted.py](../trusted.py), which looks for steps on trust, has a checksum too, so a new line in it ends this build until the sum is changed.

## Tested only

- `examples.py`: the examples 1 to 3 and 7 to 41 of the rule in 194 questions. Examples 4 to 6 are of `gamma`. Each refusal with each choice of the other arguments and with lists that are empty, missing, outside all windows or known, 58,805 questions. 756 questions at the ends of the ranges with the next number outside, and at and beside a half in each place that rounds. 15,437 small ones, 488 lines that are no question, and 40,000 made by chance, which agree with `model.py`.
- `model.py`: the rule once more in Python with fractions, by the same author. It finds slips and no wrong reading.
- `effects.py` changes each of 804 words of twelve questions alone. Each place of a line leads to another answer in one of them, but for a day outside all windows.
- `long_lines.py`: 37 runs with lines as long as the rule allows, or longer by one, see below.
- `runner_test.py`: 429 runs. Each of the 256 bytes at four places of a line, files, pipes, names, signals, a full disk, a full stack, each number of four questions with a power of two added, and 130,000,000 lines.
- `breaks.py` plants 262 mistakes and settings, and each is found where it should be. A step that the solver gave up is reported as `GAVE UP` and counts as not found. 3 more changes are no mistake and are accepted.

| Kind | | Rejected by |
|---|---|---|
| in the definition, which is the code | 122 | a proof in a law |
| in the second statement, which then says less | 25 | a law |
| in both alike, or in the format, which both share | 53 | `words.ml`, and `examples.py` |
| in `run.ml` | 6 | `runner_test.py` |
| in the statements, or in a type or a word of them, so that they say less or could | 19 | `marks.py` or `said.py`. All proofs hold |
| steps on trust, laws that are false, not total or say less, names hidden, a type with a condition, a changed file of another folder, emptied tests, another compiler, solver or interpreter | 37 | `build.sh` |

  A mistake that is made alike in the definition, the second statement, `words.ml` and `model.py` passes the build when no example shows it. Four of these are among the 53, and an example finds each: a half of the condition that goes down, a spread over n in place of n - 1 for two years, a mean that is rounded before the scale, and, with `flat` = `zero`, a cell without rain in all past years that is left out of the flat weight. The second review found the last two, and that their proofs can be mended. It found three more that one law alone refuses. They have an example too: a spread over n for each cell and a score for a dry cell with `flat` = `none` (`one_cell`), and an `always` that needs an image (`none_behind`).
- `against_reference.py`, beside `build.sh`: made-up questions, answered by [a second program](../../reference/image_scores/README.md) that another author wrote from the words of the rule alone. For the seeds 1, 4 and 5, 18,000 questions, a third of them for each of the three kinds, no answer differs. `build.sh` does not run it, and ends when the file has another checksum than the one it knows.

## Long lines and the stack

What runs over a line or its lists of days, cells and pixels is a loop. What runs over the images of one window, the past windows and the pixels of the area once more is as deep as the list is long. All of this was run on arm64 only. The stack is that of OCaml, set by `OCAMLRUNPARAM=l=...`:

| Line | Stack | |
|---|---|---|
| 1,000,000 weights, refused for *Size* | 8 kB | answered |
| 1,000,000 words that are no question | 8 kB | answered |
| 10,000,000 words that are no question | 512 kB | answered |
| 84,005 days, 200 past windows of 366 days | 512 kB | answered |
| 1,000 cells on 1,366 days, also for the mean of their scores | 512 kB | answered |
| 1,000 pixels of 1,000 images, 200 pixels of 5,000 images | 512 kB | answered |
| 1 pixel with 5,000 images | 64 kB | full: the program ends with 3 and leaves OUT as it was |

## Speed

Measured once each on a Mac mini (arm64) with other work on it, for numbers made by chance:

| Question | Time |
|---|---|
| greenness, 100 pixels, 9 years with 46 images each | 0.15 s |
| greenness, 1,000 pixels of 1,000 images, `largest` | 4 s |
| the same, `mean`, 9 windows with 111 images each | 31 s |
| greenness, 200 pixels of 5,000 images, 20 windows | 5 to 6 s |
| rain, 25 cells, 21 years | 0.08 s |
| the mean of the scores of these cells | 0.13 s |
| the mean of the scores of 1,000 cells, 1,366 days | 1.2 s |
| rain, 84,005 days of one cell, 200 past windows | 0.3 s |

`mean` is slow since the sum of 111 fractions is exact. The whole file and all answers are in memory.

## Reused, without a changed line

| From | What | |
|---|---|---|
| [native/images](../images/README.md) | `value_spec`, `value_plain`, `value_laws` | the whole root by halving |
| | `common_plain`, `common_laws` | the first refusal that holds, and one answer with it |
| | `window_spec`, `window_plain`, `window_laws`, `figure_spec` | only since the others open them |
| [native/watershed_texts](../watershed_texts/README.md) | `word_spec`, `cell_spec`, `text_spec`, `scan`, `writing`, `program`, `plain`, `place_laws`, `text_laws`, `whole_laws`, `same_laws` | lines, words, numbers, rounding and writing |
| [native/zones](../zones/README.md) | `real_spec`, `walk_spec`, `maps_spec` | only `code_of` in the last |

`build.sh` has a checksum for each. `index.ml`, `run.ml` and `marks.py` are those of [native/image_values](../image_values/README.md), the second with another name in it.

What did not fit: the difference of two bands of native/images is rounded to millionths, and here it has to be exact. Its windows are in milliseconds with a time zone, and an image is one moment there and 8 days here. Its largest value and its means are of whole numbers, and those of native/image_areas are of numbers over one unit, where here each value has its own number under it.

## How the words were read

- **Lists of different lengths**, a count below 0 or more words than the counts say make the line no question (2). So a line has room for each cell on each day and each image at each pixel. *Size* is for lists that are there and have a length outside the range.
- **A choice** with another number than those above makes no question. `inside` with n outside 1 to 8 is refused as *Window*, as the rule says.
- **An image and a window beyond the end.** An image on day 84,004 covers days up to 84,011. Windows end at 84,005, so only one of them can count.
- **Cloudy for one index** counts also when that index has no condition and the pixel has its condition from the other.
- **`past clouds` = `leave`** takes a cloudy season out of the range and keeps its value. Then the season can lie outside the range and is cut to 0 or 1.
- **The two counts of question 1**, and the two weights of question 3, are given with each reason. Totals that are missing are in neither count.
- **The scale of one cell** in question 3 has no limit of its own, so `fine` can be 10^12 where `a` ends at 10^9.
- **"From 0 to 10,000"** for the VCI with `a` = 100 holds for `b` = 1. The bound is 100 · a / b.
