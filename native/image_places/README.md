# The four cells of a pixel, from its place to the figure of a month

`pet of a month` (entry 36) of the [rule](../../experiments/coverage/images/rule_11.md), sections 2, 3 and 6, in Vox and Lean. The question has the position of a pixel, a block of the stored cells of the grid `modis`, and the images. Which four cells are around the pixel, and how far it is from each, follows inside the proof. In [native/image_chains](../image_chains/README.md) the caller works this out, and nothing checks it.

```
native/image_places/build.sh                          # proves everything in Vox, links the program and tests it, about 5 min
python3 -I native/image_places/pet/lean/check.py      # the 13 theorems on the real place, after build.sh, about 1 min and 3 GB of the disk while it runs
python3 -I native/image_places/breaks.py              # deliberate mistakes, two at a time, or as many as POOL says: with 14 about 20 min. For its Lean part run check.py keep first
```

**From the caller** come the longitude and latitude of the pixel. The code of the source has them in UTM, and the conversion is not proved.

The folder `pet` has this question, and [day](day/README.md) the evapotranspiration of a day (entry 34), and [month_et](month_et/README.md) that of a month (entry 35), each with a build of its own.

## Input and output

`native/build/image_places/image_places_pet IN OUT`. Each line of IN is a question: whole numbers with blanks between them, and `M` for a missing stored number. OUT has one line for each.

*windows*, *place*, `first_column first_row width height`, `lo hi short by what least a b`, the number of images, and for each its first day, its span and `width` times `height` numbers, row by row from the north-west.

| Part | The words |
|---|---|
| *windows* | the way and five numbers, as in [native/images](../images/README.md) |
| *place* | `0 x y under`: longitude x / under and latitude y / under. Or `1 west north size under column row`: the centre of a pixel of a grid |
| `short`, `by`, `what` | 0 `none`, 1 `leave`. 0 `start`, 1 `days`. 0 `total`, 1 `mean` |

The answer is `0`, the left column, the upper row, and for each window the figure, its reason, n and the days. A question that is refused has its number alone: 2 no question, 11 *Window*, 13 *Size*, 14 *Position*, 15 *Block*, 16 *Image*, 17 *Value*, 18 *Least*, 19 *Scale*, 20 *Cells*. A list of another length than the block is no question.

Example 3 of the rule, longitude 1/480 and latitude 60:

```
0 0 31 0 0 0 0 1 28800 480 43199 7199 2 2 0 32700 1 0 1 1 1 1 1 0 8 80 160 80 160
0 43199 7199 18 0 1 8
```

## The reason 5

The column has a cosine in it. Except at longitude 0 and at the latitudes 0, 60 and -60 it is no fraction (`no_fraction`). The program works with two bounds of the cosine, 2 · 10^-40 apart, and from there on without rounding.

- **The column is open** when a whole number lies between its bounds or on one of them. Then the column is `M`, and each window is `M` with the reason 5. No place of the real world is known for which this happens, but one that is looked for can be found: at latitude 45 and longitude 87390748537794184597 / 829991427202632080 the whole number 61,068 is between the bounds.
- **A figure is open** when the least and the largest sum that the bounds allow have two nearest numbers. n and the days are given.

**The images with all their cells share one column.** They are added at the lower bound, and again at the upper bound, and only these two sums are compared. An image that grows and one that falls by as much have the same sum at each place, so 17.5 is decided and gives 18. For such questions some distance between the bounds decides every figure (`closer_figure`).

**Each image with a missing cell has a column of its own.** Its value does not grow evenly, so its smaller and its larger value are added apart from those of the others. So with missing cells the reason 5 does **not** say that the real place is in doubt between two figures. It says that this way of adding does not decide. At longitude 1/120 and latitude 45 two images have the values 8√2 - 11 and 12 - 8√2, one of them with a missing cell. Their sum is exactly 1, and half of it a tie. This question is open for all bounds that are fractions (`gap_open`), and the rule says so. An image that lacks both cells of one side has the same value at both bounds, for example 1/3, and this is added as it is.

## Proved in Vox

**The program** (`contract` in [build.sh](build.sh)). For every input the program gives the text of the definition, and it is right by a second statement, from the numbers of the question to its figures. No other answer is right. The code is total: it ends and raises nothing, as long as there is memory and stack.

The second statement says the place, the cells and the days in another way: a stored number is found by going from cell to cell, the value of an image is a sum over a list of cells, and an image counts by its days one by one. Both statements take the bounds of the column from one file, [bounds_spec.ml](pet/bounds_spec.ml). That these are right is proved in Lean alone. So are the two numbers `right` and `whole` for each bound, with the row, the type `way` there.

**Laws for a reader** ([reader_laws.ml](pet/reader_laws.ml), and the last ones on the reply and the line in [reply_laws.ml](pet/reply_laws.ml)), about the definition, for lists of any length:

| Law | |
|---|---|
| `stored_is` | the number of a cell stands behind those of all rows above it and those to its west |
| `value_when` | an image has a value exactly when, with `leave`, one cell that counts has a valid number, and else each of them has one |
| `cells_matter` | two questions that are not refused, with a decided column and the same words but for the numbers of their images, have one answer when these numbers are alike in the cells that count. A number that is not from `lo` to `hi` is there as good as a missing one. A number beyond ±10^6 is refused with 17 *Value* and is not a missing one |
| `value_on_line` | the value of an image at a bound: the sum of part times number over the sum of the parts, over the cells that count and have a valid number. With a gap the smaller of the two values comes first |
| `shot_adds` | an image that is put in at any place of the list adds to each window what it adds alone: its count, its days, and its value at each bound |
| `alone_adds` | what an image adds alone: its value times the days that count, over the days that it has, at both bounds |
| `none_added` | an image without days in a window changes nothing in it |
| `column_open`, `column_closed` | the column is open exactly when a whole number lies between its bounds or on one, and they are apart |
| `window_told` | which reason a window has, and that there is a figure when both sums have one nearest number |
| `figure_told` | with a decided column, a figure is the nearest whole number to two sums over the divisor, scaled: the smaller sum of the images with all their cells and that of those with a gap, and the two larger ones. The divisor is 1, all days that count, or 8 days for each image |
| `figure_between` | with `start` and `mean`, a figure is between the scaled `lo` and `hi` for one day |
| `windows_apart` | each window has the four values that it has alone |
| `cells_there` | a question that is not refused, with a decided column, has each cell that counts in its block, also when it has no image |
| `centre_between` | the centre of a pixel of a grid is midway between its two sides |
| `refused_as` | which name a question is refused with: all names in their order, each said in the numbers of the question. It is in [question_laws.ml](pet/question_laws.ml) |
| `refused_alone`, `no_question` | a question that is refused has the number of its name alone, the names of its windows first, and all else begins with 0. A line that is no question has 2 alone |
| `words_are`, `place_words`, `image_words`, `full_is` | which word of a line is which number, and what the three flags are. A question can be written as a line exactly when each image has one number for each cell of the block |
| `rounded` | the nearest whole number is the one that is meant above, and a half goes up |
| `lean_speaks` | the place and the numbers of such a question are what the theorems in Lean ask for |

## Proved in Lean

About `Real.cos` and `Real.pi`, and the definitions of `bounds_spec.ml` and `line_plain.ml`, which `translate.py` writes in Lean. The statements are in [Asked.lean](pet/lean/Asked.lean). [Said.txt](pet/lean/Said.txt) has them and the translated definitions as Lean has read them, with each name in full, and `check.py` refuses anything else.

| Theorem | |
|---|---|
| `cosine_between` | the bounds of the cosine are bounds, and at most 10^-35 apart |
| `column_between` | so are those of the column, at most 10^-30 apart, and at the exact places both are the column |
| `row_right` | the row and its rest are exact |
| `column_right` | a column that is decided is that of the real place |
| `column_open` | where it is not decided, a whole number is within 10^-30 |
| `no_fraction` | the column is no fraction but at the exact places, by the theorem of Niven |
| `closer_column` | for each other place some distance between the bounds decides the column |
| `cells_counted` | with a decided column the program asks for the right cells exactly when the real pixel is off the column of the left centres, and for the lower ones when it is off the row of the upper centres |
| `value_right` | which images have a value is the same for both bounds and for the real place |
| `figure_right` | a figure that is right by the second statement is that of the real place |
| `figure_open` | with the reason 5 two choices of columns within 10^-30 have different figures. In each choice the complete images have one column, and an image with a gap can have its own |
| `closer_figure` | with no missing cell some distance between the bounds decides the figure, whatever the images are |
| `gap_open` | with a missing cell there need not be one |

No theorem spans both systems. That the figure of the program is that of the real place follows for a reader who believes three things: that `translate.py` writes the two files rightly in Lean; that the days of an image and the divisor `over`, which Lean takes as they come, are those of the rule; and that the four numbers of an image are those of the four cells of the real place. The second and the third are said by the second statement and the laws in Vox. So `check.py` also works the definitions out in Lean on 297 questions, and columns, rows and figures are those of the program. A missing library is a failure, and `breaks.py` takes one away to see it.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones; Lean and Mathlib, and `translate.py`; and `run.ml`, with a checksum of the text that was read and tested.

**Not said.** That the rule is right, or that both statements read it right. That the longitude and latitude from the caller are those of the pixel. And what becomes of a month without a value: the code of the source fills it from its neighbours, which is entry 37 and not this question.

## Tested only

**A mistake in the text of the rule as we read it** is in both statements, and only an answer that was worked out by hand can show it. All tests run in `build.sh` but the last two.

| | |
|---|---|
| [examples.py](examples.py) | 414 questions with the answer worked out by hand, among them the examples 2 to 6 of the rule, 49 of them from two reviews, and 4,002 by chance, against the program and [model.py](model.py), a plain program in fractions by the author of the proof |
| [effects.py](effects.py) | 40 questions in which each number is changed alone. Which numbers may change which part of the answer is listed |
| [wide.py](wide.py) | the same program with bounds that are wide apart, so that the reason 5 is common: 6,012 questions, 516 with an open column and 800 with an open figure. The ordinary program is linked without it |
| [against_reference.py](against_reference.py) | the program of [another author](../../reference/image_places/README.md), written from the words of the rule: 502 questions in the build. A figure that is open here has to be one that the rule allows to be open. In 29 of 100 questions made to be open it is open here and decided there |
| [runner_test.py](runner_test.py) | 362 runs: lines that are no question, full disks, a full stack |
| [long_lines.py](long_lines.py) | the largest questions. 1,000 windows that each have 366 images is the slowest, 1 to 2 min. All others take seconds |
| [every_change.py](../every_change.py) `image_places` | 915 small changes of model.py. The answers by hand find all but 27. Most of these change nothing, such as one more digit of the cosine. Two or three need a bound that is exactly a whole number, and only `wide.py` has these |
| [breaks.py](breaks.py) | 208 deliberate mistakes, each found by the step that is named for it: in one statement or in both, in the reading that both share, in all files but the laws on the reply, in the tests, in the build and in Lean |

