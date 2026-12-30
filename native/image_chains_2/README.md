# From the stored images to the figure, second part

The [rule](../../experiments/coverage/images/rule_10.md) in Vox. There are two programs:

- `month`, section 2: the evapotranspiration of a month from stored trees, the other half of entry 35. One question takes the stored numbers, the weather and the trees, and gives the figure of each month. All between is exact, and a figure is rounded once. It is described here.
- `slopes`, section 4: whether a cell is steep, and the label of entry 87. It is described in [slopes/README.md](slopes/README.md).

```
native/image_chains_2/build.sh                     # proves both, links the runners and tests them, about 6 min
python3 -I native/image_chains_2/breaks.py month   # deliberate mistakes, two at a time, about 18 min, after build.sh. The other is breaks.py slopes
```

Section 3 of the rule is not here, and section 5 is no part of this folder.

**What stays an input**: which trees belong to the pixel, `right` and `up`, and which stored pixel and which cells of the weather an output pixel takes its numbers from. A cloudy pixel is `M` only when the caller says so. The caller rounds the numbers of GLDAS, fractions of 32 bits, to billionths first.

**What is not here.** Gaps between the months are not filled: that is entry 37. No whole chain was compared with Earth Engine.

## Input and output

`native/build/image_chains_2/image_chains_2_month IN OUT`. Each line of IN is one question: whole numbers with blanks between them, and `M` for a missing one. OUT has one line for each.

*windows* `right up short a b side`, the number of scenes and these, up to 400, the number of weather images and these, up to 5,000, the number of trees and these, up to 1,000.

| Part | The words |
|---|---|
| *windows* | the way and five numbers, as in [native/images](../images/README.md): `0 from to 0 0 0` one window, `1 year month count 0 0` months, `2 year 0 0 0 0` a year from July, `3 from to step length end` steps |
| `short` | 0 `none`, 1 `leave` |
| `right`, `up` | how far the pixel is from the lower left corner, in billionths of the distance between two corners |
| `a`, `b` | the scale: the figure is the mean of the trees, in millionths of the unit of the model, times a / b |
| `side` | 4 is what the code does, as each corner is a mean of 16 cells of GLDAS. We recommend 1 |
| a scene | its time in milliseconds from 1 January 1970, and the stored numbers of Landsat 8, B1 to B7 and T, whole numbers from 0 to 65,535 |
| a weather image | its time, and then `side` · `side` *layers*. A layer has 17 · 4 numbers: for each quantity one number of the corners lower left, lower right, upper left, upper right. Layer j has the number j of each corner. A number is in billionths of the unit of its quantity |
| a tree | a leaf is in millionths of the unit of the model, a tenth of a mm per day, and a limit in billionths. It is the number of nodes and these, `0 leaf` or `1 feature limit yes no`, or `-1`, the number of characters and these, as in [native/stored_forest](../stored_forest/README.md) |

The 17 quantities, k from 0 to 16, are the features 9 to 25, with the units that the page of GLDAS-2.1 gives. The program does not look at a unit.

| k | | k | |
|---|---|---|---|
| 0 | `Rainf_tavg`, kg/m²/s | 9 | `Qsb_acc`, kg/m² |
| 1 | `RootMoist_inst`, kg/m² | 10 | `Swnet_tavg`, W/m² |
| 2 | `SoilMoi0_10cm_inst`, kg/m² | 11 | `Lwnet_tavg`, W/m² |
| 3 | `CanopInt_inst`, kg/m² | 12 | `Qg_tavg`, W/m² |
| 4 | `AvgSurfT_inst`, K | 13 | `Qh_tavg`, W/m² |
| 5 | `Qair_f_inst`, kg/kg | 14 | `Qle_tavg`, W/m² |
| 6 | `Wind_f_inst`, m/s | 15 | `SWdown_f_tavg`, W/m² |
| 7 | `Psurf_f_inst`, Pa | 16 | `Tair_f_inst`, K |
| 8 | `SoilTMP0_10cm_inst`, K | | |

Example 14 of the rule with b = 100, two scenes, one weather image of 68 ones and two trees, is the line

`0 0 31 0 0 0  0 0 1 1 100 1  2  0 1 1 1 1 3 1 1 1  1 1 1 1 1 4 1 1 1  1  0` and 68 times `1`, then `2  3 1 2 500000000 1 2 0 1000000 0 2250000  1 0 1200000`

and its answer is `0 14125 0 2 2`. The mean of the trees is 1,412,500 millionths, and a / b is 1/100.

Counted from 0, scene i begins at word 13 + 9i. The weather begins at word 14 + 9 · scenes, each image is 1 + 68 · `side`² words long, and in it number j of quantity k in corner c is word 1 + 68j + 4k + c. This is proved (`scene_place`, `weather_place`, `trees_place`).

The answer is `0`, and for each window the figure, its reason, the number of scenes and that of those with a value. With a = 1 and b = 10,000 the figure is in thousandths of a mm per day. A question that is refused has its number alone:

| 2 | 11 | 13 | 14 | 15 | 16 | 17 | 18 | 19 |
|---|---|---|---|---|---|---|---|---|
| no question | Window | Size | Scene | Time | Weather | Place | Tree | Scale |

A program prints `done` and ends with 0, also when questions are refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, the stack is full or anything else fails. OUT is opened when all answers are there.

## Proved

**The program** (`contract` in [build.sh](build.sh)). For every input the program gives the text of the definition, and it is right by a second statement, from the numbers of the question to its figures. Two right answers are equal (`no_other`, `no_other_for_it`). All proved code is total: it ends and raises nothing, as long as there is memory and stack. Numbers are of any size.

**The hand-overs.** The second statement never takes a number from the step in front of it:

| Hand-over | Definition | Second statement |
|---|---|---|
| images of a day to a number of a corner | the day of native/stored_forest, layer by layer | the number at place j of corner and quantity, over all images whose time fits |
| numbers to the corner | a line with weights 1, from the first number on | the parts that are there, over one common denominator |
| corner to a quantity | the line between four cells, from a fraction | the excess of the four parts over the limit |
| quantities to a leaf | the walk from node 0 | the leaf that no split has on its wrong side |
| leaves to a scene | one sum from the first tree on | the leaves of all trees, from the last on |
| scenes to a month | the values are worked out once, and each window adds its own | each window counts and adds the scenes whose day is one of its days |
| month to the figure | a division | the whole number that is nearest to a · sum / (b · trees · scenes) |

| Law | |
|---|---|
| `written_is_read`, `read_is_written` | a question is read from a line exactly when the line is the one that is written for it |
| `its_windows` | the days of the windows are the answer of native/images to its own question, and no other answer is right for that |
| `scene_alone` | with `side` 1 a scene has the value that native/stored_forest gives to a pixel with the same numbers |
| `far_weather` | a weather image on the day of no scene can be put in anywhere, and the answer is the same, when neither question is refused |
| `within_leaves` | a figure lies between the lowest and the highest leaf, each scaled and rounded like it |
| `one_scene` | with `side` 1 and one scene with a value in a window, the figure is the number of native/stored_forest for this scene |
| `leave_same` | where `none` gives a scene a value, `leave` gives the same |
| `both_orders` | when each number of a corner is there in all images of the day or in none, the mean over its numbers first and then over the images is the same fraction |
| `unread_refused` | a question with a text that is no tree is refused |
| `picture_is_read`, `read_is_a_picture`, `numbers_count`, `unused_are`, `names_are` | what a tree as text is, from native/stored_forest |

**The conditions are met** (`premises.ml`). There are questions that are not refused with each number of scenes, weather images, trees and each `side` that the rule allows, any scale, and any tree that is not refused.

**What the words mean.** `words.ml` and `letters.ml` have an equation for each word of the format and the second statement, 349, and `marks.py` holds each against the text of its definition, sign by sign.

None of this says that the rule is right, or that both statements read it right. That a mean does not depend on the order of the scenes or of the trees is no law here.

## Reused, and what is glue

No finished folder was changed. The files of others are used as they are, by `order.txt`, with a checksum for each. Lines without blanks and comments, by [count.py](../../experiments/reuse/count.py). The split between the rows is by file, and so it is rough:

| | Lines |
|---|---|
| a step that no folder had: a corner of several numbers (`corner_laws`, and part of `scene_spec` and `plain_scene`) | about 100 |
| the format of a line and its places (`chain_spec`, `format_laws`, `seat_laws`) | 244 |
| glue: which number goes where, months from scenes, which question is refused | about 360 |
| laws that a reader looks for (`expect_laws`, `order_laws`) | 189 |
| all new lines that are proved | 891 |
| not proved (`run.ml`) | 18 |
| taken over, without the array library of Vox | 2,893 |

Four files of the glue are copies from native/image_chains/cells: the windows, the order of the refusals and the text around them. They cannot be taken by `order.txt`, as they name the files and the types of the question there. `index.ml` is the same, and so is all of `question_spec.ml`, `rule_plain.ml` and `rule_laws.ml` but for 14 lines that name the figures, the refusals or the condition `has_room`. `run.ml` differs in the name of the program alone. Nine small laws in `expect_laws.ml`, about 35 lines, are copied from `heart_laws.ml` of native/stored_forest or follow it closely.

**What was hard.** The laws of native/stored_forest speak of a whole question with whole numbers in its cells, and a corner here is a fraction. So the laws of the features and the walk are used through a question that exists in the proof only: it has as many images as the common denominator of the corner. Its `question_spec`, `rule_plain`, `index` and `heart_laws` have the names of files here and are not used.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones; and `run.ml`, with a checksum of the text that was read and tested. [trusted.py](../trusted.py) has a checksum too.

## Tested only

- `examples.py`: 5,664 questions, among them the examples 14 to 16 of the rule, both ends of each range with the next number outside, each fault of a name beside each of every later name and with no scene, no weather or no window, and questions made by chance. The answers are worked out from the words, but for the groups `ends, model` and `by chance`, which have those of `model.py`. The first review found seven mistakes that could be made everywhere alike without being seen, and wrote 148 of the questions. They were checked from the words and taken over.
- `model.py`: the rule once more in Python with fractions, by the same author. It takes the windows, the features and the reading of a text from the models of native/image_chains and native/stored_forest. It finds slips and no wrong reading.
- `effects.py` changes each number of 24 questions alone. Each has an effect on an answer, but for those that say the layout, the unused numbers of the windows, and the two nodes of a split, where any other one is refused.
- `long_lines.py`: 7 questions as large as the rule allows or nearly so, or with a tree that is larger.
- `runner_test.py`: 362 runs. Each byte in front of a number and in its place, files, pipes, names, signals, a full disk, a full stack, and each number with a power of two added.
- `against_reference.py`: made-up questions, answered by [a second program](../../reference/image_chains_2/README.md) that another author wrote from the words of the rule alone. For the seeds 1, 4 and 5, 18,000 questions of the three kinds of this section, no answer differs: 10,479 are answered and 7,521 refused. The kind `large` was asked once, with all 400 scenes and 5,000 weather images: 7 questions for both programs, and none differs. The second program can plant mistakes in itself. 46 of them change an answer of this section, and each is seen in the first 600 questions. `build.sh` compares 50 of each kind but `large`, and holds the second program by its checksum.
- `breaks.py month` plants the mistakes of `month/mistakes.py`, and each is found where it should be:

| Kind | | Rejected by |
|---|---|---|
| in the definition, which is the code | 47 | a proof |
| in the second statement, which then says less | 15 | a law |
| in both alike, or in the format, which both share | 9 | `words.ml`, and `examples.py` |
| the same in `words.ml` and `model.py` too | 14 | `examples.py` alone |
| in `run.ml` | 6 | `runner_test.py` |
| steps on trust, laws that are false or say less, names hidden, a changed file of another folder, emptied tests, another compiler, solver or interpreter | 38 | `build.sh` |

  5 more changes are no mistake and are accepted.

  A mistake that is made alike in the definition, the second statement, `words.ml` and `model.py` passes when no example shows it.

## Speed

Once each on a Mac mini (arm64) with other work on it. All of this was run on arm64 only. The 14 months of the code, 400 scenes and 3,408 weather images:

| | Numbers | Time | Memory |
|---|---|---|---|
| `side` 1 | 240,054 | 0.3 s | 39 MiB |
| `side` 4 | 3,716,214 | 9.4 s | 511 MiB |
| 5,000 images, `side` 1 | 349,902 | 0.4 s | 52 MiB |
| 5,000 images, `side` 4 | 5,449,902 | 14 s | 741 MiB |

With 400 scenes on one day and 5,000 images of `side` 1 on it, it takes 3.7 s. A tree of 99,999 nodes takes 0.2 s.

## How the words were read

- **The mean of a corner** is over the images first, for each of its numbers, and then over the numbers. The other order can give another mean when a number is there in some images and not in all. The rule says that this was not seen in GLDAS.
- **A corner with some of its numbers** is there, also with `none`. It is missing when all are.
- **A scene in two windows** counts in both, and a scene twice in the list counts twice.
- **No tree, and more than 1,000 trees**, are *Tree*. *Size* is for scenes, weather images, `side`, and the number of windows.
- **A `side` that does not fit** the numbers of the line makes no question. *Size* is seen when the numbers fit, or when there is no weather.
- **Why a scene has no value** is not in the answer.
