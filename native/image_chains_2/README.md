# From the stored images to the figure, second part

The [rule](../../experiments/coverage/images/rule_10.md), sections 2 to 4, in Vox. There are three programs:

- `month`, section 2: the evapotranspiration of a month from stored trees, the other half of entry 35. One question takes the stored numbers, the weather and the trees, and gives the figure of each month. All between is exact, and a figure is rounded once. It is described here.
- `crop`, section 3: the kind of crop of entry 93, from the images of a year to the class. It is described in [crop/README.md](crop/README.md).
- `slopes`, section 4: whether a cell is steep, and the label of entry 87. It is described in [slopes/README.md](slopes/README.md).

```
native/image_chains_2/build.sh                     # proves the three, links the runners and tests them, about 8 min
python3 -I native/image_chains_2/breaks.py month   # deliberate mistakes, two at a time, about 20 min, after build.sh. The others are breaks.py crop and breaks.py slopes
```

Section 5 of the rule is no part of this folder.

**What stays an input**: which trees belong to the pixel, `right` and `up`, and which stored pixel and which cells of the weather an output pixel takes its numbers from. A cloudy pixel is `M` only when the caller says so. The caller rounds the numbers of GLDAS, fractions of 32 bits, to billionths first.

**What is not here.** Gaps between the months are not filled: that is entry 37. No whole chain was compared with Earth Engine. Entry 35 is two programs with one question each: this one, and the NDVI of a month in [native/image_chains](../image_chains/README.md). The date that the catalogue gives a month, its start + 15 days, is not given out.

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
| `scene_adds` | a scene put in at any place adds to a window what it adds alone: one scene, one with a value or none, and its value |
| `has_figure` | a window has a figure exactly when one of its scenes has a value |
| `copies` | with `side` 1, a question whose numbers stand `side` · `side` times in each corner, for each `side` up to 4, has the same whole answer, also when it is refused |
| `scene_alone` | with `side` 1 a scene has the value that native/stored_forest gives to a pixel with the same numbers |
| `far_weather` | a weather image on the day of no scene can be put in anywhere, and the answer is the same, when neither question is refused |
| `within_leaves` | a figure lies between the lowest and the highest leaf, each scaled and rounded like it. The law asks for `is_good`, which each question that is not refused meets |
| `one_scene` | with `side` 1 and one scene with a value in a window, the figure is the number of native/stored_forest for this scene |
| `leave_same` | where `none` gives a scene a value, `leave` gives the same |
| `both_orders` | when each number of a corner is there in all images of the day or in none, the mean over the images for each number first, and then over the numbers, is the same fraction |
| `of_the_day` | an image is of the day of a scene from 12 hours before it on, and up to and without 12 hours after it |
| `image_counts` | what an image adds to a corner, for lists of any length: one image more, with the mean of those of its numbers that are there. An image of another day, or without a number there, adds nothing |
| `features_say` | on which side of a limit each of the features 0 to 8 is, in the eight stored numbers of the scene |
| `unread_refused` | a question with a text that is no tree is refused |
| `picture_is_read`, `read_is_a_picture`, `numbers_count`, `unused_are`, `names_are` | what a tree as text is, from native/stored_forest |

**The conditions are met** (`premises.ml`). There are questions that are not refused with each number of scenes, weather images, trees and each `side` that the rule allows, any scale, and any tree that is not refused.

**What the words mean.** `words.ml` and `letters.ml` have an equation for each word of the format and the second statement, 349, and `marks.py` holds each against the text of its definition, sign by sign.

**What each law speaks of.**

- Of the whole answer, or of whether there is one: `far_weather`, `copies` and `unread_refused`. `written_is_read` and `read_is_written` speak of the whole line.
- Of the figures of one window: `has_figure`, `within_leaves` and `one_scene`. They name `Means_spec.figures`. In a question that is not refused the answer is 0 and then these figures, one window after the other, by the definition in `question_spec.ml` and `means_spec.ml`.
- Of the counts and the sum of one window: `scene_adds`. `figures` makes the figure from them.
- Of one scene, one image or one corner: `scene_alone`, `leave_same`, `both_orders`, `of_the_day`, `image_counts` and `features_say`. A value reaches the answer only through the sum of its window.

Together `scene_adds` and `has_figure` say, for lists of any length, what one more scene changes and when a figure is there. A least number of scenes, a cap on the list or a scene that is not counted as it is like another one would break one of them.

None of this says that the rule is right, or that both statements read it right. That the order of the trees has no effect is no law here.

## Reused, and what is glue

No finished folder was changed. The files of others are used as they are, by `order.txt`, with a checksum for each. Lines without blanks and comments, by [count.py](../../experiments/reuse/count.py). The split between the rows is by file, and so it is rough:

| | Lines |
|---|---|
| a step that no folder had: a corner of several numbers (`corner_laws`, and part of `scene_spec` and `plain_scene`) | about 100 |
| the format of a line and its places (`chain_spec`, `format_laws`, `seat_laws`) | 244 |
| glue: which number goes where, months from scenes, which question is refused | about 360 |
| laws that a reader looks for (`expect_laws`, `order_laws`, `more_laws`) | 316 |
| all new lines that are proved | 1,018 |
| not proved (`run.ml`) | 18 |
| taken over, without the array library of Vox | 2,893 |

Four files of the glue are copies from native/image_chains/cells: the windows, the order of the refusals and the text around them. They cannot be taken by `order.txt`, as they name the files and the types of the question there. `index.ml` is the same, and so is all of `question_spec.ml`, `rule_plain.ml` and `rule_laws.ml` but for 14 lines that name the figures, the refusals or the condition `has_room`. `run.ml` differs in the name of the program alone. Nine small laws in `expect_laws.ml`, about 35 lines, are copied from `heart_laws.ml` of native/stored_forest or follow it closely.

**What was hard.** The laws of native/stored_forest speak of a whole question with whole numbers in its cells, and a corner here is a fraction. So the laws of the features and the walk are used through a question that exists in the proof only: it has as many images as the common denominator of the corner. Its `question_spec`, `rule_plain`, `index` and `heart_laws` have the names of files here and are not used.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones; and `run.ml`, with a checksum of the text that was read and tested. [trusted.py](../trusted.py) has a checksum too.

## Tested only

- `examples.py`: 5,724 questions, among them the examples 14 to 16 of the rule, both ends of each range with the next number outside, each fault of a name beside each of every later name and with no scene, no weather or no window, and questions made by chance. The answers are worked out from the words, but for the groups `ends, model` and `by chance`, which have those of `model.py`. The first review found seven mistakes that could be made everywhere alike without being seen, and wrote 148 of the questions. The second wrote 52 more, the group `conditions`, among them eight images of 3 hours with `side` 4, as in the code. They were checked from the words and taken over. For `side` above 1, `copies` speaks of equal numbers in a corner alone. How different ones count rests on the second statement and on the examples.
- `model.py`: the rule once more in Python with fractions, by the same author. It takes the windows, the features and the reading of a text from the models of native/image_chains and native/stored_forest. It finds slips and no wrong reading.
- `effects.py` changes each number of 24 questions alone. Each has an effect on an answer, but for those that say the layout, the unused numbers of the windows, and the two nodes of a split, where any other one is refused.
- `long_lines.py`: 7 questions as large as the rule allows or nearly so, or with a tree that is larger.
- `runner_test.py`: 362 runs. Each byte in front of a number and in its place, files, pipes, names, signals, a full disk, a full stack, and each number with a power of two added.
- `against_reference.py`: made-up questions, answered by [a second program](../../reference/image_chains_2/README.md) that another author wrote from the words of the rule alone. For the seeds 1, 4 and 5, 18,000 questions of the three kinds of this section, no answer differs: 10,479 are answered and 7,521 refused. The kind `large` was asked once, with all 400 scenes and 5,000 weather images: 7 questions for both programs, and none differs. The second program can plant mistakes in itself. 46 of them change an answer of this section, and each is seen in the first 600 questions. `build.sh` compares 50 of each kind but `large`, and holds the second program by its checksum.
- `breaks.py month` plants the mistakes of `month/mistakes.py`, and each is found where it should be:

| Kind | | Rejected by |
|---|---|---|
| in the definition, which is the code | 48 | a proof |
| in the second statement, which then says less | 15 | a law |
| in both alike, or in the format, which both share | 9 | `words.ml`, and `examples.py` |
| the same in `words.ml` and `model.py` too | 18 | `examples.py` alone, or a law for a reader |
| in `model.py` alone, which stands for a mistake made in all texts | 3 | an answer of `examples.py` worked out by hand |
| in `run.ml` | 6 | `runner_test.py` |
| steps on trust, laws that are false or say less, names hidden, a changed file of another folder, emptied tests, another compiler, solver or interpreter | 43 | `build.sh` |

  5 more changes are no mistake and are accepted.

  A mistake that is made alike in the definition, the second statement, `words.ml` and `model.py` passes when no example shows it.

## Speed

Once each on arm64, with other work on the machine. The 14 months of the code, 400 scenes and 3,408 weather images:

| | Numbers | Time | Memory |
|---|---|---|---|
| `side` 1 | 240,054 | 0.3 s | 34 MiB |
| `side` 4 | 3,716,214 | 2.5 s | 347 MiB |
| 5,000 images, `side` 1 | 349,902 | 0.4 s | 45 MiB |
| 5,000 images, `side` 4 | 5,449,902 | 3.5 s | 503 MiB |

With 400 scenes on one day and 5,000 images of `side` 1 on it, it takes 16 s. A real day has 8 images. A tree of 99,999 nodes takes 0.2 s.

## How the words were read

- **The mean of a corner** is taken over the numbers of each image first, and then over the images that have one, as seen in Earth Engine with stored images of MODIS. For GLDAS both orders gave the same where we looked (rule 8, section 3, *Missing cells of GLDAS*). With two images, one with 0 and 30 and the other with 0 and a gap, it is (15 + 0) / 2 = 7.5. The mean over the images for each number first would give 15. The two differ only when a number is there in some images and not in all, which was not seen in GLDAS.
- **A corner with some of its numbers** is there, also with `none`. It is missing when all are.
- **A scene in two windows** counts in both, and a scene twice in the list counts twice.
- **No tree, and more than 1,000 trees**, are *Tree*. *Size* is for scenes, weather images, `side`, and the number of windows.
- **A `side` that does not fit** the numbers of the line makes no question. *Size* is seen when the numbers fit, or when there is no weather.
- **Why a scene has no value** is not in the answer.
- **Two scenes of one day count twice.** Neighbouring rows of one path of Landsat give two scenes of one day, a few seconds apart, and each counts, as in the code. The rule says so in sections 2 and 7, and a reader looks at their times.
