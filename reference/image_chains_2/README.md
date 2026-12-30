# A plain program for whole chains from the images to the figure, part 2

It follows the words of `experiments/coverage/images/rule_10.md`, sections 1 to 4, and of the sections it names in rules 1, 2, 4, 6, 8 and 9, and nothing else. Section 5 is not in it. It is a test for other programs: it is not verification and proves nothing. Only the standard library of Python is used. Parts are taken from `reference/image_chains` and `reference/stored_forest`, which have the same author.
Run in this folder with `../../.tools/venv/bin/python`.

- `image_chains_2.py`: the rule. `answer(question)` takes any question.
- `examples.py`: the worked examples 14 to 16 and 20 to 26, the refusals with two faults that belong to sections 2 to 4, the examples of rule 4 for the clouds, the steps of a label whose slope is not decided, worked out by hand, and two more. 21 checks, all agree.
- `made_up.py [SEED [COUNT [KIND]]]`: made-up questions of thirteen kinds, about 70 seconds in all. 2,000 of each of `trees`, `crop`, `slope` and `label`; with one fault each `refused trees`, `refused crop` and `refused slope` (`slope` and `label`); and with numbers at the ends of their ranges `ends of trees`, `ends of crop` and `ends of label`. The kind `large` has 11 questions with long lists. `starts` and `not decided` are labels, see below. It ends with an error when a case is too seldom, or when an answer is not the one it works out itself. `--cases` prints how many questions each case has.
- `made_up.py SEED COUNT KIND --write`: the questions with their answers as text, in the form below.

**For a comparison.** `made_up.made(seed, count, kind)` gives `(question, cases, answer)`, all from `made_up.py` alone. `made_up.questions(seed, count, answer, kind)` gives `(question, answer(question), cases)` for any function `answer`, and compares nothing.

## The form of a question and of an answer

One line of JSON for each question: a list of the question and its answer. Every number is a whole number without a point or an exponent. Missing (`M`) and `none` for `limits` are `null`. The members of an object are found by their names.

```
[{"question": "slope", "heights": [0, 0, 107, 0, 0], "per": 1200, "edge": 60, "row": 72000, "degree": 111195052, "top": 1, "under": 3}, {"steep": 1, "reason": 0}]
```

**`trees`** (section 2)
- `windows`: `{"way": "one", "from", "to"}`, `{"way": "months", "y", "m", "n"}`, `{"way": "year", "y"}` or `{"way": "steps", "A", "B", "S", "L", "end"}`, as in `image_chains`. There is no `zone`.
- `scenes`: `[time, [B1, ..., B7, T]]`. `side`. `weather`: `[time, quantities]`, 17 quantities of four corners (lower left, lower right, upper left, upper right), each a list of `side` · `side` numbers.
- `place`: `[right, up]`. `short`: `none` or `leave`. `a`, `b`.
- `trees`: each a list of nodes, a leaf `[number]` and a split `[feature, limit, first, second]`, or one string with the lines of its text. The names in a text are the 26 of rule 8.
- Answer: `{"windows": [[figure, reason, scenes, scenes with a value], ...]}`.

**`crop`** (section 3)
- `A`, `B`, `S`, `L`, `end` (`whole` or `cut`). `sensors`, `images`, `below`, `zero` as in `image_chains`: a sensor is `{"masks", "p", "q", "limits"}`, an image `[time, sensor, quality numbers, p, q]`, and p and q are a whole number, `[N, e]`, `null` or `[null, e]`.
- `modis`: `[time, value, quality]`. `before`, `after`, `quality` (`median` or `worst`), `fit_to`, `pairs`, `mark`, `reach`, `single` (`copy` or `none`).
- `centres`: `[class, numbers]`, the numbers written as p and q. `leave`, `least`, `a`, `b`, `c`, `d`.
- Answer: `{"class": [class, reason, place, D, next class, its D, dates in use], "dates": [[value, way of rule 6, mark, way or reason of rule 2], ...]}`.

**`slope`** and **`label`** (section 4)
- `heights`: `[own, west, east, south, north]`. `per`, `edge` (the north edge of the grid), `row`, `degree`, and the limit `top`, `under`.
- `label` has also `start`, `y`, `zone`, `cloud` and `scenes`: `[time, share of clouds, QA60, band 3, band 4, band 8]`.
- Answer of `slope`: `{"steep", "reason"}`, the reason 0, or 1 for a missing height. Of `label`: `{"steep", "reason", "wet", "green", "label", "label_reason", "last", "steps"}`, where `last` is the number of the last step that acted, or 0, and `steps` has the state and the distance of each of the three.
- This program decides every slope, so the reason 5 never comes, unless the question has the member `within`: a number of digits N, with which a slope is not decided when x² / K is nearer to cos² φ than 10^-N. It is no part of the rule, and only the kind `not decided` has it.

A question that is refused has the answer `{"refused": NAME}` and nothing else.

## The words

What could be read in two ways, and how it is read here:

- **The end of the two ways.** When a slope is not decided, the state and the distance of a step are compared each for itself.
- **What `label` gives out**: the answer of `label from images` without `usual`. The first step is read as the test `equal` 1, so its distance is 0 or -1.
- **The numbers of a centre.** "The limits on the size of the numbers there do not hold here" names no other limit. Here it is that of a stored number in rule 9: 10^16, and e from 0 to 149. All else is *Value*.
- **"The value" of each date in the answer of section 3** is the one after the filling, which is compared with the centres. The way and the mark beside it are those before.
- ***Dates*** has also `before` and `after`, 0 to 366, as in rule 6. `a` and `b` go to 10^9 as in rule 9, not to 100,000 as in rule 2.
- ***Least***: `least` is from 1 to the number of dates, so its limit depends on the question.
- **The year of `green`** ends before 30 June: rule 4, section 6, "without that last day". Section 8 of rule 4 has another year.
- **A quality between two** gets the mark 10 by rule 6. So 1/2 and 3/2 stand above 0, a good one with 8, and are never dropped. It is read as it is written.

## Two ways

| | `image_chains_2.py` | `made_up.py` |
|---|---|---|
| fractions | `Fraction` | two whole numbers |
| the calendar | the lengths of the months | `datetime` |
| four corners | the sum with four weights | along x and then along y; with a missing one the parts of the area opposite to each |
| a tree | from node 0 down | from each leaf back to node 0 |
| feature 0 | squares | the root with 120 digits |
| a median | in order | for each number, how many are smaller and how many are equal |
| the line | sums of products | differences from the means |
| the cosine | a series between two whole numbers, with pi by two arctangents | 1 - cos of a small part of twice the latitude, doubled 20 times, with pi by the means of Gauss |
| ties of a slope | x = 0 is looked at first | no decision with 360 digits, and then a check that only a tie is left |
| a label without a decision | the steps are followed twice | what must come out for each start |

Both programs have one author, so a wrong reading of the words would be in both.

## How often would a double decide otherwise?

| Questions | Numbers of 64 bits | An angle of 64 bits | An angle of 32 bits |
|---|---|---|---|
| 1,801 made-up slopes, seed 1, many of them with a limit chosen next to the slope | 109 | 129 | 336 |
| every row of cells from 6 to 38 degrees north, `per` 1,200, limit 1/3, and for each y from 0 to 107 m the two x next to the limit: 8,217,600 slopes | 0 | 0 | 23 |

In the second row the closest slope misses the limit by 2.1 · 10^-9 of its square, so doubles have seven digits to spare. They fail at exact ties and at limits made for it. *Numbers of 64 bits* is x² + y² · c ≥ t · s² · c in doubles, *an angle* is that of the arctangent in degrees.

## What the made-up questions reach

A case of a question is a *slip*: a fault that changes its answer. `made_up.py` works out each answer by the rule and then once with each slip, so a question counts only when the slip shows. Every slip is found by at least 20 of the 2,000 questions of its kind, for the seeds 1 to 10. Some with seed 1:

| | Slip | Questions |
|---|---|---|
| `trees` | a scene rounded to millionths, or to the unit of the answer | 47, 36 |
| | weather exactly 12 h before is too early, 12 h after is in time | 257, 267 |
| | a weather image serves one scene only | 338 |
| | the mean over the images for each number first, and then of a corner | 24 |
| | a corner needs all its numbers, or a missing one is 0 | 167, 251 |
| | the line for each image and then the mean | 38 |
| | a feature of 64 bits | 54 |
| | the mean over all scenes | 296 |
| `crop` | an index, a value of the line, or slope and offset in millionths | 94, 59, 167 |
| | the series in millionths before the distance | 50 |
| | distances of 64 bits | 37 |
| | the last of two that are as near | 203 |
| | a mark at `mark` is dropped | 39 |
| | a missing date is 0 | 513 |
| | `whole` for `cut` | 211 |
| | p and q exchanged | 930 |
| `slope` | a slope at the limit is not steep | 73 |
| | the latitude in whole degrees, or in billionths of one | 411, 169 |
| | the latitude of the north, or the south edge of the cell | 333, 377 |
| | the rows begin with 1; the north edge is always 60 | 347, 310 |
| | the cosine with 10, or 16 digits | 251, 51 |
| | no look at the own height; a missing height is 0 | 44, 223 |
| `label` | the slope in 32 bits | 166 |
| | the greenness is not rounded before the limit | 30 |
| | 30 June is in the year | 220 |

**The ends of the ranges, the last of each list, several on one day.** The three kinds `ends of ...` have 119 slips of their own, each found by at least 20 of 2,000 questions for the seeds 1 to 10. Some with seed 1:

| | Slip | Questions |
|---|---|---|
| `ends of trees` | a stored 65,535, or a stored 0, is missing | 1,299, 1,283 |
| | the mean of each day first and then over the days | 403 |
| | `none` is not asked for the last quantity | 184 |
| | a missing corner with the weight 0 counts | 131 |
| | a corner with the weight 0 stands for the others, when they are missing | 66 |
| | only the first number of a corner in the quantities 10 to 25, or in the last one | 871, 96 |
| | a weather number of 0, 10^18 or -10^18 is missing | 970, 1,024, 1,057 |
| | the last scene, weather image or tree is left out | 1,736, 957, 1,383 |
| | one scene, or one weather image, for each day | 946, 1,014 |
| | one of the quantities 10 to 25 is the one before | 104 to 317 |
| `ends of crop` | a quality number of 65,535, or of 0, is missing | 980, 1,558 |
| | a band of 0 or 10^16, an index of 0, 1 or -1 is missing | 517 to 1,209 |
| | a MODIS value of 0, 10^9 or -10^9 is missing | 340, 172, 168 |
| | a number 0, or 10^16, of a centre is missing | 637, 126 |
| | a centre of class 0, or 255, is left out | 819, 701 |
| | `fit to`, `reach`, `before` or `after` 0 is read as not given | 144, 540, 99, 250 |
| | the last image, MODIS image, centre, class of `leave`, mask or line is left out | 245 to 1,359 |
| | one image, or one MODIS image, for each day | 1,485, 174 |
| | the mean of the images, or of the MODIS images, of each day first | 984, 89 |
| `ends of label` | a height of 0, -1,000 or 10,000, or one below 0, is missing | 462 to 902 |
| | a latitude in the south is 0; a north edge of 0 is 60 | 331, 38 |
| | row 0 is row 1; the last row is the one before | 34, 55 |
| | `start` 0, or 255, is missing | 326, 320 |
| | a band, a share of clouds or a QA60 of 0 is missing | 568, 1,196, 924 |
| | the largest index of 0, or an index below 0, is missing | 496, 734 |
| | the last scene is left out; one scene for each day | 771, 597 |
| | the mean of the scenes of each day first | 425 |

**Long lists.** `large` has 400 scenes with 5,000 weather images, 400 dates, 10,000 images, 10,000 MODIS images, 1,000 centres with 256 classes in `leave`, and 10,000 scenes for a label, all with an answer. 401 scenes and 5,001 weather images are refused as *Size*, the second also beside a wrong window (*Window*) and beside a wrong band (*Size*). A wrong tree beside 5,000 weather images is *Tree*. The questions are the same for every seed. `made_up.py 1 11 large --write` gives 31 MB. The slips are not tried on them.

**The row of a cell.** The grids have `per` 1, 2, 3, odd numbers up to 3,999, 1,200, 3,600 and 10^6, and north edges from -59 to 60. The rows are the first, the last, the two beside the equator, those beside 30, 45 and 60 degrees with a limit that would be met exactly there, and others. The limits lie on both sides of the slope, as near as fractions with 10^9 come, or exactly on it, or one unit beside it.

**The steps of a label.** `starts` has a start of 5, 6, another one and `M`, each with `green` 149,999, 150,000, 299,999, 300,000 and `M` and with `steep` 0, 1 and `M`: 33 questions or more for each of the 60. `not decided` has the same starts and `green` with a slope that is not decided `within` 6 to 18 digits, at least 41 questions for each of the 20. No question of the rule comes to this: of 14,580 slopes from the seeds 1 to 3 the nearest had x² / K at 6.7 · 10^-21 from cos² φ, and only 10^-30 would leave it open.

**Refusals.** Each kind of fault stands alone in at least 20 questions of a kind `refused ...`. In the other kinds each kind of fault stands beside each kind of the next name at least once, and each two names at least 21 times. *Time*, *Quality* and *Value* come twice in section 3, first for the images and then for MODIS, and both are looked at.

## Planted faults

137 faults were put into `image_chains_2.py` itself, one at a time: 90 with a range left out or neighbouring refusals exchanged, and 47 in the steps. 135 are found by at least 20 questions of one kind with seed 1. *Tree* for a wrong number of trees alone, moved before *Place*, is found by 8. One is no fault: without its own line for x = 0 the program gives the same by the bounds. The faults in the slope were planted when it had a latitude.

124 more were put in for the ends of the ranges, the last of each list and several on one day, among them all of the table above but those of the row and the north edge. The 118 in the steps are each found by at least 20 of the 2,000 questions of one kind `ends of ...` with seed 1. The other 6 have another limit for the scenes or the weather images (399, 401 or 100, and 4,999, 5,001 or 1,000), and each is found by a question of `large`. 

44 were put into the slope and the steps of the label with a row in the place of a latitude: the centre of the cell, the refusals and their order, the two reasons, and the two ways. 42 are found by at least 20 questions of one kind with seed 1. The other two are no faults: with a north edge of -60 there is no row, so it is *Latitude* all the same; and the second way with a missing `steep` gives the same as with 0. The scripts are not kept.

For 1,108 questions with two faults it was looked at whether the second is really there, by passing over the first check in the program. In 41 this gave no answer: the first fault is looked at in two places, or the second name cannot be worked out while the first one stands, as with a step of 0 days or a sensor that does not exist.

## Not tested

More than 7 dates, 5 scenes or 16 weather images in a question with an answer, but for the few of `large`, whose numbers are plain, and forests with more than 5 trees or trees deeper than 3 questions. `reference/stored_forest` has large forests and all forms of a text; here a fifth of the trees are texts.
