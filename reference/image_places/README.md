# A plain program for the place of a pixel, its cells of weather, and its zone

It follows the words of `experiments/coverage/images/rule_11.md`, and of the sections it names in rules 1, 8, 9 and 10, and nothing else. It is a test for other programs: it is not verification and proves nothing. Only the standard library of Python is used. Parts are taken from `reference/image_chains_2`, which has the same author.
Run in this folder with `../../.tools/venv/bin/python`.

- `image_places.py`: the rule. `answer(question)` takes any question. `may_be_undecided(question)` is for `pet of a month`, see below.
- `examples.py`: the worked examples 1 to 6 and 8 to 14, the refusals with two faults, a tie with roots, a flat sum, and a month of evapotranspiration. 19 checks, all agree.
- `made_up.py [SEED [COUNT [KIND]]]`: made-up questions, 2,000 of each kind, about three minutes in all, more than half of it for `day` and `month`. The kinds are `day`, `zone`, `month`, `pet`, `flat pet`, `open pet`, for each question `refused ...` and `two faults of ...`, and `large` with 8 questions. It ends with an error when a case is too seldom, or when an answer is not the one it works out itself. `--cases` prints how many questions each case has.
- `made_up.py SEED COUNT KIND --write`: the questions with their answers as text, in the form below.
- `planted.py [SEED]`: faults planted in `image_places.py`, about five minutes.

**For a comparison.** `made_up.made(seed, count, kind)` gives `(question, cases, answer)`, all from `made_up.py` alone. `made_up.questions(seed, count, answer, kind)` gives `(question, answer(question), cases)` for any function `answer`, and compares nothing.

## The form of a question and of an answer

One line of JSON for each question: a list of the question and its answer. Every number is a whole number without a point or an exponent. Missing (`M`) is `null`. The members of an object are found by their names.

- `position`: `{"way": "point", "x", "y", "under"}` or `{"way": "grid", "west", "north", "size", "under", "column", "row"}`.
- `block`: `[first column, first row, width, height]`. The numbers of a block stand row by row, from the north-west.
- `short`: `none` or `leave`. `a`, `b`: the scale.
- `windows`: `{"way": "one", "from", "to"}`, `{"way": "months", "y", "m", "n"}`, `{"way": "year", "y"}` or `{"way": "steps", "A", "B", "S", "L", "end"}`, as in `image_chains`.

**`pet of a month`** (36)
- `windows`, `position`, `block`. `images`: `[first day, days, numbers]`. `lo`, `hi`, `short`, `by` (`start` or `days`), `what` (`mean` or `total`), `least`, `a`, `b`.
- Answer: `{"k", "r", "windows": [[figure, reason, n, days], ...]}`. `days` is the C of the rule's answer.

**`evapotranspiration of a day`** (34)
- `time`, `pixel` (`[B1, ..., B7, T]`), `position`, `block`, `cells` (`degree` or `quarter`), `parts` (`code` or `alike`).
- `weather`: `[time, quantities]`, 17 lists with the numbers of the block.
- `area`: an outline. `zones`: `[number, outline]`. `forests`: `[number of the zone, trees]`. `short`, `a`, `b`.
- An outline is a list of parts, a part a list of rings, the first the outer one and the others holes, and a ring a list of `[x, y]` in 10^-15 of a degree. The last corner is joined to the first.
- A tree is a list of nodes, a leaf `[number]` and a split `[feature, limit, first, second]`, or one string with the lines of its text.
- Answer: `{"figure", "reason", "zone"}`.

**`evapotranspiration of a month`** (35)
- `windows`. `scenes`: `[time, pixel, position]`. `block`, `cells`, `parts`, `weather`, `trees`, `short`, `a`, `b`.
- Answer: `{"windows": [[figure, reason, scenes, scenes with a value], ...]}`.

A question that is refused has the answer `{"refused": NAME}` and nothing else.

## The words

Twelve places that could be read in two ways are settled in the rule. One is left:

- **Cells of a scene outside every window** (35). The rule does not say whether *Cells* is asked for the position of such a scene. Here it is asked for all scenes, as *Position* is.

## When a figure of `pet of a month` may stay open

This program takes bounds of the column far closer than 10^-30 and gives reason 5 only when these do not decide. A program with bounds 10^-30 apart may leave more open. `may_be_undecided(question)` gives for each window whether the rule allows reason 5 there: a whole number within 10^-30 of the column, or another figure at a column within 10^-30. It is for questions that are not refused. So compare the answers, and where another program gives `M`, 5, ask this function.

Three kinds of questions belong to it:

- `flat pet`: sums that do not depend on the column. All are decided, also the ties.
- `open pet`: in 563 of 2,000 with seed 1 two images with a missing cell each add up to an exact tie, though each has a root in it, as with 8√2 - 11 and 12 - 8√2 at latitude 45. No bounds decide this. In 593 the column is within 10^-30 of a whole number. 844 are close and decided.
- `pet`: columns on both sides of a whole number, some nearer than 10^-18, all decided.

## Two ways

| | `image_places.py` | `made_up.py` |
|---|---|---|
| the cosine | whole-number bounds of a series | decimals with many digits |
| the calendar | the lengths of the months | `datetime` |
| 16 cells | the mean of each group, then the weights | one sum over all numbers, each with the share of its group |
| the line | one sum with four weights | along x and then along y; with a missing cell a sum too |
| a tree | from node 0 down | from each leaf back to node 0 |
| two sides | on which side of each the ends of the other lie | whether 0 lies in the hull of the four differences of their ends |
| the zone | a sweep over the rectangles around the sides | each side with each side |
| the zone, again | | for the shapes made by hand, what they were made for |

Both programs have one author, so a wrong reading of the words would be in both.

## What the made-up questions reach

A *slip* is a fault that changes the answer of a question. `made_up.py` works out each answer by the rule and once with each slip, so a question counts only when the slip shows. A *place* is where the pixel lies or what the block has. Each slip, place and refusal is reached by at least 20 of the 2,000 questions of its kind, for the seeds 1 to 10. With seed 1:

| Place | `pet` | `day` | `month` |
|---|---|---|---|
| `point`, `grid` | 806, 1,194 | 754, 1,246 | 918, 1,108 |
| west of, on, east of the meridian | 494, 198, 1,308 | 481, 190, 1,329 | 401, 136, 1,199 |
| south of, on, north of the equator | 414, 369, 1,217 | 436, 305, 1,259 | 393, 243, 1,154 |
| latitude 60, -60 | 171, 85 | 146, 77 | 108, 47 |
| longitude 180 or -180 | 91 | 102 | 72 |
| a column, a row that is a whole number | 275, 268 | 317, 377 | 274, 314 |
| the centre of a cell | none is reached | 121 | 110 |
| a column less than 10^-9 above, below a whole number | 208, 202 | 209, 196 | 166, 162 |
| the same with 10^-18 | 72, 69 | | |
| a needed cell outside the grid | 78 | 217 | 165 |
| a block that just holds the needed cells | 742 | 688 | 602 |
| a block without the cells of weight 0 | 222 | 365 | 293 |
| a block without the lower left, lower right, upper left, upper right cell | 60, 65, 81, 87 | 49, 50, 75, 77 | 47, 54, 86, 83 |
| one cell alone is missing in an image, in the same order | 265, 296, 300, 306 | 247, 214, 332, 274 | 424, 356, 521, 425 |
| a group with 1, 2, 3, 4 numbers in a cell at the coast | | 764, 717, 672, 551 | 627, 604, 581, 516 |
| a cell with one group, with one of its 16 numbers | | 598, 581 | 558, 548 |
| many images, at most a quarter known | 82 (20 or more) | 46 (10 or more) | |
| scenes with different places | | | 564 |

A question of `month` counts once for each place that one of its scenes has.

**`zone`**, seed 1, 2,000 questions with one area and mostly one to three zones:

| Place | Questions |
|---|---|
| one corner in common; a corner of the zone, of the area on a side; a part of a side, a whole side in common | 149; 136, 39; 41, 33 |
| in a hole; with a side in common; with an island that touches; with an island beside | 37, 42, 34, 42 |
| the zone inside, around, with or without a part beside, the same outline; sides cross and no corner is inside | 169, 192, 42; 49 |
| lines: through, inside, ending on a side, along a side, beside | 34, 43, 41, 36, 49 |
| a gap of 10^-15 of a degree beside a side, at a corner; an overlap of as much | 78, 87; 74 |
| only in the rectangle around; a corner on a slant, one unit beside it, one unit over it | 173; 184, 168, 170 |
| an area, a zone of many parts, only the last touches | 297, 408 |
| two zones touch, the smaller, the larger number first in the list | 398, 358 |
| the first zone does not touch and a later one does; none touches; no zone | 259, 409, 40 |
| corners made up at random, whose sides may cross | 522 |

**Slips.** `pet` has 49, `day` 60, `month` 58 and `zone` 17. Some with seed 1: 192 for 191 in `day` 74, 256 for 255 50, 63 for 64 68, 127 for 128 82, `parts` the other way 117, the mean over the images before the groups 75, 12 h before is too early 293, 12 h after is in time 138; the smallest number for the first zone 374, a corner in common does not count 57; in `pet` a cosine of 64 bits 137, the place in billionths 242.

**Refusals.** Each kind of fault stands alone in at least 20 questions of a kind `refused ...`. In `two faults of ...` a fault of each name stands beside one of each other name, each two names in at least 20 questions.

**Large ones.** 1,000,000 corners with one touch and with none, 1,000,001 corners (*Size*), 100 images with 100 zones, 20 forests and 1,000 trees, 400 scenes with 5,000 images, 5,001 images (*Size*), 1,000 images of MODIS with 1,000 windows, and a block of 400 by 400.

## Planted faults

`planted.py` puts 200 faults into the text of `image_places.py`, one at a time, among them each two neighbouring refusals exchanged. 197 are found with seed 1, by at least 20 of the 2,000 questions of one kind or by one of `large`. The other three:

- The two bounds of the cosine in the other order, and fewer digits for the closest bounds, change no answer.
- A figure taken at the lower bound alone is found by 6 of `open pet`: it shows only at a tie that no bounds decide.

## Not tested

- The centre of a cell of MODIS away from the equator, the meridian and 60 degrees: no fraction reaches it.
- Outlines of real zones and tehsils. The largest here are made by a formula.
- More than 30 weather images in a question of `day`, or 4 scenes in one of `month`, but for `large`, and trees deeper than 3 questions.
- Whether the rule says what CoRE Stack or Earth Engine does.
