# Labels of one pixel for one year

The rule [rule_4.md](../../experiments/coverage/images/rule_4.md) in Vox: votes, steps and the nearest centre, and with them the water and the trees of a year. One program, from the bytes of a file to the bytes given out. For six entries one question takes the images themselves, so the figures of [rule_1.md](../../experiments/coverage/images/rule_1.md) and the label are under one contract.

```
native/image_labels/build.sh                 # proves everything, links the runner and tests it
python3 -I -B native/image_labels/breaks.py  # deliberate mistakes, two at a time; needs build.sh first
```

Nothing is fetched. All numbers are whole numbers of any size (Bigint), and nothing is a floating point number or rounded but the two indices, to a millionth.

## Which entries

| Entry | Answered | Question |
|---|---|---|
| 88 built-up, 89 barren, 90 shrubs | in full from 2017 on, from the images to the label. For 90 the label of the land cover is `start`, a finished layer | 7 |
| 91, 92 water | in full from 2017 on, from the images of three satellites. For 91 no scene is given: with scenes step 4 can change its label | 8 |
| 171 trees by vote | in full from the images of Dynamic World and the classes of the two other products, for every year from 2004 on. The products are finished layers, and their classes on the grid of 30 m, on which the code reads all three, are an input, like the pixels of a cell and their weights in entry 163 | 9 |
| 87 crops and trees | in part. The indices come from the images and the steps are done, but the slope and the label of the classifier are given, and how they are made is not proved here | 7 |
| 93 kind of crop | in part: the nearest centre. The 23 values of NDVI are images of 16 days with their gaps filled, by rule_1.md and rule_2.md, and each image has its NDVI from its bands, by [rule_5.md](../../experiments/coverage/images/rule_5.md). native/images has the first two and native/image_values the third, and a script would have to carry the numbers from there | 4 |

The caller gives the images of the area, each with its numbers at the pixel. For Sentinel-2 these are the share of clouds of the whole image, `QA60` and the bands, and the program does the choice: an image counts when its share is below `cloud`, which is 10,000,000 in the code, and its pixel is clear when neither bit 10 (clouds) nor bit 11 (cirrus) of `QA60` is set. For an image without a share, or a pixel without `QA60`, no index is made. In 91 and 92 only the wet index takes images of Sentinel-2.

The share is rounded down to millionths of a percent, and `vv` down to millionths of a dB. Then an image is below the limit exactly when its stored number is. Rounded to the nearest, a value a little below -16 dB would become -16 dB, which is no water.

87 to 92 for a year before 2017 are entry 95, which is proved in [native/land_cover_years](../land_cover_years/README.md). Version 2 of the maps, and only that one, uses the images from July 2017 there. 93 and 171 take those of the year itself.

**171 has settings that depend on the year.** `from_world` is 2000 and the needs are 1, k and 2, with k = 1 before 2015 and 2 from then on. The code adds the vote of Dynamic World in every year, and from 2015 on it only asks for more votes. This matters for 2014 alone: that year ends on 30 June 2015, and Dynamic World begins on 27 June 2015. It has no image of India before 15 August 2015 ([june_2015.py](../../experiments/coverage/images/runs/4/june_2015.py)), so no pixel there changes. `line_171` in build.sh has the settings as a function of the year.

## Input and output

`native/build/image_labels/image_labels IN OUT` writes one line for each line of IN. A line is one question. Words stand between blanks, tabs or returns. A number is a minus or none and then digits; `M` is the capital letter alone and says missing. It is a mark in the types too, and no number stands for it.

| Question | Words | Answer |
|---|---|---|
| vote from a figure | `1 v n`, n times `from to` | `0 vote` |
| votes counted | `2 gap n k`, n votes, k needs | `0 answer reason yes no missing need` |
| steps | `3 start n m`, n figures, m steps | `0 label last`, then state and distance of each step |
| nearest centre | `4 n m j least`, the series of n, the j classes of `leave`, m times a class and n values | `0 class reason place D class D k`, the second class and D are those of the next |
| water from votes | `5 gap dry index`, 12 votes from July on | `0 kharif rabi zaid`, then as for steps |
| trees from classes | `6 y glc0 glc1 sat last from_world from_sat a b c bands gap world` | `0 glc world sat`, then as for votes counted |
| label from images | `7 y zone cloud n m s i start`, n figures, m steps, s times `t c q b3 b4 b8`, i times `t class` | `0 usual wet green`, then as for steps |
| water from images | `8 gap dry y zone cloud r s i`, r times `t vv`, s times `t c q b3 b4 b8`, i times `t class` | `0`, 12 votes, the wet index, then as for water from votes |
| trees from images | `9 y glc0 glc1 sat last from_world from_sat a b c bands gap zone i`, i times `t class` | `0 world`, then as for trees from classes |

A step is `k`, its k labels, and `figure test limit to gap`. `test` is 0 below, 1 most, 2 above, 3 least, 4 equal, and its `gap` 0 stay, 1 drop. `gap` and `bands` of votes are 0 no, 1 skip, 2 sure, 3 all. `dry` is 0 stay, 1 drop. A product that is out is written 2. In question 7 the figures of the steps are 1 the most frequent class, 2 the wet index, 3 green, and from 4 on those that are given. A time is in milliseconds since 1970, `zone` in minutes, `vv` in millionths of a dB, and a band a whole number. `cloud` and the share `c` are in millionths of a percent, from 0 to 100,000,000, and `q` is `QA60`, from 0 to 65,535. Both `c` and `q` can be `M`.

**Refusals** are one number alone, the first that holds: 2 no question, 12 *Zone*, 13 *Size*, 14 *Time*, 15 *Value*, 18 *Class*, 20 *Least*, 24 *Range*, 25 *Need*, 26 *Vote*, 27 *Label*, 28 *Figure*, 29 *Step*, 30 *Year*. Questions 1 to 6 have the order of their section. Questions 7 and 9 have that order first, and then, as 8, that of the images: *Year*, *Zone*, *Size*, *Time*, *Value*, *Class*.

The steps of the code for 88 are `1 0 1 4 6 1 1`, `1 1 2 2 250000 0 0` and `1 1 3 2 500000 0 0`, so `7 2022 0 10000000 0 3 0 1 0 1 0 1 4 6 1 1 1 1 2 2 250000 0 0 1 1 3 2 500000 0 0 1661990400000 6` asks for a pixel with one image of class 6 on 1 September 2022. The answer is `0 6 M M 1 1 2 0 3 M 3 M`: built-up, by step 1, and neither limit was checked.

A line with images of Sentinel-2 without clouds has `0 0` behind each time.

The program prints `done` and ends with 0, also when questions were refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, the stack is full or anything else fails. A signal ends it as the system does, and so does a want of memory. OUT is opened when all its lines are there. After a full disk it can be there in part. IN and OUT can be one file, and then a failure to write loses the input.

## Files

| | |
|---|---|
| `row_spec`, `vote_spec`, `step_spec`, `centre_spec`, `water_spec`, `tree_spec`, `image_spec`, `year_spec`, `question_spec`, `index` | the definition, which is also the code |
| the `_plain` files | the second statement, about the words of a line and the values of its answer |
| the `_laws` files | that both say the same, and that the second allows one answer. `heart_laws` has the laws below |
| [build.sh](build.sh) | the checks, and the contract, the laws, the text of each word and inputs that meet each condition, written out once more |
| `model.py`, `examples.py`, `effects.py`, `runner_test.py`, `marks.py`, `breaks.py` | tests, and what looks at the proofs |
| [run.ml](run.ml) | opens files and writes, not proved |

## Proved

**One contract**, `contract` in build.sh, for every input, accepted or refused, without a condition on it. The lines that the program gives are those of the definition, and each is right by the second statement for the line of the input in its place. All proved code is total: it ends and raises nothing, as long as there is memory and stack.

**The second statement** uses no function of the definition, and of its types only that of a word. `line_right` in `whole_laws` says it for characters.

| | Definition | Second statement |
|---|---|---|
| votes | three sums, then the reasons in turn | how many are like 1, like 0 and gone, and why the question is open |
| a step | the first state that holds, from a list | the state, the distance and the label that are right, one after the other by places |
| nearest centre | the least of a list, from its end | no centre in use is nearer, and none in front is as near. For the next the same without the class of the answer |
| clear pixel | the whole part of `QA60`/1,024 is a multiple of 4 | when 4,096 is taken away as often as it goes, less than 1,024 is left |
| largest index | each index rounded, and the largest | an image that has it, and an inequality for all others |
| radar | the most frequent of the votes of the images | more than half of the values are below -16 dB |
| Dynamic World, water | the most frequent class is 0 | no class has more votes than 0 |
| months | days since 1970 by a formula for a year, and a table | from month to month since January 1970 |

**One answer only** (`no_other`, `no_other_values`): two answers that are right by the second statement for one input are equal, refusals included.

**Laws**, each written out in build.sh with its limits:

| Law | Limits |
|---|---|
| The order of the votes changes nothing, refusals included: whole lines are compared. The answer depends on the numbers of yes, no and missing only | for each list of places at which two neighbours change. That every order is reached in this way is not proved |
| One more yes never takes a label away | a no that becomes a yes: always. A missing vote that does: with `no`, `sure` and `all` always, and with `skip` when no need is more than one above the need before it, as in the code. Without that it is false: with the needs 1 and 3, `1 M` is a yes and `1 1` is a no (`more_yes_can_lose`) |
| With `sure` there is an answer exactly when all missing votes as yes and all as no give the same one | at least one vote |
| A season says yes exactly when enough of its months do, for each `gap` | so with `skip` and two unknown months of kharif it never does |
| The steps b behind the steps a find the label that those left. Each step is done once | |
| A missing figure never makes a step act and gives no distance. A step that is not for the label changes nothing | |
| No centre in use is nearer than the one that is found, and one that is as near stands behind it. When none is found, none is in use | the next is found by the same function with one class more left out |
| The numbers of a centre on dates without one in the series are never looked at | |
| D is from 0 to 4 · 10^12 for each date in use | series and centre within 10^6 |
| Ties: as many values below -16 dB as others are no water; no class with more votes than water is water | at least one value, or image with a class |
| An image counts exactly when its share of clouds is there and below `cloud`, and `QA60` is there with bit 10 and bit 11 both 0, where bit k is the rest of the whole part of `QA60`/2^k by 2 | |
| The largest index is the same when the images that do not count are taken out of the list | |
| The largest index is the figure `largest` of rule_1.md, as native/images defines it. The most frequent class is that of native/images itself | |
| 88 and 89, for each line with their steps: the label in one sentence from the three figures in front of it | start 0 |
| 90, for each line with its step: 8 is 12 where the most frequent class is 5, and any other label stays | the label of the land cover is given, and `M` stays `M` |
| 91 and 92, for each line of question 8: the last season with water, 0 when there is none or the wet index is below 0.15, and `M` when kharif is not known and `dry` is drop | |
| 92 with the choices of the code, skip and drop: the label from the votes of the months in front of it. Two of March to June give 4, else two of November to February 3, else three of July to October 2, else 0. An index below 0.15 gives 0, and four missing months of the radar `M` | for each line, with scenes or without |
| 91 is the same without the index | lines with no scene |
| 171 with the years, needs, `bands` and `gap` of the code: from the classes of the two finished products and the most frequent class of Dynamic World, one yes is enough before 2015, and two are needed from then on. Dynamic World can say it in every year, 2014 included. GLC says yes when a class is from 51 to 92 and neither is missing; in 2022 it has one class, and later none | for each line |
| 87, for a given slope: a crop on a steep slope is a tree, and then the limit of trees is asked | for the steps, and not for a whole line |

For 90, 91, 92 and 171 build.sh has the words of the line, the steps and the arguments written out as numbers. A line that is refused has no label, and the laws say so. They speak of the definition by its names. The contract and the second statement hold what those names mean.

## Tested, and not proved

`run.ml`, by `runner_test.py`: exact bytes, names, pipes, a full disk, a full stack, closed outputs, more than 100,000,000 characters in and out, files of 450,000,000 and of a little more than 2^31 characters, of which all but the last line are zero bytes, and lists as long as the rule allows. Each run has a limit of time. `examples.py` has the worked examples of rule_4.md, the entries from images, 99 for sentences that the others do not hold, examples at both ends of the ranges, for two reasons at once and for lines that are no question; 53,779 questions that try each refusal with each choice of the other arguments, and the limits themselves in the same way; and 60,000 questions made by chance, against `model.py`. That is a program in Python by the same author, so a wrong reading of the words can be in both. `against_reference.py SEED COUNT` compares all nine questions with [the second program](../../reference/image_labels/README.md), which another author wrote from the words of the rule alone: 3,000 questions of each of nine kinds with the seeds 1, 4 and 5, and none of the 81,000 differs. These counts are of the second program before it had the clouds. Of 63 mistakes put into a copy of the second program 62 give another answer and one crashes the copy; two harmless changes give no difference. These mistakes are in questions 1 to 6. Of 40 in the part from images 25 give another answer and 12 crash the copy. The other three are two that change no answer, and a limit that only the longest lists reach. For those the 32 long lists of the second program give no difference. `effects.py` changes each word of 13 questions alone, and looks that it has an effect where it should.

Trusted: Vox and Z3, the array library of Vox and the steps of native/zones that `trusted.py` allows, OCaml and its runtime, Bigint. build.sh has a checksum for compiler, solver, the shared files, `run.ml`, the tests and `breaks.py`; the last only says which text was run, as build.sh does not run it. build.sh also has a checksum for `against_reference.py`, and runs it with a small count when `reference/image_labels` is there.

`breaks.py` puts one change at a time into a copy. All 271 end as they should. Where the solver only gave up, a change does not count as found, and there was no such case:

| Change | Number | What has to happen |
|---|---|---|
| a mistake in the definition, which is also the code | 118 | a proof fails |
| a mistake where `index.ml` hands the answer on | 2 | a proof fails |
| another way to write the same | 3 | all proofs hold |
| the second statement says less | 61 | a proof fails, mostly that of one answer only |
| made alike in the definition, the second statement and the laws. Six move a limit for one choice of the other arguments only, and eight are the readings that the first review found to pass, and one is that of the second | 41 | an equation in build.sh fails, and `examples.py` finds a wrong answer |
| in `run.ml` | 9 | `runner_test.py` fails |
| in the files of the build: hidden names, assumptions, emptied tests, another compiler, weaker laws | 37 | build.sh refuses it |

The largest proof obligation of the files here takes 197,157 units of the solver. The limit is 1,000,000.

## Speed

200,000 pixels, one process, on an Apple computer with 12 cores and 24 GB, with other work beside it:

| Question | Seconds |
|---|---|
| water from votes | 1.4 |
| trees from classes | 0.8 |
| steps of 88 from figures | 1.5 |
| nearest of 37 centres with 23 dates | 88 |
| 88 from 60 images of Sentinel-2 and 60 of Dynamic World | 69 |
| 91 and 92 from 30 of Sentinel-1, 60 and 60 | 118 |
| 171 from 60 images | 31 |

The largest use of memory in these runs was 2.3 GB, with the centres.

The whole input and output are held in memory.

## Reused, and what did not fit

Unchanged, each with a checksum in build.sh. From [native/images](../images/README.md): windows, figures, the most frequent class and the difference (`window_spec`, `figure_spec`, `class_spec`, `value_spec`), and their second statement and laws (`common_`, `window_`, `class_`). From [native/watershed_texts](../watershed_texts/README.md): characters, lines, words and numbers, the rounding and the words of an answer. From native/zones the three files under them. `marks.py` and `run.ml` are copies, the second with another name in its message.

| Not used | Why |
|---|---|
| nearest centre of native/terrain | 5 or 7 shares from 0 to 10,000, no missing date, no class, no next |
| `best` of native/library | the place of the smallest number in an array of machine numbers |
| votes of native/trees | other votes, and no missing one |
| second statement of figures and of the difference in native/images | about the places of its own questions. The largest index has its own here |

## How unclear words were read

1. *Labels from images* are section 8b of rule_4.md, which was written after this program, from it. So the words are no check of it there. The second program is one: its author had the words only.
2. *Out* (section 8) has no number in the rule. It is written 2, which is no vote.
3. *The three seasons and the three votes* are "and" in the answer. Here they stand in front.
4. *"No image in the area"* (section 7) is reason 1 of rule_1.md, so no image among those that are given. The caller has to give the images of the area, with `M` where one has no class at this pixel. An image of Sentinel-2 that does not cover the pixel has `M` in its bands.
5. *A band below 0* gives no index, by section 6 of rule_1.md. The band that an index does not use is not looked at, but has to be in its range.
6. *More steps or figures than a list holds* cannot be asked: the numbers in front say how long each list is, and when the words do not fit it is no question.
