# One pixel over the dates of its images

The rules [rule_1.md](../../experiments/coverage/images/rule_1.md) (windows, figures, classes, months, the value of one image, and in section 6b these put together) and [rule_2.md](../../experiments/coverage/images/rule_2.md) (gaps) in Vox, as one program from the bytes of a file to the bytes given out. The [boundary](../../experiments/coverage/images/boundary.md) says where they stand: the images are the input, and whether they are right is not asked.

```
native/images/build.sh                 # proves everything, links the runner and tests it: about 2.5 minutes
python3 -I -B native/images/breaks.py  # deliberate mistakes, two at a time; needs build.sh first
```

Nothing is fetched. All numbers are whole numbers of any size (Bigint), so no sum leaves a range, and nothing is a floating point number.

## Input and output

`native/build/images/images IN OUT` writes one line for each line of IN. A line is one question. Words stand between blanks, tabs or returns. A number is a minus or none and then digits; `M` is the capital letter alone and says missing. It is a mark in the types too, so -1 or -10^12 are numbers like others.

| Question | Words | Answer |
|---|---|---|
| windows | `1 0 from to 0 0 0 zone` one, `1 1 y m n 0 0 zone` months, `1 2 y 0 0 0 0 zone` year, `1 3 A B S L end zone` steps; `end` 0 cut, 1 whole, 2 fit | `0 k`, then from and to of each |
| images of a window | `2 from to zone n`, n times `t v` | `0 k`, then t and v of each, in the order of the line |
| figure | `3 what p how limit why no_image no_value none_kept a b n`, n values | `0 figure reason images known kept` |
| class | `4 from to zone tie n`, n times `t class` | `0 class reason votes known leaders` |
| month | `5 0 from to by what least a b n` or `5 1 y m by what least a b n`, n times `d v s` | `0 figure reason n C` |
| difference | `6 both p q` | `0 value` |
| speed | `7 u v` | `0 value` |
| valid | `8 lo hi v` | `0 value` |
| gaps | `9 0 before after marked least a b n` or `9 1 reach single marked least a b n`, n times `day value mark` | `0`, then for each date value, way or reason, number |
| figures from images | `10`, windows as `way p q r s end zone`, `step c d`, `what p how limit`, `from to what p how limit` of the other window, `no_image no_value none_kept a b n`, n times `t v w` | `0 k`, from and to of each window; with `other` the five numbers of the other window; then for each window the five of a figure |
| months from images | `11`, windows as `way p q r s end`, `step lo hi by what least a b`, `a b` of the cell, `m n`, n times `d s`, then m times a weight and n numbers | `0 k`, from and to of each window; then for each window figure of the cell, reason, known pixels, K, and for each pixel `figure reason n C` |

In the last two, `step` is 0 nothing, 1 difference with `c` = `both`, 2 speed, 3 valid from `c` to `d`; months have 0 and 1, where 1 is valid from `lo` to `hi`. `how` is 0 no limit, 1 `limit2`, 2 the figure of the other window; `how` of the other window itself is 0 or 1. What is not used is 0, and `w`, the second number of an image that has one only, is `M`. Months have no `zone`, as the rule sets it to 0.

`what` of a figure is 0 sum, 1 count, 2 mean, 3 largest, 4 percentile. `how` is 0 for no limit (then `0 0` follows), 1 for `limit2` (then why is 0), 2 for the answer of another question: its number or M, and its reason. `no_image`, `no_value`, `none_kept` and `both` are 0 none, 1 zero. `tie` is 0 low, 1 late, 2 none. `by` is 0 start, 1 days, and `what` of a month 0 total, 1 mean. `single` is 0 copy, 1 none. Without marks `marked`, `least` and all marks are 0.

**Refusals** are one number alone, the first that holds in the order of the words: 2 no question, 11 *Window*, 12 *Zone*, 13 *Size*, 14 *Time*, 15 *Value*, 16 *Percent*, 17 *Scale*, 18 *Class*, 19 *Image*, 20 *Least*, 21 *Date*, 22 *Mark*, 23 *Reach*, 31 *Weight*.

Example 7 of the rule, the median, is `3 4 50 0 0 0 0 0 0 2 1 5 4 M 1 10 2` and gives `0 6 0 5 4 4`. Example 44, a cell of two pixels, is `11 0 0 31 0 0 0 0 0 0 0 0 1 1 10 1 10 2 1 0 8 1 4 1 5` and gives `0 1 0 31 0 0 2 2 0 0 1 8 1 0 1 8`.

## The calculations

Each is one question, or one for each figure of the same images. All but those of 37, 84 and 229 go from the stored numbers of the images to the figures, so there nothing has to carry a number from one answer into another question. 37, 84 and 229 are the filling of a series alone. The series is an input, and the entries that make it are others, so its numbers have to be carried over, with their unit and with `M` for missing.

The stored numbers of 85, 162, 166, 167 and 170 are decimals, and the questions take whole numbers. Bringing them to whole numbers of a unit is outside. It can move a value across a limit: 1.04 mm of rain is above 1 mm, and in tenths of a millimetre it is 10, which is not above 10. A finer unit makes such cases rarer, and only one in which all stored numbers are whole rules them out.

| No. | Question | Answered | What is outside |
|---|---|---|---|
| 8 | class | in full | |
| 35 | figures: `nothing`, `mean` | in part | NDVI or ET is an input: how it is made from the bands or by the random forest is not here |
| 36 | months: `valid` 0 to 32,700, `start`, `mean`, one pixel | in part | the code brings each image to pixels of 30 m, by a straight line between four centres, before the mean over the images. Here the pixel is one of the image |
| 37, 84, 229 | gaps | the filling, in full | the series, which other entries make |
| 81 | figures: `nothing`, `percentile` 50 | in part | the bands are brought to one sensor before, by section 5 of [rule_5.md](../../experiments/coverage/images/rule_5.md) |
| 85 | figures: `nothing`, `mean`, once for each band | in full | decimals to whole numbers |
| 162 | figures: `nothing`, `sum` | in full | decimals to whole numbers |
| 163 | months: `nothing`, `start`, `total`, with the pixels of a cell | in full, from the pixels of the cell with their weights | which pixels lie in a cell of the rain, and with which weight, is an input |
| 166 | figures: `nothing`, `percentile` 95 above 1 mm | in full | decimals to whole numbers |
| 167 | figures: `year`, `sum`, `count` and `mean` with `other` from 1 July 2000 to 1 July 2025, `percentile` 95 above 1 mm; `largest` in a question without `other` | in full | decimals to whole numbers |
| 168 | figures: `nothing`, `year`, `sum`, `count` and `mean` above 300; `largest` in a question without a limit | in full | |
| 170 | figures: `speed`, `year`, `count` and `mean` above 10 m/s; `largest` in a question without a limit | in full | decimals to whole numbers |
| 227 | figures: `difference`, `percentile` 50 | in part | as 81 |

The program prints `done` and ends with 0, also when questions were refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, the stack is full or anything else fails. A signal ends it as the system does, and so does a want of memory. OUT is opened when all its lines are there. After a full disk it can be there in part. IN and OUT can be one file, and then a failure to write loses the input.

## Files

| | |
|---|---|
| `window_spec`, `figure_spec`, `class_spec`, `month_spec`, `value_spec`, `gap_spec`, `figures_spec`, `months_spec`, `question_spec` | the definition. Most of it is also the code |
| `sorting`, `index` | the values of a percentile in order by merging |
| `common_plain`, `window_plain`, `figure_plain`, `class_plain`, `month_plain`, `value_plain`, `gap_plain`, `figures_plain`, `months_plain`, `rule_plain` | the second statement, about the words of a line and the values of its answer |
| the `_laws` files | that both say the same, and that the second allows one answer. `heart_laws` and `meaning_laws` have the laws below. `figures_laws` is about question 10, `months_laws` and `together_laws` about 11 |
| [build.sh](build.sh) | the checks, and the contract, the text of each word and the inputs that meet each condition written out once more |
| `model.py`, `examples.py`, `effects.py`, `runner_test.py`, `marks.py`, `breaks.py`, `against_reference.py` | tests, and what looks at the proofs |
| [run.ml](run.ml) | opens files and writes, not proved |

## Proved

**One contract**, `contract` in build.sh, for every input, accepted or refused, without a condition on it. The lines that the program gives are those of the definition, and each is right by the second statement for the line of the input in its place. All proved code is total: it ends and raises nothing, as long as there is memory and stack.

**The second statement** uses no function of the definition, and of its types only that of a word. `line_right` in `whole_laws` says it for characters, with the words of native/watershed_texts for how a line is cut.

| | Definition | Second statement |
|---|---|---|
| rounding | a division | an inequality on both sides, in which a half goes up |
| month | a formula for the first day of a year, and a table | from month to month since January 1970 |
| image in a window | its time against two bounds | its local day is a day of the window |
| steps | one window after the other | window i begins at A + iS, and there are as many as fit |
| percentile | the values in order, and one or two places | a value with fewer than j smaller ones, and no more larger ones than come behind j |
| class | votes of all classes from 0 to 255 | only images: no other has more votes; no leader is lower, or voted later |
| days of an image | the larger and smaller of the ends | one day after the other |
| total of a month | in parts of 840 | a fraction over the product of the spans |
| speed | halving steps | r² reaches u² + v², and (r - 1)² does not |
| neighbours of a gap | the latest before and the earliest after, within reach | a known date with no known date between, and then its distance |
| figure of a window, from images | the question about a figure is put together and its answer handed on | the same second statement holds for the line with the values of the images whose local day is in the window |
| windows with too many images | each window of the list | from month to month and step to step, with no list |
| mean of a cell | sums over one number stay over it | a fraction over the product of all |
| line | v1 + (v2 - v1)(t - t1) / (t2 - t1) | each value weighs the days to the other |

**One answer only** (`no_other`, `no_other_values`): two answers that are right by the second statement for one input are equal, refusals included.

**Laws**, each written out in build.sh with its limits:

| Law | Limits |
|---|---|
| The order of the images changes no figure and no class, refusals included: whole lines are compared | for each list of places at which two neighbours change. That every order is reached in this way is not proved. The answer to "images of a window" and the months are not in it: there the order shows, or is asked for |
| An image outside the window changes nothing | for class and images of a window: whole lines, when the image is itself within the ranges and the list has room for it. For a month: the four sums behind the answer |
| Two windows side by side hold as many images as one over both | |
| Mean, largest and percentile lie between the least and the largest value, before and after scale and rounding | at least one value |
| Sum = mean · count | for the exact fractions, before rounding. Rounded answers need not |
| Days above a limit ≤ days with a value ≤ images, and a higher limit keeps no more | |
| The days C of a month are at most those of the window | with `days`, images in order and without overlap |
| A known value stays, with way 0 | at the scale 1 / 1 unchanged, else with the scale |
| A value filled by a line lies between its two neighbours, and each filled value between the least and the largest known one | before and after scale and rounding |
| The speed is above a whole limit exactly when the true speed is; a difference is from -10^6 to 10^6 | u and v in their ranges |
| *Put together.* The answer to "figures from images" is that of the questions "windows", "difference", "speed" or "valid", "images of a window" and "figure", asked one after the other. "Months from images" is "windows" and "month" in the same way | for each line that is not refused. The four values of the cell are not in it, as no other question has them |
| The order of the images changes no answer of "figures from images", refusals included | two lines with the same words but for the order of the images; as above for the orders |
| A cell with one pixel, and with the scale of the pixel, has the figure of the pixel, whatever the weight | `least` and `b` at least 1 |

These laws speak of the definition by its names. The contract and the second statement hold what those names mean.

## Tested, and not proved

`run.ml`, by `runner_test.py`: exact bytes, names, pipes, a full disk, a full stack, closed outputs, more than 100,000,000 characters in and out, and lists as long as the rule allows. `examples.py` has all worked examples of both rules but 27 of rule 1, which repeats two others, and examples at both ends of the ranges, for two reasons at once and for lines that are no question: 1,605 in all. In 40,470 more each refusal is tried with each choice of the other arguments, and 60,000 questions are made by chance. The answers to those made by chance come from `model.py`, and so do 4,205 of the 40,470 and 339 of the 383 of the group `from images`; the others are written out in `examples.py`. Each end of each range in questions 1 to 11 has an example with a written answer, accepted at the end and refused beyond it. `model.py` is a program in Python by the same author, so a wrong reading of the words can be in both. [against_reference.py](against_reference.py) asks 2,000 questions of each of the twelve kinds for one seed, and compares with [reference/images](../../reference/images/README.md), which another author wrote from the words alone: for the seeds 1, 4 and 5 none of 72,000 answers differs. build.sh runs it with 50 of each kind. `effects.py` changes each word of 28 questions alone, and looks that it has an effect where it should. `breaks.py` plants mistakes; the last run is below.

Trusted: Vox and Z3, the array library of Vox and the steps of native/zones that `trusted.py` allows, OCaml and its runtime, Bigint. build.sh has a checksum for compiler, solver, the shared files, `run.ml` and the tests.

**The mistakes** of `breaks.py`: 114 in the definition, 8 in the sorting and in `index`, and 48 that make the second statement say less each fail a proof. 27 are planted alike in the definition, the second statement and, where needed, the laws, 8 of them limits that are moved for one choice of the other arguments only: for these the equations in build.sh and `examples.py` each find it. 9 in `run.ml` are found by `runner_test.py`, 32 attacks on build.sh are refused, and 4 other ways to write the same are accepted. The last run was made kind by kind and not in one piece.

**Size of the proofs.** No obligation takes more than 800,000 units of the solver, and all but one stay below 400,000. In the files of section 6b none takes more than 340,000. One group of ten in `figure_laws` reaches the limit of 1,000,000 when Vox asks them together. Vox then asks each alone, and they take less than 20,000 each.

## Speed

200,000 questions with 60 images each, a fifth of them missing, on an Apple M-series machine that others used too, from file to file and in one process:

| | |
|---|---|
| sum | 3 s |
| median | 7 s |
| month by days | 8 s |
| images of a window | 11 s |
| gaps, mean and line | 16 s and 17 s |
| class, `late` | 27 s |

The peak was about 600 MB. The questions of section 6b, on the same machine under a load of about 8 for 12 cores, with a peak of about 370 MB:

| | |
|---|---|
| 100,000 times the median of a difference in 23 windows, 60 images | 41 s |
| 2,000 times the days of a year above a percentile of ten years, 3,650 images | 15 s |
| 20,000 times a month of a cell, 100 pixels with 4 images | 8 s |
| 100,000 times 12 months of one pixel, 46 images | 21 s |

The whole input and output are held in memory. A figure takes time in line with n log n, a class with 256 n, gaps with the square of the number of dates, and the questions of section 6b with the number of windows times that of the images.

## Reused, and what did not fit

Unchanged, each with a checksum in build.sh: from [native/watershed_texts](../watershed_texts/README.md) the characters, lines, words and numbers (`word_spec`, `text_spec`, `scan`, `writing`, `program`, `text_laws`, `whole_laws`, `same_laws`), the rounding (`cell_spec`) and the words of an answer (`plain`, `place_laws`); from native/zones the three files under them. `marks.py` and `run.ml` are copies, the second with another name in its message.

| Not used | Why |
|---|---|
| characters of native/village_texts | there a missing value is the number -10^12, and here no number may stand for it |
| most frequent class of native/grids and native/land_cover_years | years or places and no times, so no `late`; other ranges of classes, in machine numbers |
| filling of native/water_use | 14 fixed places with a number for missing; no days, reach, marks or line |
| means and sums of native/library and native/village_records | arrays of machine numbers with a sign for missing; no limit, no reasons |

## How unclear words were read

1. *Images of a window* (rule 1, section 2): the order of the answer is not said. It is that of the line. The values have no range there, so any number is taken.
2. *Figure above another* (section 3): the reason beside a number "is not looked at", but the question has to be one of this rule. So 0 to 3 are taken beside a number, 1 to 3 beside `M`, and all else is no question.
3. *`p`* is "not looked at for other figures". It still has to be a number, of any size.
4. *Size and Window of `months`* (section 2): with n below 1 no window ends too late, so the refusal is *Size*, unless y or m is wrong.
5. *Arguments of the other way* are "not given". In a line their places are 0, and another number there makes no question.
6. *A window and then a figure* (section 3) has no order of refusals in the words, so question 3 has values and not times. Section 6b has an order, and question 10 follows it.
7. *Marks beside no marks* (rule 2): "without marks there is no `least`". A line without marks has zeros in these places, and another number makes no question.
8. *The number of images of a month* in examples 20 is not in the rule. April 2023 has 4 with `days`, and April 2024 has 5.
9. *No window at all* (section 6b): `fit` can give none. Then the answer is `0 0`, with the five numbers of the other window behind it when there is one.
10. *One stored number* (section 6b): with `nothing` and `valid` an image has one number. In a line its second place is `M`, and a number there makes no question.
11. *K* of a pixel without a figure: it is not in K and not among the known pixels, and it has no least share. Reasons 2 and 3 of a pixel do not show in the reason of the cell, which is 1 only when no pixel is known.
