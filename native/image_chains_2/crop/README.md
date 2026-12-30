# The kind of crop from the images

Section 3 of the [rule](../../../experiments/coverage/images/rule_10.md) in Vox, entry 93. One question takes the stored numbers of the images of a year, those of MODIS, and the centres, and gives the class of the nearest centre. Nothing is rounded between the inputs and the class.

```
native/image_chains_2/build.sh                           # proves and tests this program and the two others
python3 -I native/image_chains_2/breaks.py crop          # deliberate mistakes, two at a time, after build.sh
cd native && python3 every_change.py image_chains_2/crop # each sign and number of model.py changed, against the answers by hand, about 1 min
```

**What stays an input**: which pixel of each image, and which cell of MODIS, belong to the output pixel. The centres are a stored table, as in the code. No other step of the entry is left to the caller.

**What the caller does**, and nothing here checks: the caller

- counts each date in days from 1 January 1970, so 1 July 2022 is 19,174, and each time in milliseconds from the first moment of 1 January 1970, as Earth Engine gives it;
- writes a stored number as `N e`, which is N / 2^e. A floating-point number of 32 or 64 bits is such a fraction, so this needs no rounding. For an e above 149 the caller has to round;
- takes the numbers of the output pixel from each image, and writes `M` where the image has none;
- gives the masks and the lines of each sensor, and the choices of the code or others. The rule lists those of the code: `cut`, 8 days, `median`, `fit to` 3, `pairs` 2, `mark` 3, `reach` 120, `copy`, class 12 left out, and `least` 23.

## Differences to the code

The code is `cropping_frequency.py` of CoRE Stack. Two parts of it were run against the rule: the filling of the series ([faults_6](../../../experiments/coverage/images/faults_6.md)), and the nearest centre with the series given ([faults_4](../../../experiments/coverage/images/faults_4.md)). The whole was read and not run. With the choices above this program differs from it in these points:

- **No line, or no value of MODIS**: a date without a value of its own gets -1 in the code, with the mark of its quality. With a quality below 2 this -1 stays, and takes part in the gaps and in the distance. Here the date has the mark `M` and is a gap.
- **A date without any image of MODIS** stops the code: the median of no images has no bands, and the next step names two. That is as far as it was read, and was not run. Here the date is without MODIS, way 2, and the others are answered.
- **Centres as near as each other**: the code takes what the sorting of Earth Engine leaves first. That is the first centre in lists of up to 8, and can be another one from 9 on. The code has 37 centres. Here it is always the first.
- **Numbers**: the code works with floating-point numbers, and the index has 32 bits. Here all are exact. So the class can differ where two centres are nearly as near, and a value given in the answer by one step.
- **The answer**: the code gives the class alone. The reason, the place, the distances, the next class and the figures of the dates are added here.
- **A question outside the limits of the rule**, as more than 10,000 images, is refused here. The code itself has no such limits.

## Input and output

`native/build/image_chains_2/image_chains_2_crop IN OUT`. A line is one question, with `M` for a missing number.

| Part | The words |
|---|---|
| dates | `A B S L cut`, with 1 for `cut` and 0 for `whole` |
| MODIS and the line | `before after worst fit pairs`, with 1 for `worst` and 0 for `median` |
| the index | `below zero a b`: 1 to use numbers below 0, 1 for an index of 0 when both bands are 0, and the scale of the series |
| the gaps | `mark reach none`, with 1 for `none` and 0 for `copy` |
| the centres | `least c d`: how many dates have to be in use, and the scale of the distances |
| sensors | how many, and for each: the number of masks and these, the number of lines for p and these, the number of lines for q and these, and 0, or 1 with `lo hi by`. A line is `back m c d` |
| images | how many, and for each: `time sensor`, the number of quality numbers and these, and `N e` for p and for q |
| MODIS | how many, and for each `time value quality` |
| centres | how many, and for each `class`, the number of its numbers and `N e` for each |
| left out | how many classes, and these |

`N e` is N / 2^e. Sensors, lines and images are those of [native/image_chains](../../image_chains/README.md).

The answer is `0 class reason place D next D' dates`, and for each date `value way mark gap`. `reason` is 1 with too few dates and 2 without a centre. `way` is 0 for a value of its own, 1 for one from the line, 2 without MODIS and 3 without a line. `gap` is 0 for a value that is kept, 1 between two, 2 and 3 copied from before and from behind, 4 with none in reach and 5 with one side alone and `none`. A question that is refused has its number alone:

| 2 | 11 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| no question | Dates | Size | Sensor | Time | Quality | Value | Scale | Class | Mark | Reach | Least |

Example 22 of the rule is the line

`0 32 16 16 0  8 8 1 3 2  0 0 1000000 1  3 120 0  3 1000000 1  1 0 0 0 0  2 0 1 0 3 0 1 0 2764800000 1 0 2 0 2 0  3 0 6000 0 1382400000 4500 0 2764800000 3000 1  2 8 3 1 1 1 2 1 3 9 3 1 1 3 3 0 0  0`

and its answer is `0 8 0 1 15625 9 15625 3  500000 0 10 0  250000 1 8 0  0 0 10 0`.

## How it is worked out

The steps are the finished ones of four folders. Two of them, the gaps and the nearest centre, take whole numbers. So they are asked in a unit in which all fractions are whole, and it is proved that the unit has no effect. `quick.ml` finds the same figures faster: a median by sorting, and a distance from three sums.

## Proved

**The program** (`contract` in [build.sh](../build.sh)). For every input the program gives the text of the definition, and it is right by a second statement, from the stored numbers to the figures. Two right answers are equal. All proved code is total.

The second statement asks for each date by its day, from the images on. All its numbers are fractions, and it has no unit and no list of first values. A gap is gone through date by date to the first kept value, and the class is that of the first centre than which none is nearer.

**What a reader expects**, in comparisons, sums and counts, for lists of any length. The words are in `reader.ml`, which uses no word of the second statement, and in `more_laws.ml`. Four laws are about the whole answer:

| Law | |
|---|---|
| `refused_when` | a question is refused exactly when one of the comparisons of `why_not` fails, and with the number of the first that does. Else the answer is 0 and the figures |
| `answered_are` | each question that the definition answers meets the condition of the next two |
| `figures_told` | for each date the value, the way, the mark and the gap, by its images, its images of MODIS and the line through all pairs, and nothing behind the last date. *D* and *D'* are the nearest whole numbers to the sums of the squares |
| `next_is_nearest` | the place is that of the first of the nearest centres that can be used. The next class and *D'* are those of the first of the nearest among the centres of other classes |

`figures_told` and `next_is_nearest` take these words from the second statement. A mistake inside one of them is not refused by these two laws:

- the index of an image (`own_index`), and 2^e (`power_of_2`)
- the lists of the values in a window (`values_of`, `greens`, `grades`)
- the median (`centre`), and the worst (`at_place` with `size_of`)
- the line through the pairs (`fit_of`, `height`), also as `fit_for` of a question
- the sum of the squares as one fraction (`all_top`, `all_low`)
- the centre from which *D'* is taken (`chosen_in`). `next_is_nearest` says without this word which one it is
- the nearest whole number (`is_near`)

14 more laws say what most of these words mean, and what a line gets that is no question:

| Law | |
|---|---|
| `no_question_alone` | a line in which no question is written gets 2 alone |
| `index_told`, `index_below_0`, `index_at_0` | the index x of an image with the values P and Q has x (P + Q) = P - Q. There is none with a value below 0 when `below` is 0. Where P + Q is 0 it is 0 with `zero` = 1, and else there is none |
| `band_told`, `each_mask`, `at_a_limit` | the value of a band is that of the sensor that the image names. Each mask counts. A value at a limit is let through |
| `powers_of_two` | 2^0 is 1, and the next power is twice as large, for each e |
| `median_of_two`, `none_behind` | the median of one value is this value, and of two it is half their sum. The worst is one of the list, and none stands behind it |
| `line_is_least`, `its_line`, `on_the_line` | each other line has a larger sum of squares. The pairs of a question are such pairs, and a value from the line is slope times x plus offset |
| `a_half_goes_up` | the figure for v lies above v a / b - 1/2 and not above v a / b + 1/2 |

No law of this kind says the median of three or more values, or which values stand in the list of a window but by `image_counts` and `modis_counts`. The names of the places in a line are in the format alone: with `c` and `d` exchanged there, all laws for a reader hold, and `words.ml` and the answers by hand refuse it.

The other laws are each about one part, or compare two questions:

| Law | |
|---|---|
| `values_there` | exactly when a date has a value, and which way it has |
| `class_there` | exactly when there is a class, a next class, and each reason |
| `two_alone` | the centre given and any other one, asked alone, give the same class. So none is nearer, and of those as near it is the first |
| `silent_centre` | a further centre that is left out, or without a number on a date with a value, moves the places behind it and changes nothing else |
| `silent_image`, `image_counts` | a further image without an index, or in no window, changes no figure. Any other is one value more in the list of exactly the dates in whose window it is. Which image has an index is taken from native/image_chains |
| `silent_modis`, `modis_counts` | the same for an image of MODIS, for its value and its quality |
| `any_order` | the order of the images, and of those of MODIS, has no effect |
| `scales_silent` | the two scales change the numbers given, and not the class, its place, the next class, or what is there |
| `way_there` | for any list of dates: which way a date has, by its two values, the number of pairs and whether all have the same value of MODIS. That the list is that of the question is said by `figures_told` |
| `one_number` | for any two lists: another number at one place changes the sum of the squares by the squares of this place alone. That *D* is this sum is said by `figures_told` |
| `written_is_read`, `read_is_written` | a line says a question exactly when it is the one written for it |

These laws are there against a condition that somebody adds, a cap on a list or a rare case. The laws about one part do not refuse each of these: 11 such changes, made alike in the definition, the second statement and `model.py`, pass all of them. `refused_when` and `figures_told` refuse the 11, and they are planted in `breaks.py` as `READER`. 11 more, made in the words that these two laws take over, are refused by the 14 laws above.

**The conditions are met** (`premises.ml`): there are questions that are not refused with each number of images, of MODIS images, of dates and of centres that the rule allows.

**What the words mean.** `words.ml` and `letters.ml` have an equation for each of the 493 words, and `marks.py` holds each against the text of its definition.

None of this says that the rule is right, or that both statements read it right. Three parts are said once and are shared by both: the format, which question of the other folders is asked (`series_of` and `chain_of`), and the types.

## Reused, and what is glue

No finished folder was changed. The files are taken by `order.txt`, with a checksum for each. Eleven of native/image_fits have names that files of native/image_chains or this folder have too. They are taken under a prefix, `In_fits:`, as in native/shape_chains. Lines without blanks and comments, by [count.py](../../../experiments/reuse/count.py), split by file and so rough:

| | Lines |
|---|---|
| a step that no folder had: one unit for all fractions, and the faster way (`unit_laws`, `quick`, `index`) | 142 |
| the format of a line (`crop_form`, `form_laws`) | 147 |
| glue: which number goes where, and that each step fits the next | 597 |
| laws for a reader (`reader`, `expect_laws`, `there_laws`, `more_laws`) | 609 |
| all new lines that are proved | 1,495 |
| not proved (`run.ml`) | 18 |
| taken over, without the array library of Vox | 3,966 |

## Trusted

What the [folder above](../README.md) trusts.

## Tested only

- `examples.py`: 5,463 questions. The answers are worked out by hand, but for the 3,000 made by chance, which have those of `model.py`. They have the examples 22 to 26 of the rule, 10,000 images of which the last decides, 400 dates, 400 pairs, 1,000 centres and 256 classes left out of which the last decides, one known value among as many, both ends of each range, each fault beside each of every later name, and two rare things together. 1,333 of them, `together`, have two arguments that have nothing to do with each other, and lists of each length: 1 to 100 images of one date, 1 to 100 images of MODIS, 2 to 40 pairs, and 1 to 256 classes left out.
- `model.py`: the rule once more in Python with fractions, by the same author. `every_change.py` makes 710 changes in it. The answers by hand find all but 11, and none only by its time. These 11 change nothing: two only say that a count is no larger than the line, four are other ways to write the same sum, and five are a comparison or a case that cannot come up.
- `effects.py`: each number of 60 questions changed alone has an effect, but for those that say the layout.
- `long_lines.py`, `runner_test.py`: as for month. Each run has a limit of time.
- `against_reference.py`: made-up questions of three kinds for [the second program](../../../reference/image_chains_2/README.md), which another author wrote from the words alone. For the seeds 1, 4 and 5, 18,000 questions, no answer differs: 9,519 are answered and 8,481 refused. The kind `large` was asked with 11 questions, of which 4 are of this section, from 11,436 to 70,081 words, and none differs. `build.sh` compares 1,500 of each of the three kinds, which takes 16 s. Of the 73 mistakes in the steps that the second program can plant in itself, these questions see all, and 50 questions see 63. Of the 28 that leave out one refusal or exchange two in the kind `crop` they see 22, and the kind `refused crop` sees all of its 85. The made-up questions have few images on one date. Dates with up to 100 are in `examples.py`.
- `breaks.py crop` plants mistakes, and each is found where it should be:

| Kind | | Rejected by |
|---|---|---|
| in the definition, which is the code, or in the faster way of `quick.ml` | 77 | a proof. A change of the definition is held with the faster way put aside, so the laws behind have to refuse it |
| another way to write the same | 3 | nothing, as it should be |
| in the second statement, which then says less | 23 | a law |
| in both alike, or in the format, which both share, 10 of them in `words.ml` and `model.py` too | 15 | a law for a reader, `words.ml`, or `examples.py` |
| in the definition, the second statement, `words.ml` and `model.py` alike, wrong for few questions | 13 | a law of `more_laws.ml`, with a counterexample. `examples.py` sees 11 of them |
| the same in a word that both statements take from another folder, with the laws between fitted to it | 11 | one of the 14 laws in `contract`, with a counterexample. `examples.py` sees all |
| in `run.ml` | 6 | `runner_test.py` |
| steps on trust, laws that say less, words without an equation, names hidden, a changed file of another folder, emptied tests | 18 | `build.sh` |

## Speed

Once each on arm64, with other work on the machine.

| | Time |
|---|---|
| a year of 23 dates, 46 images of each kind, 37 centres | below 0.1 s |
| the same with numbers of 16 digits, an e up to 149 and three lines for each band | 1.0 s |
| 100 dates and 100 centres of that kind | 57 s |
| 400 dates, 900 images of each kind, 1,000 centres | 15 s |
| 10,000 images, few dates | 0.1 s |

A question with 400 dates of the hard kind takes longer still, and was not run. The time goes into the unit, which grows with each date.

## How the words were read

- **`a`, `b`, `c` and `d`** go up to 10^9, as section 1 of rule 9 says. Rule 2 alone has 100,000 for its own.
- **A centre with another number of numbers than dates** makes no question. When the dates are refused nobody can say how many there are, and the answer is *Dates*.
- **An image of a sensor that is not named** is *Sensor*, however many quality numbers it has.
- **The mark** given is that of step 1, also when the value is dropped for it.
- **`pairs`** from 2 to 400, and `least` from 1 to the number of dates. Both are *Least*.
- **An e outside 0 to 149** is *Value* also when N is `M`.
- **As near** is decided by the exact distance. Two centres can have the same D in the answer and not be as near.
