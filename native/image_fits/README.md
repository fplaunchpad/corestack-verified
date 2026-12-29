# Fits by least squares

The [rule](../../experiments/coverage/images/rule_6.md) in Vox, from the bytes of a file to the bytes given out: a series of NDVI filled from MODIS by a straight line (82, 228), a profile over the rings around a check dam with its distance and its flag (152), and seven figures that say how well two columns agree (198). One program answers all three. One question takes the stored numbers and gives the figure. Inside are exact fractions, and each figure is rounded once at the end. The stored numbers are inputs. Nothing here says that they are right.

```
native/image_fits/build.sh                     # proves everything, links the runner and tests it, about 4 min
python3 -I native/image_fits/breaks.py         # deliberate mistakes, two at a time, or one kind: breaks.py LOOSE
```

## Input and output

`native/build/image_fits/image_fits IN OUT`. Each line of IN is one question: whole numbers with blanks between them, and `M` for a missing one. OUT has one line for each.

| Question | The words |
|---|---|
| a series | `1 A B S L end before after quality fit-to least zero a b n m`, then `time p q` for each of n images, and `time value quality` for each of m images of MODIS |
| a profile | `2 threshold degree start inner apart a b n`, then n rings |
| two columns | `3 cell least ratio-a ratio-b area-a area-b n`, then `x y` for each of n cells |

| Word | |
|---|---|
| `end` | 0 is `whole`, 1 is `cut` |
| `quality` | 0 is `median`, 1 is `worst` |
| `zero` | 0 is `none`, 1 is `zero` |
| `start` | 0 is `first`, 1 is `third`, 2 is `best` |

A band, a value or quality of MODIS, and a ring can be `M`. The answer begins with 0. Behind it stand

- for a series: the number of pairs, *because*, the sign and the square, and then for each date its value, way, mark and number;
- for a profile: the distance, its reason, the flag and the score;
- for two columns: slope, offset, square, middle slope, middle offset, error and percent, each with its reason behind it.

A question that is refused has one number alone: 2 when the line is no question, else 11 *Dates*, 12 *Size*, 13 *Time*, 14 *Value*, 15 *Quality*, 16 *Least*, 17 *Scale*, 18 *Threshold*, 19 *Degree*, 20 *Rings* or 21 *Area*, the first that holds in the order of its section. Example 22 of the rule, with the figures 2143, 2, 1071, 3333, 1, 1 and 250:

```
3 40 3 10000 1 1 1 3 1 1 2 3 4 2
0 2143 0 2 0 1071 0 3333 0 1 0 1 0 250 0
```

The program prints `done` and ends with 0, also when questions are refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, a reader goes away, the stack is full or anything else fails. OUT is opened when all answers are there.

## The four calculations

*In full*: one question takes the numbers with which the catalogue begins and gives the figure, with one contract.

| No. | | |
|---|---|---|
| 82, 228 | in full | from the two bands of all images and from MODIS to the filled NDVI with its mark. Clouds, and the lines between sensors, come before and are no part of it: the caller gives `M` for a pixel that is not clear, and two whole numbers for the bands as the rule says under *common unit*. The value of MODIS is that of its cell over the pixel |
| 152 | in full | from the means of the rings, with which the catalogue begins, to the distance and the flag |
| 198 | in full | from the two areas of each cell to the seven figures of the plot |

**The bands as whole numbers.** The two bands of an image are given in one unit, which can be another one for each image, up to 10^40 in size. For each kind of stored number the rule has two products that are exact, also behind the line between sensors: for Sentinel-2 they stay below 10^15. Landsat at the top of the atmosphere is stored as decimals of 32 bits, N / 2^e. [native/image_values](../image_values/README.md) takes such a decimal with two lines that divide by 2^i. There are no lines here, so the caller multiplies both bands by the larger 2^e. Everything about N, e and these products is on the caller: the program sees whole numbers only. Tested once with 60,000 pairs, 45,000 of 32-bit decimals that are 0 or from 2^-70 to 8 in size, some below 0, with the line of Landsat 8 and 15,000 of stored numbers of Sentinel-2 with its own: each NDVI is what fractions in Python give for the stored values. The largest product was 8.1 · 10^38.

One word of 82 and 228 is that of the rule and not of the code: a date that cannot be filled is `M`, where the code gives -1. Three of the words of 152 are those of the rule and not of the code: a missing ring is `M` and not -1, no distance is `M` and not 400 m, and the score is given too.

## Files

| | |
|---|---|
| [asked_spec.ml](asked_spec.ml), [frac_spec.ml](frac_spec.ml), [line_spec.ml](line_spec.ml), [series_spec.ml](series_spec.ml), [curve_spec.ml](curve_spec.ml), [rings_spec.ml](rings_spec.ml), [cells_spec.ml](cells_spec.ml), [fits_spec.ml](fits_spec.ml), [question_spec.ml](question_spec.ml) | the definition: the questions and how a line says one, fractions and the median, sections 2 to 5, the refusals, and the answer to a line |
| [order_laws.ml](order_laws.ml), [sorting.ml](sorting.ml), [up_laws.ml](up_laws.ml), [index.ml](index.ml) | the code where it is not the definition itself: lists are put in order by merging, and lines are read in tail calls. Proved to give the answers of the definition |
| [plain_middle.ml](plain_middle.ml), [plain_line.ml](plain_line.ml), [plain_series.ml](plain_series.ml), [plain_curve.ml](plain_curve.ml), [plain_rings.ml](plain_rings.ml), [plain_cells.ml](plain_cells.ml), [rule_plain.ml](rule_plain.ml) | the second statement |
| [middle_laws.ml](middle_laws.ml), [line_laws.ml](line_laws.ml), [near_laws.ml](near_laws.ml), [curve_laws.ml](curve_laws.ml), [reading_laws.ml](reading_laws.ml), [series_laws.ml](series_laws.ml), [rings_laws.ml](rings_laws.ml), [cells_laws.ml](cells_laws.ml), [answer_laws.ml](answer_laws.ml), [rule_laws.ml](rule_laws.ml) | that both say the same, that one answer is right, and that a line has one question |
| [least_laws.ml](least_laws.ml), [best_line_laws.ml](best_line_laws.ml), [best_laws.ml](best_laws.ml) | that the line and the polynomial are the best ones |
| [products.ml](products.ml) | products in another order and with brackets, one small equation each. The laws of the line, the polynomial and the units go through these, so that no step asks the solver for a large equation |
| [any_order_laws.ml](any_order_laws.ml), [unit_laws.ml](unit_laws.ml), [raised_laws.ml](raised_laws.ml), [heart_laws.ml](heart_laws.ml) | what a reader would expect |
| [run.ml](run.ml) | opens files and writes, not proved |
| [build.sh](build.sh), [marks.py](marks.py) | the checks, and the contract written out once more |
| [model.py](model.py), [examples.py](examples.py), [effects.py](effects.py), [runner_test.py](runner_test.py), [breaks.py](breaks.py) | tests |

## Proved

**The program** (`contract` in [build.sh](build.sh)). For each file it gives one line for each line, and each is right by the second statement for the line in its place. All proved code is total: it ends and raises nothing, as long as there is memory and stack. All numbers are of any size, so there is no bound to prove for the sums.

**The format** (`written_is_read`, `read_is_written`). A question is read from a line exactly when the line is the one that is written for it. So no line has two questions.

**The second statement** says the rule in another way:

| | Definition | Second statement |
|---|---|---|
| median | the list is put in order | the number with fewer than j in front of it and enough behind it, by counting |
| line | E, C and F from the sums of x, y and their products | how far each pair lies from the means, in whole units |
| polynomial | worked out from polynomials whose products sum to 0 | what is left of the rings sums to 0 with each of the weights 1, i, i², ... i^g, and there are at most g + 1 coefficients |
| score | one pass along the pieces | the sum of the slopes from piece k to piece j, for each k and j |
| distance | the best is kept on the way | some k and j that reach the threshold, and no other k and j goes before them |
| slopes of two cells | each two cells once, with the smaller x first | from each cell to all with a larger x |
| rounding | a division | the inequality of the nearest number |
| dates, windows, refusals | from the first image on, and what is in its range | the days of an image, and what is outside |

Both use the types of the question, and the second statement counts the lists with functions of its own. One thing it does take from the definition: the coefficients of the polynomial and their lower number, from `stage` in `curve_spec.ml`. It then says all that has to be true of them, and by `one_best_polynomial` nothing else has it.

**One answer only** (`no_other`, `no_other_values`). Two answers that are right for a line are equal.

**The line** of section 2, for pairs of any fractions:

| Law | |
|---|---|
| `least_line` | when E is not 0: for every slope and every offset, both fractions, the sum of (y - slope · x - offset)² is larger than that of the line given, or it is the same line. So it is the best, and the only one |
| `equal_x_no_line`, `no_line_equal_x` | E is 0 exactly when all x are equal |
| `square_from_0_to_1` | the square lies from 0 to 1 when E is not 0. Where F is 0 too the rule has no square |

**A series** (82, 228), for each question that is not refused:

| Law | |
|---|---|
| `own_value_kept` | a date with an own value has the median of its images, way 0, mark 10 and their number |
| `filled_on_the_line` | a date with way 1 has no own value, and gets slope · x + offset at its value x of MODIS, rounded. The line is that of `least_line` for the pairs of the series, and there are at least `least` of them |
| `filled_takes_no_part` | a date without an own value is no pair |
| `any_order_of_images` | both lists in any other order give the same answer, also the same refusal |
| `any_unit_of_modis` | all values of MODIS times a whole number above 0 give the same answer, when neither question is refused |
| `square_in_millionths` | the square is from 0 to 1,000,000 |
| `as_in_images` | the value of one image in millionths is what native/images proves for the difference of two bands |

**A profile** (152):

| Law | |
|---|---|
| `best_polynomial` | the smoothed profile is a polynomial p of degree at most g. For every other polynomial q of such a degree, with fractions as coefficients, the sum of (ring - q(i))² over the places is larger, or p and q have the same value at each place |
| `one_best_polynomial` | what the second statement asks for has one polynomial only |
| `polynomial_kept` | a profile that is itself a polynomial of degree at most g is not changed |
| `piece_slopes` | the three formulas for a slope are the line of section 2 for (0, s), (1, s), ... |
| `any_level` | the same number added to all rings gives the same answer, so the same scores, when neither question is refused |
| `best_distance` | the distance is that of pieces k to j that are looked at and reach the threshold. No others that are looked at have a higher score, nor the same score with a smaller k, nor the same score and k with a larger j. Without a distance none that are looked at reach the threshold |
| `flag_both_ways` | when no ring is missing the flag is 1 or 0. With 1 there are k from 0 to 2 and j from k + 2 to k + 5 with a ring behind ring 3j, so that piece j is there, and their score reaches the threshold. With 0 no such k and j have a score that reaches it. The last piece counts like any other |

The second statement has what is left of the rings, and not the smallest sum. That is enough: the difference d of two polynomials of degree at most g is one too, so the sum of what is left times d is 0, and the sum of squares of q is that of p and the sum of the squares of d (`least_misfit` in [best_laws.ml](best_laws.ml)).

**Two columns** (198):

| Law | |
|---|---|
| `any_order_of_pairs` | the pairs in any other order give the same answer, also the same refusal |
| `median_in_the_middle` | for any list that is not empty, at most half of the numbers are smaller than the median and at most half are larger. This is the median of the errors, of the slopes, and of all others here |

By the second statement the error is that median of all \|x - y\|, and the middle slope that of the slopes from each cell to each one with a larger x.

**The conditions are met** (`premises.ml`). There are questions of each kind that are not refused, with any numbers of the ranges and any lists of allowed lengths, two lists in another order, pairs with an E that is not 0, and a profile that is a polynomial.

**What the words mean.** `words.ml` and `letters.ml` have an equation for each of 409 words of the format, the second statement and the laws, and `marks.py` holds each against the text of its definition, sign by sign.

None of this says that the rule is right, or that both statements read it right.

## Not proved

- That the polynomial meets every ring when `degree` is n - 1 or more. It follows from `best_polynomial` and the fact that such a polynomial exists, which is not stated here. Example 17 of the rule tests it.
- That the weights of the rings are fixed, and how large the fractions get.
- `any_unit_of_modis` for a unit that is a fraction, or for a question that one of the two units puts outside the range.
- That a square of 1 means that all pairs lie on the line.
- That the numbers in `curve_spec.ml` are brought to their smallest terms. Only the speed rests on that.

## The last piece that is not looked at

The pieces have three ring steps each, from the inside out, and the last one has what is left: one, two or three. The rule leaves it out when it looks for the distance. The flag looks at the pieces k + 2 to k + 5 with k up to 2, so at none behind piece 7, whichever is the last. So

- a fall in the last piece never gives a distance. It can make an impact only when that is one of the pieces 2 to 7, which is with 8 to 25 rings. With 26 rings or more it counts for neither. Example 35 of the rule has -i² as rings, `third` and a threshold: with 25 rings and 180 there is an impact by the last piece alone and no distance (`M` 2 1 `M`), and with 26 rings and 181 there is neither, though the fall to the end of the last piece is 229;
- with the 29 rings of 50 m of the code the last piece is piece 9, the step from 1,450 to 1,500 m. It counts for neither. 1,450 m is the largest distance that can come, and the flag looks as far as 1,300 m;
- with 4 rings there is one piece, which is the last, and never a distance;
- with `third` the pieces 0 and 1 are left out too, so a distance needs 11 rings or more. With 10 or fewer the reason is 2, or 1 when a ring is missing. With `first` and `best` it needs 5. The flag needs 8 rings, as it wants three pieces.

These are read from J = (n - 1) / 3, rounded up, and are no theorem here, but for the pieces of the flag, which `flag_both_ways` names. The rule gives no reason for leaving the last piece out.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones, which takes a character as its number; and [run.ml](run.ml), with a checksum of the text that was read and tested.

## Tested only

- `examples.py`: all 36 examples of the rule in 107 questions; 75 questions with their answers as text, one sentence of the rule each, worked out by hand, but for one with 20 rings and degree 12, whose slopes were worked out with fractions in Python from the words; both ends of each range with the next numbers outside, in 143 questions whose answers need no working out; each pair of refusals, and lines that are no question. `model.py` has no part in the answers of any of these. Then each range again with each choice of the other arguments: usual lists, empty ones, missing parts, images outside all windows, each flag, and the wrong image before, between and behind others. The limit of 400 dates is tried with steps of 1, 2, 16 and 200 days. Then all profiles of 0 and 1 of 4 to 7 rings, each number of rings with each degree, steps with equal scores, and the largest numbers. 10,000 questions made by chance agree with `model.py`.
- `model.py`: the rule once more in Python with fractions, by the same author. The polynomial comes from the normal equations there. It finds slips and no wrong reading.
- `effects.py` changes each of 232 words of 8 questions alone. Each leads to another answer, but for those that are listed there with the reason.
- `runner_test.py`: 443 runs. Each of the 256 bytes at four places of a line, files, pipes, names, signals, a full disk, a full stack, each number of five questions with a power of two up to 2^192 added or taken away, lines of 1,000,000 images, rings and cells on a stack of 8 MB, 130,000,000 lines, and answers of 100 MB.
- `against_reference.py` compares the program with [a second one](../../reference/image_fits/README.md), which another author wrote from the words of the rule alone. For the seeds 1, 4 and 5, 18,000 questions of the three kinds, 0 answers differ. Both have 10^40 as the limit of a band. `build.sh` runs it when it is there and has the checksum that `build.sh` names.
- `breaks.py` plants 206 mistakes and settings, and each is found where it should be. When the solver ends a step without an answer, `breaks.py` says GAVE UP, and that counts as not found. 5 more changes are no mistake and are accepted.

| Kind | | Rejected by |
|---|---|---|
| in the definition | 91 | a proof |
| in the second statement, which then says less | 32 | a law |
| in both alike, with the proofs and the quick code changed to fit, or in the format, which both share | 46 | `words.ml`, where it repeats the text, and `examples.py` by an answer worked out by hand |
| in `run.ml` | 6 | `runner_test.py` |
| steps on trust, laws that are false, not total or say less, names hidden, types with a condition, a changed file of another folder, emptied tests, another compiler, solver or interpreter | 31 | `build.sh` |

  A mistake that is made alike everywhere, in the words of `build.sh` too, and shows only for numbers that no example worked out by hand has, would pass. Each bound, number, comparison and sign of `model.py` was changed alone, 489 changes that give another rule: with each, one of the questions worked out by hand gets another answer, or the program fails or does not end. The other changes gave the same answers to 2,500 more questions. This was done once and is no part of the build.

## Speed

Measured once each on a Mac mini (arm64) with other work on it, for numbers made by chance:

| Question | Lines | Time | For one |
|---|---|---|---|
| a year of 23 dates, 40 images and 23 of MODIS | 1,000 | 0.35 s | 0.35 ms |
| the same with bands up to 10^11, as with lines between sensors | 1,000 | 0.6 s | 0.6 ms |
| the same with bands up to 10^18, as for Landsat 8 behind its line | 1,000 | 1.1 s | 1.1 ms |
| 29 rings, degree 8 | 1,000 | 0.36 s | 0.36 ms |
| 64 rings, degree 12, values up to 10^15 | 100 | 0.19 s | 1.9 ms |
| 100 cells | 100 | 0.45 s | 4.5 ms |
| 1,000 cells with values up to 10^15, 499,500 slopes | 1 | 0.95 s | 133 MB |
| 400 dates, 10,000 images of each kind | 1 | 2.2 s | |
| 400 dates, 400 images of each kind, bands up to 10^40 | 1 | 61 s | |

The whole file and all answers are in memory.

**How long a line may be.** What runs over a line is a loop or a tail call: reading words and numbers, making the question, counting its lists. A list that is longer than the rule allows is refused before anything else looks at it, and what comes behind that has at most 10,000 images, 64 rings or 1,000 cells. With a stack of 8 MB (`OCAMLRUNPARAM=l=1M`) lines of 3,000,000 rings, 1,000,000 cells, and 1,000,000 images of each kind (6,000,000 words, 712 MB of memory) were answered with *Size*; such lines were also run under `ulimit -s 8192`. The largest questions that are not refused need less than 512 KB. So with 8 MB memory sets the limit, and not the stack. This was measured on arm64 macOS. The tag `image-fits-v1` passed on x86_64 Linux too, with a stack of 1 GB, as a line of 1,000,000 numbers can need more than 64 MB there.

## Reused, without a changed line

| From | What | |
|---|---|---|
| [native/images](../images/README.md) | `window_spec`, `window_plain` | the days of an image |
| | `common_plain`, `common_laws` | the first refusal that holds, and one answer with it |
| | `value_spec` | the difference of two bands in millionths, for `as_in_images` |
| | `quotient_laws` | products and inequalities |
| | `figure_spec` | only since `value_spec` opens it |
| [native/watershed_texts](../watershed_texts/README.md) | `word_spec`, `cell_spec`, `text_spec`, `scan`, `writing`, `program`, `plain`, `place_laws`, `text_laws`, `whole_laws`, `same_laws` | lines, words, numbers, rounding and writing |
| [native/zones](../zones/README.md) | `real_spec`, `walk_spec`, `maps_spec` | only `code_of` in the last |

`build.sh` has a checksum for each. Those of native/images are the files of the tag `images-v1`.

What did not fit: the median of native/images is one of whole numbers and rounds the mean of two. Here it goes on into the line, so it is one of fractions. The difference there is rounded too.

## How the words were read

- **A count that does not fit the words** makes the line no question (2). *Size* is for lists that are there and have a length outside the range.
- **`end`, `quality`, `zero` and `start`** with another number than those above make no question. The rule has them as words.
- **The number of dates** is (`B` - `A`) / `S` + 1, rounded down, also when the images make another refusal.
- **A quality** counts for its date also when the value beside it is `M`, and the other way round (step 3). So the qualities of images without a value can keep a date out of the line, or change its mark.
- **The square of a series** is `M` with *because* 0 when all own values of the pairs are equal, and the sign is then 0.
- **The flag** looks at each j < J, so also at the last piece, and k can be a piece that is not there: then it has no score.
- **`degree` above n - 1** is no refusal. The rule takes the smaller of the two.
- **Several with the highest score**: the smallest k, and for this k the largest j.
- **Two cells with the same x** give no slope, also when their y differ. With reason 0 there is at least one slope.
- **The middle offset** is rounded once, from the slope and both medians before they are rounded.
