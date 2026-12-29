# The arithmetic of one image

The [rule](../../experiments/coverage/images/rule_5.md) for one pixel of one image in Vox, from the bytes of a file to the bytes given out: is the pixel clear, the value of a band, an index of two bands with a root or a tanh, and a weighted sum. One program answers all four. One question takes the stored numbers of the bands, the quality numbers and the lines, and gives the index, so nothing is rounded on the way and no script carries a figure from one program to the next. The stored numbers, the bits and the lines are inputs. Nothing here says that they are right.

```
native/image_values/build.sh                     # proves everything but the tanh and the root, links the runner and tests it, about 4 min
python3 -I native/image_values/lean/check.py     # the tanh and the root, in Lean with Mathlib, about 2 min and 3 GB for a while
python3 -I native/image_values/breaks.py         # deliberate mistakes, two at a time, about 14 min
```

## Input and output

`native/build/image_values/image_values IN OUT`. Each line of IN is one question: whole numbers with blanks between them, and `M` for a missing one. OUT has one line for each.

| Question | The words |
|---|---|
| is it clear? | `1`, then *tests* |
| value of a band | `2 a b`, then a *band* |
| index | `3 kind below zero a b`, *tests*, then the *band* p and the *band* q |
| weighted sum | `4 below a b plus over`, *tests*, the number of bands, and for each its weight and the *band* |

| Part | |
|---|---|
| *tests* | their number, and for each `v mask`, the number of allowed numbers, and these |
| *band* | `x`, the number of lines, for each line `way m c d`, then `0` for no limits or `1 lo hi under` |
| `way` | 0 is `forth`, 1 is `back` |
| `kind` | 1 `difference`, 2 `soil`, 3 `modified`, 4 `kernel` |
| `below` | 0 is `none`, 1 is `use` |
| `zero` | 0 is `none`, 1 is `zero` |

The answer begins with 0. Behind it stand the reason and the parts of the tests for question 1, and the value and the reason for the others. A question that is refused has one number alone: 2 when the line is no question, else 11 *Size*, 12 *Test*, 13 *Value*, 14 *Line*, 15 *Limits*, 16 *Weight* or 17 *Scale*, the first that holds. The NDVI of a pixel of Landsat 8 in millionths, for the stored numbers 20,000 and 9,000, with bits 0 to 5, the line of the reflectance and limits of 0 and 1:

```
3 1 0 0 1000000 1  1 64 63 1 0   20000 1 0 275 -2000000 10000000 1 0 1 1   9000 1 0 275 -2000000 10000000 1 0 1 1
0 761006 0
```

The program prints `done` and ends with 0, also when questions are refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, a reader goes away, the stack is full or anything else fails. OUT is opened when all answers are there.

## The nine calculations

*In full*: one question takes the stored numbers and the quality numbers of a pixel and gives the figure, with one contract.

| No. | | |
|---|---|---|
| 33 | in full | the five differences, SAVI, MSAVI, albedo and temperature, one question for each |
| 43 | in full | with both quality bands, the line and the limits |
| 61 | in full | NDVI, NDWI and the clear flag, one question for each. The caller gives `M` for the fill value -28,672. As a number it would count: with 500 beside it the index is 1.035496 |
| 78 | in full | each of the three flags with question 1. A band with its flag is question 4 with one band of weight 1 and `below` = `use`, as the code keeps a value below 0 |
| 79, 226 | in full | each of the six bands is question 4 with one band of weight 1 and `below` = `use`, and the NDVI question 3, both from the stored numbers with tests and lines |
| 80 | in part | NDVI, NDWI, and NDMI of one image are in full. The NDMI of the code is made from the means of both bands over all clear images. Their sums come from outside: question 3 takes the sum as `x` with the line 1, 0, k · 1,000,000 |
| 174 | in full | as 79 |
| 175 | in part | the kNDVI of each image is in full. The median of the year is question 3 of [native/images](../images/README.md), and a script has to carry the answers there |

All are for one pixel of one image. What an area or a year makes of them is asked elsewhere.

## Files

| | |
|---|---|
| [asked_spec.ml](asked_spec.ml), [pixel_spec.ml](pixel_spec.ml), [tanh_spec.ml](tanh_spec.ml), [question_spec.ml](question_spec.ml) | the definition: the questions and how a line says one, sections 2 to 5, the bounds of the tanh, and the answer to a line. It is also the code |
| [index.ml](index.ml) | the name by which the reused program asks for an answer |
| [plain_values.ml](plain_values.ml), [root_plain.ml](root_plain.ml), [rule_plain.ml](rule_plain.ml) | the second statement |
| [bit_laws.ml](bit_laws.ml), [reading_laws.ml](reading_laws.ml), [band_laws.ml](band_laws.ml), [answer_laws.ml](answer_laws.ml), [rule_laws.ml](rule_laws.ml) | that both say the same, that one answer is right, and that a line has one question |
| [heart_laws.ml](heart_laws.ml) | what a reader would expect, and the premises of the theorems of Lean |
| [lean/](lean/) | `Asked.lean` says what is proved of the real tanh and the real root, `Tanh.lean` and `Results.lean` prove it, `translate.py` writes the texts of `tanh_spec.ml` and `root_plain.ml` in Lean, and `check.py` runs the check |
| [run.ml](run.ml) | opens files and writes, not proved |
| [build.sh](build.sh), [marks.py](marks.py) | the checks, and the contract written out once more |
| [model.py](model.py), [examples.py](examples.py), [effects.py](effects.py), [runner_test.py](runner_test.py), [against_reference.py](against_reference.py), [breaks.py](breaks.py) | tests |

## Proved

**The program** (`contract` in [build.sh](build.sh)). For each file it gives one line for each line, and each is right by the second statement for the line in its place. All proved code is total: it ends and raises nothing, as long as there is memory and stack. All numbers are of any size, so there is no bound to prove for the sums.

**The format** (`written_is_read`, `read_is_written`). A question is read from a line exactly when the line is the one that is written for it. So no line has two questions.

**The second statement** says the rule in another way:

| | Definition | Second statement |
|---|---|---|
| bits | the number is made bit by bit | what each of its 16 bits is, and that it is below 65,536 |
| lines of a band | one after the other, from the first | put together from the last to one line, (slope · x + shift) / base |
| rounding | a division | the inequality of the nearest number |
| root | the smallest whole number whose square is large enough, by halving | the largest k with T ≥ 0 and S ≤ T² |
| tanh | two bounds, and the figure when both agree | the same two functions, and their meaning in Lean |
| sum | from the first band on | from the last band on |
| refusals | what is in its range | what is outside |

Both use the types of the question. A mistake in `tanh_spec.ml` is seen by Lean and by the examples, and by nothing in Vox.

**One answer only** (`no_other`, `no_other_values`). Two answers that are right for a line are equal.

**What a reader would expect**, for each question that is not refused:

| Law | |
|---|---|
| `not_clear_no_index`, `not_clear_no_sum` | a pixel that is not clear gives no figure, and the reason is that of its tests |
| `missing_no_index`, `missing_no_sum`, `missing_no_value` | a missing band is never a number, also with weight 0 and with `zero` = `zero`. The reason is 3 when the pixel is clear |
| `more_bits_not_clearer` | more bits in a mask never make a pixel clear that was not, when 0 alone is allowed |
| `index_within` | `difference` with `below` = `none` is from -a/b to a/b, both rounded |
| `forth_and_back` | a line and the same line the other way, in either order and at any place among the lines, change neither the fraction before it is rounded nor the answer |
| `root_is` | the root r of the program satisfies (r - 1)² < s ≤ r² |
| `as_in_images` | for two stored numbers and no test the value is that of question 6 of native/images |
| `for_lean` | the numbers of each answer to `kernel` and `modified` meet the premises of the theorems below |
| `of_two_bands` | the words `less`, `plus_`, `wide`, `both_low` and `square` of the second statement are the numbers of [root_plain.ml](root_plain.ml) that `bands_right` speaks of, and the lower number of each value is above 0 |

**The real tanh and the real root**, in Lean with Mathlib. The statements are in [Asked.lean](lean/Asked.lean), about `Real.tanh` and `Real.sqrt`:

| Theorem | |
|---|---|
| `kernel_right` | when both bounds give one figure, it is the nearest whole number to tanh((n/m)²) · a / b |
| `kernel_open` | when they do not, some k + 1/2 is within 10^-30 of it. Only then is reason 8 given, as the rule allows |
| `kernel_far` | from 4 on for \|n/m\| they always agree |
| `kernel_between` | the nearest number is always from one figure to the other |
| `tanh_grows` | tanh grows strictly with its argument, is below 1, and is at least 0 for a square |
| `kernel_range`, `kernel_grows` | so a figure is from 0 to a / b, rounded, and does not fall when \|D\| grows |
| `root_right` | k is right by the second statement exactly when it is the nearest number to (d/g - √(u/g²)) / 2 · a / b |
| `bands_right` | for two bands with the values p/s and q/r, the whole numbers that the program makes of them are D, 2p + 1 and S of the rule, each as a fraction, and one is 0 or below 0 when that of the rule is |
| `kernel_of_bands`, `root_of_bands` | so the figure of `kernel` is the nearest number to tanh(D²) · a / b, and that of `modified` to (2p + 1 - √S) / 2 · a / b, for the values of both bands |

`translate.py` writes both files of Vox in Lean from the syntax tree of the compiler, each sign by a rule for this sign, and ends with an error for one that it does not know. Whole numbers divide in both languages alike here, as each divisor is above 0. `build.sh` has the checksums of the files for which the check passed, so a change to one of them ends the build. `check.py` has that of `Asked.lean` itself: it knows only the names of the statements, and a weaker one could stand under each name.

**The conditions are met** (`premises.ml`). For each kind, scale and pair of stored numbers there is a question that is not refused, with a test, two lines and limits.

**What the words mean.** `words.ml` and `letters.ml` have an equation for each of 206 words of the format, the tanh, the second statement and the laws, and `marks.py` holds each against the text of its definition, sign by sign.

None of this says that the rule is right, or that both statements read it right.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones, which takes a character as its number; Lean and Mathlib; `translate.py` with [vox2lean.py](../lean/vox2lean.py), and that a definition of Vox and its translation mean the same; and [run.ml](run.ml), with a checksum of the text that was read and tested. `build.sh` also has a checksum for `trusted.py`, `marks.py`, the tests, `against_reference.py`, and `breaks.py`, which it does not run itself.

## Tested only

- `examples.py`: all 30 examples of the rule in 131 questions; 116 questions with their answers as text, one sentence of the rule each, worked out by hand, with the 17 of the first review and the albedo with the constant of Liang; each pair of refusals and of reasons, and lines that are no question. `model.py` has no part in any of these. Then the ends of each range with the next number outside, the largest numbers, 97 scales with which tanh is between 10^-12 and 10^-19 beside a half, small numbers of all kinds. 60,000 questions made by chance agree with `model.py`.
- `model.py`: the rule once more in Python with fractions and 250 digits for the tanh, by the same author. It finds slips and no wrong reading.
- `effects.py` changes each of 293 words of 15 questions alone. Each leads to another answer, but for those that are listed there with the reason.
- `against_reference.py SEED COUNT` compares the program with [the second program](../../reference/image_values/README.md), which another author wrote from the words of the rule alone. 2,000 questions of each of seven kinds, with the seeds 1, 4 and 5: none of the 42,000 differs. Of 54 mistakes put into a copy of the second program, 50 give another answer, two crash the copy and two make it run without an end. Two harmless changes give no difference. `build.sh` runs it with 50 of each kind when `reference/image_values` is there.
- `runner_test.py`: 435 runs. Each of the 256 bytes at four places of a line, files, pipes, names, signals, a full disk, a full stack, each number of seven questions with a power of two added, 130,000,000 lines, and answers of 100 MB. On x86_64 Linux a stack of 8 MB is too small for the line of 1,000,000 values, and 64 MB are enough. The program then ends with 3 and leaves OUT as it was.
- `breaks.py` plants 175 mistakes and settings, and each is found where it should be. 3 more changes are no mistake and are accepted.

| Kind | | Rejected by |
|---|---|---|
| in the definition, which is the code | 62 | a proof in a law |
| in the second statement, which then says less | 21 | a law |
| in both alike, or in the format or the tanh, which both share | 29 | `words.ml`, and `examples.py` by an answer worked out by hand |
| in `tanh_spec.ml`, `root_plain.ml` or the statements and proofs of Lean | 22 | `lean/check.py` |
| in `run.ml` | 6 | `runner_test.py` |
| steps on trust, laws that are false, not total or say less, names hidden, types with a condition, a changed file of another folder, emptied tests, another compiler, solver or interpreter | 35 | `build.sh` |

  A mistake that is made alike everywhere, in the words of `build.sh` too, and shows only for numbers that no example worked out by hand has, would pass. Each bound, comparison and sign of `model.py` was changed alone: every change that gives another rule is seen by one of these examples. This was done once and is no part of the build. The tanh of `model.py` was left out.

Reason 8 is seen in one test. The first review found the question: with three lines for each band, tanh(D²) · 3 / 2 comes within 10^-30 of a half. The questions made by chance never come so close.

## Speed

Measured once each on a Mac mini (arm64) with other work on it, for stored numbers of Landsat 8 made by chance:

| Question | Lines | IN | Time | For one | Memory |
|---|---|---|---|---|---|
| value of a band, one line | 1,000,000 | 45 MB | 2.9 s | 3 µs | 86 MB |
| albedo, five bands with a line | 1,000,000 | 214 MB | 14.7 s | 15 µs | 266 MB |
| NDVI, two tests, a line and limits | 1,000,000 | 120 MB | 28.5 s | 29 µs | 171 MB |
| MSAVI, stored | 200,000 | 7 MB | 8.2 s | 41 µs | 27 MB |
| MSAVI, two lines for each band | 200,000 | 26 MB | 46.2 s | 0.23 ms | 46 MB |
| kNDVI, one test, two lines for each band | 200,000 | 28 MB | 152 s | 0.76 ms | 60 MB |

The definition is run as it is, and works out the value of a band anew for each reason that it looks for. The root is found by halving. The tanh takes 120 steps with numbers of about 400 bits, as 10^-30 has to be reached with every scale. For a whole image of 40,000,000 pixels that is about 8 hours for the kNDVI with lines. The whole file and all answers are in memory.

## Reused, without a changed line

| From | What | |
|---|---|---|
| [native/images](../images/README.md) | `value_spec`, `value_plain`, `value_laws` | the whole root by halving, and the difference of question 6 for `as_in_images` |
| | `common_plain`, `common_laws` | the first refusal that holds, and one answer with it |
| | `window_spec`, `window_plain`, `window_laws`, `figure_spec` | only since the others open them |
| [native/watershed_texts](../watershed_texts/README.md) | `word_spec`, `cell_spec`, `text_spec`, `scan`, `writing`, `program`, `plain`, `place_laws`, `text_laws`, `whole_laws`, `same_laws` | lines, words, numbers, rounding and writing |
| [native/zones](../zones/README.md) | `real_spec`, `walk_spec`, `maps_spec` | only `code_of` in the last |
| [native/sites](../sites/README.md) | `lean/Look.lean` | the reader of the compiled proofs |
| [native/lean](../lean/) | `vox2lean.py` | the reader of the syntax tree |

`build.sh` and `check.py` have a checksum for each.

What did not fit: question 6 of native/images takes two whole numbers and gives no reason, so the difference is defined here for fractions, and `as_in_images` joins both. `is_clear` of [native/indices](../indices/README.md) knows one mask. The exponential of [native/water_use](../water_use/README.md) and [native/zones](../zones/README.md) has bounds for its own arguments, and not close enough for 10^-30.

## How the words were read

- **A value alone has no tests** by section 3, so a band with its flag (78, 79, 174, 226) is asked as a sum of one band.
- **A count that does not fit the words**, or one below 0, makes the line no question (2). *Size* is for lists that are there and have a length outside the range.
- **`way`, `kind`, `below` and `zero`** with another number than those above make no question. The rule has them as words.
- **"Never makes a pixel clear"** holds for tests that allow 0 alone. With other allowed numbers it is false: 1 with `allowed` = 1 is not clear under `mask` 0 and is clear under `mask` 1.
- **Example 24** leaves `M` with reason 8 or 0 for tanh(100) / 2. The answer here is 0.
- **Reason 5 for a sum** is by the value of each band and not by the weight, so -1 with weight 0 has reason 5.
