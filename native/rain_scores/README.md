# The score of the rain with a gamma distribution

`gamma` of [rule 7, section 2](../../experiments/coverage/images/rule_7.md), which is the SPI, and the mean of these scores over the cells of an area, [rule 10, section 5](../../experiments/coverage/images/rule_10.md). From the bytes of a file with the rain of each day or window to the bytes of the figures. This is calculation 57. The entry of the catalogue goes from the rain of the windows to the score. So the rain is an input, and nothing here says that it is right. The weights of the cells are an input of the mean over an area, as they are in entry 3. The other way of section 2, `deviation`, is in [native/image_scores](../image_scores/README.md).

**Left to the caller**, and not checked here:

- which windows are asked for, and the calendar behind them. A day is a number, and a window is from one number to another;
- the weight of each cell, which is the number of pixels of the area in it;
- the choice of the weeks after the onset of the monsoon;
- the rain in whole thousandths of a mm.

**Five differences to the code of CoRE Stack** for one question:

- A half goes up here, and to the even number there, when the score of a cell is rounded.
- The mean of an area is rounded here to a whole number of steps of `b` / `a`. The code does not round it.
- The rain is in whole thousandths of a mm here. The caller rounds the rain of each day to these, and the code takes it as it is. On the real rain of [real.py](real.py) this changed 1 of 720 scores in hundredths and 12 of 720 in thousandths, each by one step. That was worked out with `model.py` and is no test of the build.
- A shape above 10,001 gives reason 5 here as soon as it rains in the window, and the rule allows it above 10,000. The code gives a score there. In an area one such cell takes the mean away, with reason 3, and the scores of the other cells stay in the answer.
- Equal wet totals have no score here. The code means the same, but its test is made with floating-point numbers and lets some of these through, as the row `flat` in section 2 of rule 7 says.

```
native/rain_scores/build.sh                     # proves everything but the real functions, links the program and tests it
python3 -I native/rain_scores/lean/check.py     # the gamma and the normal distribution, in Lean with Mathlib, 2 min, and 3 GB of disk for a while
python3 -I native/rain_scores/breaks.py         # planted mistakes, two at a time; run lean/check.py keep first
```

## Input and output

`native/build/rain_scores/rain_scores IN OUT`. Each line of IN is one question: whole numbers with blanks between them, and `M` for missing rain.

```
4 least spread flat a b    then the lists     the score of section 2: spread is 0 for n and 1 for n-1, flat is 0 for none and 1 for zero
5 least short fine a b     then the lists     the mean of section 5: short is 0 for leave and 1 for none
the lists:  now from, now to    n, and from and to of n past windows    c, and c weights    d, and d times a day and c rains
```

These are the lines of native/image_scores with other first numbers. The names and the ranges are those of the rule. `spread` and `flat` are asked for with 4, as the rule asks for them, and have no effect. For stored totals of windows in place of days, give each window one day.

OUT has one line for each. For 4: 0, the score or `M`, the reason, the number of past totals, and that of the wet ones. For 5: 0, the mean or `M`, the reason, K, and then the score and the reason of each cell. A question that is refused has one number alone: 2 when the line is no question, else 11 *Size*, 12 *Window*, 13 *Day*, 14 *Rain*, 17 *Weight*, 18 *Least* or 19 *Scale*, the first that holds.

The program prints `done` and ends with 0, also when questions are refused. It ends with 1 for other words than two files, and with 3 when anything fails. OUT is opened when all answers are there, so a full stack leaves it as it was.

## How a score is found

Everything is a whole number. [bounds_spec.ml](bounds_spec.ml) has one number near ln G and, for each edge e = (2k - 1) · b / (2a), one near N(e). The edge of k is *reached* when N(e) is at most H by these numbers and a slack of 10^-14 in the logarithm, and *missed* when it is above H by as much. The search halves the way from -6 to 6 until two neighbours are left, the lower one reached and the upper one missed. That is the index. If it meets an edge that is neither, the answer is reason 5.

## Which questions stay open

Reason 5 comes in two cases, and `only_when_open` in [build.sh](build.sh) says that there are no others.

1. **The shape is outside of 1/25 to 10,001**, and there is rain in the window. The rule allows reason 5 below 1 and above 10,000.
   - *Below 1 the program always gives an answer.* The bounds are proved from 1/25 on. The smallest shape that the ranges of the rule let a question have is about 0.0491: 146 years with a total of 1 and three with 3.66 · 10^21. That it is the smallest was worked out and is not proved. `long_lines.py` has questions with it, and they get their scores.
   - *Above 10,001 the program gives none* as soon as it rains in the window. There the wet years differ by about 1 in 100 at most: a standard deviation of the totals below 1/100 of their mean. From 10,000 to 10,001 it gives an answer though it would not have to.
2. **H is so near to N(e) for an edge e** that the slack does not decide. Lean proves that they are then within 10^-12, which is what the rule allows. A program with finer bounds would give a score here.

How often this happened:

| Questions | Scores asked | Left open | |
|---|---|---|---|
| real rain, [real.py](real.py) | 1,440 | **0** | and 0 of 240 areas |
| `examples.py`, with shapes of all sizes | 708 | 59 | 6 of them at an edge, by a scale that was made for it; all others have a shape above 10,001 |
| `against_reference.py`, 8,000 questions | 11,607 | 1,189 | the second program: 0. 162 of them have a shape up to 10,000, and there H is at an edge by a scale that the maker chose |

The real rain is that of CHIRPS at one cell of each of six places in India, in July of 1981 to 2024, as [stored](../../experiments/coverage/images/runs/6/found.json) for rule 7. Asked are 3 to 30 July and each of its four weeks, for the seasons 2001 to 2024 against all years before. The shapes are from 1.05 to 25.6. Six cells are no estimate for India.

## Files

| | |
|---|---|
| [asking_spec.ml](asking_spec.ml), [limits_spec.ml](limits_spec.ml), [bounds_spec.ml](bounds_spec.ml), [gamma_spec.ml](gamma_spec.ml), [area_spec.ml](area_spec.ml), [question_spec.ml](question_spec.ml) | the definition: the question and its line, the refusals, the bounds, the score with its reasons, the mean over the cells, and the answer. It is also the code |
| [index.ml](index.ml), [run.ml](run.ml) | the name by which the reused program asks for an answer; and what opens files and writes, which is not proved |
| [plain_limits.ml](plain_limits.ml), [plain_gamma.ml](plain_gamma.ml), [plain_area.ml](plain_area.ml), [rule_plain.ml](rule_plain.ml) | the second statement: the refusals, the score, the area, and the answer |
| [proved_spec.ml](proved_spec.ml) | four sentences about the index that Lean proves and Vox uses |
| [format_laws.ml](format_laws.ml), [limits_laws.ml](limits_laws.ml), [search_laws.ml](search_laws.ml), [gamma_laws.ml](gamma_laws.ml), [area_laws.ml](area_laws.ml), [rule_laws.ml](rule_laws.ml), [one_laws.ml](one_laws.ml), [only_laws.ml](only_laws.ml) | that both say the same, and that one answer is right |
| [turned_laws.ml](turned_laws.ml), [reader_laws.ml](reader_laws.ml) | the laws for a reader |
| [lean/](lean/) | `Asked.lean` says what is proved of the real functions. `Rain`, `Bell`, `Series`, `Height`, `Shape`, `Closing` and `Reader` prove it, with four files of [native/spei](../spei/README.md) and one of [native/gamma](../gamma/README.md). `translate.py` writes the definitions in Lean, and `check.py` runs the check. `Said.txt` has what Lean has read |
| [build.sh](build.sh), [marks.py](marks.py), [said.txt](said.txt) | the checks, and the contract written out once more |
| [model.py](model.py), [examples.py](examples.py), [effects.py](effects.py), [wide.py](wide.py), [real.py](real.py), [runner_test.py](runner_test.py), [long_lines.py](long_lines.py), [against_reference.py](against_reference.py), [breaks.py](breaks.py) | tests |
| [PLAN.md](PLAN.md) | how this was planned, from before the first proof |

## Proved in Vox

**The program** (`contract` in [build.sh](build.sh)). For each file it gives one line for each line, and each is right by the second statement for the line in its place. All proved code is total: it ends and raises nothing, as long as there is memory and stack. What ties the program that runs to this is the type of `Program.next`, which [run.ml](run.ml) asks for one line after the other and which `said.txt` has in full: the lines from a place on are the one that it gives and then those from the later place on, which is further on in the input, and it ends only where no line is left. `Program.first` is the start of the input. The loop in `run.ml` that asks it and writes each line is read and tested, and not proved.

**There is always an answer** (`reasons_are`, `only_when_open`). A question that is not refused has a score, or one of the reasons 1 to 4 when the counts of the years ask for it, or reason 5 when `no_shape` or `some_open` of [bounds_spec.ml](bounds_spec.ml) holds. So a program that leaves more open does not pass.

**The format** (`written_is_read`, `read_is_written`). A question is read from a line exactly when the line is written for it.

**The second statement** says the rule in another way:

| | Definition | Second statement |
|---|---|---|
| a total | the days are taken in one pass | each day of the window is looked for in the list |
| reason 4 | the smallest and the largest wet total are equal | no two wet ones differ |
| the index | halving between -6 and 6 | the edge of k is reached, and that of k + 1 is missed |
| reason 5 | the halving meets an edge that is neither | there is such an edge from -6 to 6 |
| the area | a list of answers, and three sums of it | the values of the answer, cell by cell |
| refusals | what is in its range | what is outside |

**One answer only** (`no_other`, `no_other_values`). Two answers that are right for a line are equal. This law and four of the next ones each take one sentence from Lean, and have it as an argument.

**For a reader**, in plain comparisons, and for lists of each length that is not refused:

| Law | | From Lean |
|---|---|---|
| `reasons_are`, `reason_4_is` | which reason is given, exactly when: by the numbers of past windows, of those that are there and of the wet ones, and for 4 when each past total is 0 or the largest one | |
| `order_of_years` | the past years in another order: the same answer, also for an area and for a refusal | |
| `more_rain` | the same past totals and at least as much rain in the window: the score is not smaller | `is_more` |
| `one_dry_year` | one dry past year more: the score is not smaller, of a wet window and of a dry one | `is_dry` |
| `common_factor` | all rains times the same whole number: the same score | `is_times` |
| `cells_are_alone` | the score and the reason of a cell are those that the program gives to the question of section 2 about this cell alone, with the weight 1 and the scale `fine` / 1 | `is_one` |
| `cells_have_theirs` | they are also right by the second statement for that question | |
| `area_reasons_are` | which reason an area has, exactly when: 3 when some cell has reason 5, else 1 when K is 0, else 2 when `short` is none and K is less than the weight of all cells, else 0 | |
| `mean_is` | with S the sum of weight · score, K is the sum of the weights of the cells with a score, and the mean m has m - 1/2 ≤ S · `a` / (K · `fine` · `b`) < m + 1/2 | |
| `weight_behind` | K is from 0 to the weight of all cells. A mean has a K of 1 or more, all of the weight with `short` = none, and no cell with reason 5. Without a mean the reason is 3, or 1 with K = 0, or 2 with `short` = none and a K below all of the weight | |
| `mean_between` | the mean is between the smallest and the largest score, but for the rounding | |
| `refusals_are` | which question is refused, exactly when, and by which name: the numbers and the order of all seven names stand there in full. Each other question gets 0 and an answer with a reason | |
| `years_are_told` | the last two numbers of a score are, with each reason, the number of past windows whose total is there and the number of those with rain | |
| `cell_alone_is` | the question about a cell alone, field by field: `least`, the windows and the days of the area, the rain of this cell, the weight 1 and the scale `fine` / 1 | |
| `window_in_two` | a window cut in two: its total is the sum of the totals of both parts, and it is missing exactly when that of a part is | |
| `a_cell_more` | on a day that is the only one of the list, one cell more adds its weight times its rain to the total, and there is no total when its rain is missing. A day without cells has the total 0 | |

The laws of the rain ask that both questions have a score. If one of the two is left open or refused, they say nothing.

The last five have their proofs in the contract itself. They use words of the second statement, such as `known_years`, `rain_in_all`, `bad_window` and `bad_day`. What a day in a list with other days gets is said by these words and not by `a_cell_more`.

## Proved in Lean

The statements are in [Asked.lean](lean/Asked.lean): `gamma` of the rule over the real numbers of Mathlib, for the totals of the past windows, the total of the window and a scale. Logarithm, root and integrals are Mathlib's.

| Theorem | |
|---|---|
| `question_right` | what the premise `is_question` says: a and b from 1 to 10^9, totals from 0 to 10^24, at most 200, and two wet ones that differ |
| `normal_right`, `gamma_right` | N and G of the rule are the distributions `gaussianReal` and `gammaMeasure` of Mathlib. The shape is above 0 and is the root that the rule asks for. For each H from 0 to 1 there is exactly one z |
| `answer_right` | an answer with reason 0 is nearest(z · a / b) for the z with N(z) = H. With any other number the reason is 5, and then the shape is below 1 or above 10,000 with rain in the window, or some N(e) is within 10^-12 of H |
| `one_right`, `more_right`, `dry_right`, `times_right` | one answer; more rain, one dry year more, and a common factor |
| `vox_right` | the four sentences of [proved_spec.ml](proved_spec.ml) are true for all numbers and lists. That is what Vox takes |

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

**What Vox and Lean speak of is the same by one source.** `translate.py` writes [curve_spec.ml](../spei/curve_spec.ml), [bounds_spec.ml](bounds_spec.ml) and [proved_spec.ml](proved_spec.ml) in Lean from the syntax tree of the compiler. `build.sh` has the checksums of these files, of the statements and of the proofs for which the check passed. [Said.txt](lean/Said.txt) has what the theorems, the statements and the translated definitions say as Lean has read them, without notations and with the full names. It was read beside the files that it comes from, and `lean/check.py` refuses any other text. `for_lean` in `build.sh` says that each question with a score or with reason 5 meets the premises, and that what is given for it is an answer in the sense of `is_answer`, where the theorems begin.

**No theorem spans both systems.** That the score in the file is the one of the rule follows for a reader who believes that a definition of Vox and its translation mean the same, and who has read `Asked.lean` against the rule, [plain_gamma.ml](plain_gamma.ml), [plain_area.ml](plain_area.ml), [plain_limits.ml](plain_limits.ml), [rule_plain.ml](rule_plain.ml), [asking_spec.ml](asking_spec.ml), and the contract in [build.sh](build.sh), with the words that these take from [plain_range.ml](../image_scores/plain_range.ml), [plain_rain.ml](../image_scores/plain_rain.ml), [plain_cells.ml](../image_scores/plain_cells.ml), [asked_spec.ml](../image_scores/asked_spec.ml), [plain.ml](../watershed_texts/plain.ml), [common_plain.ml](../images/common_plain.ml), [text_laws.ml](../watershed_texts/text_laws.ml) and [whole_laws.ml](../watershed_texts/whole_laws.ml).

## The conditions are met

`premises.ml` has questions that are not refused and have none of the reasons 1 to 4: one with any rain in the window, the same with a dry year more, with twice the rain, and as an area. What is given for them is a score or reason 5. That it is a score is seen by running the program and is no law.

`words.ml` and `letters.ml` have an equation for each of the 237 words of the format, of the second statement and of the laws, and `marks.py` holds each against the text of its definition. The equations were written by a script from the definitions. `marks.py` is that of native/spei with one change: a law of Lean may be a type.

**What the statements are read as.** [said.txt](said.txt) is what the compiler reads in all statements of `contract.ml`, with every name in full. It has the 19 types that they reach, all types and laws of `program.ml`, the names of the 159 words, and checksums of the statements of `contract.ml` and `premises.ml`, of the equations and of the definitions of all words. [said.py](../said.py) makes it anew in each build and compares it with the text that is kept here. So when a statement, a type or a word gets another meaning, the build stops, however the change is written. Six words with a star are an exception: their definitions are neither in it nor in its checksums. Four of them are those of `bounds_spec.ml`. `build.sh` has the checksum of this file, and Lean says what they mean. For the answer to a line and to a question `right_values`, `no_other_values`, `right_for_it` and `no_other_for_it` say what they are. One word has no equation and stands there with its definition: `code_of`, which is a step on trust. After a wanted change the new text is `native/build/rain_scores/said.txt`, and `said_whole.txt` beside it has in full what the checksums stand for.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones, which takes a character as its number; Lean and Mathlib; `translate.py` with [vox2lean.py](../lean/vox2lean.py), and that a definition and its translation mean the same; that who has `vox_right` in Lean may give it to Vox as an argument; and [run.ml](run.ml), with a checksum of the text that was read and tested.

Nothing here says that the rule is right, or that both statements read it right.

## Tested only

- `examples.py`: 442 questions with answers written by hand, and 1,166 more, answered by `model.py`: the rule once more with 50 digits, by the same author. By hand are the examples of the rule, 197 dry years with 3 wet ones, 200 years of which the last or the first decides, 1,000 cells of which the last decides, weights in the millions for an area and for one score of two cells, scales for the cells of 1, 37, 100, 500 and 1,000, both ends of each range, each two refusals at once for both questions, and scales that put an edge 10^-10 beside H.
- `effects.py` changes each of 168 words of four questions alone. Each leads to another answer, but for `spread` and `flat`.
- `wide.py` proves and builds the program with a slack that is 10^11 times as wide. Reason 5 then comes exactly where H is so near to an edge by `model.py`. This is how the way to reason 5 and to reason 3 of an area is tested. No proof of Vox has the slack in it. Lean holds it from below, and `answer_right` from above.
- `real.py`: the 1,440 scores and 240 areas above, compared with `model.py`.
- `lean/check.py` works out the translated definitions for 14 examples and for 300 made-up questions with the answers of the program: the index is an answer and its neighbours are none.
- `long_lines.py`: a score of 84,005 days with 200 past windows of 366 days, a score of 1,000 cells, an area of 1,000 cells with 200 years, and the smallest shape. The right answers there come from `model.py`, by the same author, and not from a calculation by hand. By hand, in `examples.py`, are simpler questions of the same size: 84,005 days, and 1,000 cells of which the last decides or which have no rain with 200 past windows.
- `runner_test.py`: bytes, files, pipes, names, signals, a full disk and a full stack.
- `against_reference.py SEED COUNT`, of which `build.sh` makes a run with 400 fixed questions, compares the program with [the second program](../../reference/image_scores/README.md), which another author wrote from the words of the rule. 2,000 questions with each of the seeds 10, 11, 12 and 13: none of the 8,000 differs, but for reason 5, which is taken as right only where the rule allows it. **For an area this is done in two steps**, as that program has only the mean of section 2b, for `deviation`. It is asked for the score of each cell alone. Then it gets the scores of the proved program as a question of section 2b with the same scores, and its mean, reason and K are compared: 3,396 areas, 2,204 of them with a mean. Reason 3 of an area, which section 2b does not have, is worked out in `against_reference.py` only, by the author of the proof.
- `every_change.py rain_scores` of [native](../every_change.py) makes 718 small changes in `model.py` and looks whether an answer by hand finds them. 72 are not found. 35 of them move the precision of its series, or the end of a range where a series is cut, or the shapes from which it gives up. 18 are in the search for the index: they begin it further out, take an edge that is exactly H, or change the note of the nearest edge. 19 alter no answer that we could think of, as another condition holds there too. 9 more took longer than 15 s or more than 2 GB and were stopped, so no answer has refused them. All 9 are in the halving of the search, which then does not get shorter.
- `breaks.py` plants 193 mistakes and settings, and each is refused where it should be. In no case did the solver give up. 3 more changes are no mistake and are accepted.

| Kind | | Refused by |
|---|---|---|
| in the definition, which is the code | 31 | a proof in a law |
| in the second statement, which then says less | 19 | a law |
| in both alike, or in the format | 39 | `words.ml`, and `examples.py` by an answer that is written by hand. 14 of them are refused in a statement of `refusals_are`, `years_are_told`, `cell_alone_is`, `window_in_two` or `a_cell_more`, with a counterexample, while all other laws hold. A weight that counts at most a million in a total is also found by the 400 questions of the second program. 18 of the others add a condition that the rule does not have, such as a cap or a least share of wet years; one of these, a smaller range of `fine`, is refused by `refusals_are` too. 9 of these are changes of an area for which the other laws are changed along, and each of the 9 also ends in a law for a reader |
| in the bounds and in the sentences for Vox | 25 | a proof in Lean |
| in the statements for Lean, with proofs that fit: a notation behind `//-`, a name of its own in the place of a real one, a statement that says less | 3 | `lean/check.py`, by `lean/Said.txt` |
| an unpacked Mathlib that was made for other imports | 3 | `check.py`, before it uses the copy |
| in `run.ml` | 6 | `runner_test.py` |
| in the statements, or in a type or a word of them, so that they say less or could | 20 | `marks.py` or `said.py`. All proofs hold |
| steps on trust, laws that are false or say less, names hidden, a changed file of another folder or of Lean, emptied tests, a changed second program, another compiler, solver or interpreter | 47 | `build.sh` |

That a proof fails does not show that a score would be wrong. The proved errors are far larger than the true ones, so Lean refuses also changes that no question would show.

**A misreading that is everywhere alike**, so in both statements, `words.ml` and `model.py`, passes Vox unless a law for a reader stands against it. Then only an answer by hand, Lean or the second program can show it, and each of them sees only a part: an answer by hand its own question, Lean the index and its bounds and not the totals, counts, reasons and refusals, and the second program the questions that its maker thought of. The format is shared by both statements, so no law refuses a line that is read otherwise by both, such as `short` turned round or other first numbers for the two questions. `words.ml` and the answers by hand do.

## Speed

On a Mac mini (arm64) with other work on it: 17 ms for a score with 44 past years at a scale of 100 or 1,000, 41 ms with 200 years, and 0.26 s for a shape near 10,000. An area of 1,000 cells with 200 years takes 41 s. 84,005 days with 200 windows of 366 days take 0.3 s.

## How the words were read

- `spread` and `flat` belong to section 2 as a whole, so a line for `gamma` has them too. Section 5 has neither.
- For `least` the wet years count, and the answer has both numbers also with a reason.
- *Scale* of an area holds `a`, `b` and `fine`, and all three come last.
- The reason 3 of an area comes before the others, also when no cell has a score.

## Reused, without a changed line

`asked_spec`, `range_spec`, `rain_spec`, `cells_spec` and nine files of statements and laws of [native/image_scores](../image_scores/README.md); `curve_spec` and four files of Lean of [native/spei](../spei/README.md); `Gamma.lean` of [native/gamma](../gamma/README.md); common files of [native/images](../images/README.md); the reader and writer of lines of [native/watershed_texts](../watershed_texts/README.md); `real_spec`, `walk_spec` and `maps_spec` of [native/zones](../zones/README.md); and `vox2lean.py`, `look.py` and `Look.lean` of [native/lean](../lean/). `build.sh` or `check.py` has a checksum for each.
