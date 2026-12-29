# Figures in the text of the watershed and tehsil reports

The [rule](../../experiments/coverage/report_texts/rule_1.md) in Vox, sections 1 to 13, from the bytes of a file to the bytes given out. All ten questions are one program. These are what the [boundary](../../experiments/coverage/report_texts/boundary_1.md) leaves open of the entries 295, 296, 298 and 302 to 316 of the catalogue. Section 14 is for readers of the figures and is not here.

```
native/watershed_texts/build.sh             # proves everything but what Lean has, links the runner and tests it
native/watershed_texts/build.sh lean        # that, and pi and the logarithms in Lean, which needs 3 GB for a while
python3 -I native/watershed_texts/breaks.py # deliberate mistakes, two at a time, also those for Lean
```

The first takes about 5 minutes, of which the proofs are 86 s, the second about a minute more. The mistakes take about two hours, and need the first to have ended well. Nothing is fetched.

Two sections speak of real numbers. **Without the word `lean`, `build.sh` does not prove** that pi lies between the two bounds of section 4, nor what the logarithms of section 7 mean; it says so at its end. It then has the checksum of `numbers_spec.ml`, the text for which Lean proved both, and a test of the digits. Everything else is proved by Vox each time.

**What is missing.** `M` is a mark and no number, in the types too: a value is `None` or `Some v`, and `v` can be -1,000,000,000,000 like any other number. In files it is the letter M. A figure is a value and a reason: 0 known, 1 no layer, 2 no line, 3 differ, 4 blank, 5 no answer.

## Input and output

`native/build/watershed_texts/watershed_texts IN OUT` writes one line for each line of IN. A line is one question. Words stand between blanks, tabs or returns. A number is a minus or none and then digits, of any size; `M` is the capital letter alone. A **cell** is two words, its value and its reason: `57 0`, or `M 4`. So is each figure of an answer.

| First word | Section | Then |
|---|---|---|
| `3` | 3 | `op limit c d edge gaps there n`, n cells. `there` is 0 for an absent list, and n is 0 then |
| `4` | 4 | the cells P and A |
| `5` | 5 | `axis`, four cells: longitude and latitude of the centre, then of the place |
| `6` | 6 | `least top there n`, n cells |
| `7` | 7 | `on limit n m`, n cells of the watershed, m of the tehsil. Both have to be 5 |
| `8` | 8 | `op limit n`, the cell of the whole, n cells |
| `9` | 9 | `weeks edge gaps limit ratio on n`, n times four cells |
| `10` | 10 | `zero flat`, the cells of balance, trend, aquifer and stage |
| `11` | 11 | `w filled years W F Y S`, the W · F · Y cells: column by column, in each year by year, in each watershed by watershed. Then S sums, each `k` and k numbers of columns |
| `12` | 12 | `unknown W F P`, F kinds (0 `one`, 1 `any`), P patterns, W watersheds |
| `120` | 12 | `unknown W`, W watersheds: the same with the published table |

`op` is 1 `=`, 2 `≠`, 3 `>`, 4 `<`, 5 `≥`, 6 `≤`. The other arguments are 0 for the first name in the rule and 1 for the second: `edge` at_least, above; `gaps` strict, skip; `axis` centre, single; `on` of section 7 distance, divergence, and of section 9 percent, amount; `ratio` sums, years; `zero` plus, own; `flat` falling, own; `filled` nonzero, known; `years` own, common; `unknown` open, fails.

A pattern is `counted n` and n times `figure op a b`, for the limit a / b. A watershed has for each figure of the kind `one` three words, `a b reason`, or `M M reason`; for one of the kind `any` `0 reason` when it is absent, or `1 n` and n times three words.

The answer is 0 and then:

| Section | |
|---|---|
| 3 | the figures n, k, h, share, enough |
| 4, 5 | one figure |
| 6 | four figures: features, large ones, missing ones, `cut`. Then the chosen places |
| 7 | the figure *differ*, and for each list three figures: largest, second, how many. *Differ* could have the reason 6, see below |
| 8 | the figures sum, alert, rest, over, the share of each part, that of the sum, that of the rest |
| 9 | the years in no group. For the drought years, then the other years: how many, and mean of a, sign, mean of b, part, drop, each a figure and the number of years that it uses. Then the figures less, strong, percent, harder |
| 10 | the figures state and extraction |
| 11 | for each column its year and its figure. Then a figure for each sum |
| 12 | for each watershed: for each pattern a figure and how many conditions hold; the intensity; how many are unknown |

**Refusals** are one number alone, the first that holds: 2 no question, 11 *Argument*, 12 *Size*, 13 *Range*.

Example 9.6 is `9 5 0 0 200 0 0 2 8 0 0 0 100 0 50 0 0 0 0 0 200 0 120 0`.

The program prints `done` and ends with 0, also when questions were refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, a reader of OUT goes away, the stack is full or anything else fails. A signal to stop ends it as the system does, and so does a want of memory. `-` is a file with this name. OUT is opened when all its lines are there. After a full disk it can be there in part. IN and OUT can be one file, and then a failure to write loses the input.

## Files

| | |
|---|---|
| `word_spec`, `cell_spec`, `numbers_spec`, one `_spec` for each section, `question_spec`, `text_spec` | the definition. Most of it is also the code |
| `sorting`, `index`, `scan`, `writing`, `program` | code that does the same faster: features sorted by merging, words read from the end of a line, small numbers written with machine numbers, line after line |
| `plain`, one `_plain` for each section, `rule_plain` | the second statement, about the words of a line and the values of its answer. The first half of `whole_laws` and parts of `text_laws` say it for characters |
| the `_laws` files | that both say the same, and that the second allows one answer |
| [lean/](lean) | what [numbers_spec.ml](numbers_spec.ml) means over the real numbers: [Asked.lean](lean/Asked.lean) states it, [Logarithms.lean](lean/Logarithms.lean) proves it, [check.py](lean/check.py) looks at both |
| [build.sh](build.sh) | the checks, and the contract written out once more |
| `model.py`, `examples.py`, `effects.py`, `runner_test.py`, `marks.py`, `breaks.py` | tests, and what looks at the proofs |
| [run.ml](run.ml) | opens files and writes, not proved |

## Proved

**One contract**, `contract` in [build.sh](build.sh), for every input, accepted or refused, without a condition on it. The lines that the program gives, one after the other until there is none, are those of the definition, and each is right by the second statement (`line_right`) for the line of the input in its place. The input is cut into lines without a loss. All proved code is total: it ends and raises nothing, as long as there is memory and stack.

**The second statement** uses no function of the definition but one, `verdict` of section 7, and of its types only that of a word. Each number is named by its place in the line.

| | Definition | Second statement |
|---|---|---|
| rounding | a division | an inequality on both sides, in which a half goes up |
| conditions | six cases by the sign | which signs allow smaller, equal, larger |
| compactness | the largest number by halving steps | k fits with a pi that is too large, k + 1 does not with one that is too small |
| side | nested cases | which numbers have north, south, east, west in their names |
| largest features | the large ones put in order | the j-th has exactly j - 1 in front of it |
| part with `years` | a fraction added year by year | all over one shared divisor |
| latest year | a search from the end | it can be the year, and none behind it can |
| patterns | states, and the first missing one | what meets the limit, what is left open, by places |
| published table | a list of numbers | figure by figure, areas as hectares times 10^8 |

**One answer only** (`no_other`): two lists of lines that are right by the second statement for one input are equal, character by character, refusals included. The ways to cut an input into lines and a line into words are the only ones too.

**What the words mean.** `words.ml` and `letters.ml`, which `build.sh` writes, have an equation for all arguments of each word of the second statement, from the word at a place up to `line_right`. The limits, the order of the refusals and the places of the numbers are in them, so a limit that is wrong in the definition and in the second statement alike ends the build, as long as `build.sh` is not changed too. No word is held by an example. `marks.py` takes the names from the syntax tree of the compiler and looks that each of the 267 has its equation, with the parameters, the types and the text of its definition and nothing beside it; that an equation names no word without one, but for `Question_spec.reply`, the answer of the definition, which `right_values` and `no_other_values` hold; and that no type has a condition.

**The types** carry no condition: `build.sh` makes each of them from any parts. **The conditions of the laws** are met by inputs of any size: right lines exist for each list of lines, also the empty one, a cut for each input, a figure at each place, and a compactness for each P and A in their ranges (`premises.ml`).

**The mark** (`mark_or_number`): the value of a figure is missing when it has a reason, and otherwise it is there, whatever number it is.

**Section 4** (`one_compactness`): for each P from 0 to 10^10 and each A from 1 on exactly one number fits both bounds, so the program never has to refuse for want of digits. Vox proves this from the two bounds, 51 digits each: two fractions so near to pi would need larger terms than P and A allow. Lean proves `pi_between`, that pi lies between the bounds, by sines of rounded arguments, and `round_right`, that the number is the one of the rule: the largest k with (2k - 1)² π A ≤ 100 P², which is R(10 P, 2 √(π A)).

**Section 7.** The logarithms are kept as whole numbers in units of 10^-120. For two lists of five shares in their ranges, not all 0, and each limit Lean proves of `verdict`: 1 only when D is above the limit, 0 only when it is below, and 2, the doubt, only when the two are less than 10^-109 apart (`verdict_one`, `verdict_zero`, `verdict_near`). With a limit of 0 no logarithm is used, and `differ_at_zero` says why: D > 0 exactly when the shares differ. In the doubt *differ* is `M` with reason 6, which no other figure has. The rule shows that D is never equal to the limit, but not that it is never so near, and neither do we. No run had it.

**Section 12.** `published_table` in `build.sh` says all 83 numbers of the table once more, as a caller would write them. `examples.py` reads the table out of `rule_1.md` and compares it with its own, and that with the program at each limit. The table of the caller goes through the same code.

This does not say that the one answer is the right one. Where both statements and `build.sh` misread the rule in one way, no proof fails, and only the examples can show it.

**Shared by both statements**: `verdict`, which Lean holds; the type of a word; `cut` and `lines_from`, whose results a law fixes; the character at a place; whole numbers and lists of Vox. Alike in both, though in other words, are the order of the numbers in a line, the limits and the order of the reasons.

## Tested only

- [run.ml](run.ml): no proof speaks of it. It is tested and read, and its checksum in `build.sh` only shows that it is the text that was read. `runner_test.py`, 446 checks, compares OUT byte for byte: one file for IN and OUT, pipes, a full disk, standard error closed, links, IN or OUT named `-`, signals, a full stack, 300,000,000 blanks, 130,000,000 empty lines with an answer of 260 MB, 105 MB of answers with 1,000,000 places each, each of the 256 bytes in four places of a line, 41 names for IN and for OUT, an empty environment, and each word that stands in the program as the name of a setting.
- Large questions there, in mixed order and with gaps: 1,000,000 and 6,054,000 members, 1,000,000 features with a `top` of 999,999 and of 1,000,000, 2,000,000 cells of section 11, 100,000 watersheds with the published table, and 100 patterns with 20 conditions on 1,000 figures with numbers of 300 digits. They take up to 1.8 GB and some seconds. `BIG=1` asks for 10,000,000 members, takes more than 3 GB, and was not run. The limits of section 11 together, 200,000,000 cells, were not run either.
- `examples.py`: all examples of the rule; each input of each section missing alone, for each reason; each limit with the value at it and the one beyond, but for the two lengths of 1,000,000 and more; `M`, `0.0` and `m` in place of each argument and each length; the two reasons of each pair of neighbours in one question; 60,000 questions made by chance, in which `model.py`, the rule once more in Python by the same author, gives the same answers. It finds slips and no wrong reading.
- Also in `examples.py`, the ends of each range: the first two and the last two values of each number and length in questions whose two answers have to differ, 698 of them. The exceptions, for which the two answers are the same or that are elsewhere: the two largest areas of section 4, which no perimeter tells apart; limits of section 7 above 832 for the distance and 693 for the divergence, as D is at most ln 2; the balance of section 10, of which the sign counts; `top` and the features, whose ends are in `runner_test.py`; and the 10,000,000 members.
- And 87 questions so near to a limit that 18 digits do not decide them, for pi on both sides and for the logarithms on both sides, found by a search. `model.py` works out pi by itself (Machin's sum) and logarithms with 150 digits, and `examples.py` looks that its pi lies between the two bounds in `numbers_spec.ml`. So the bounds and the first digits of the logarithms are held without Lean too, by a test. That the error of the logarithms is within its bound is held by Lean alone: a question that shows a wrong bound would have to be nearer to the limit than 10^-109.
- `effects.py` changes each word of 16 questions alone. Every one leads to another answer but those listed there with the reason.
- `breaks.py` plants 387 mistakes, one at a time, and 6 changes that say the same and have to pass. A proof fails for 105 in the definition, which is also the code, for 14 in the code alone and for 27 that make the second statement weaker. For 30 made in the definition, the second statement and the laws alike the laws hold, and what `build.sh` writes out fails, and so do the examples for all but two: a limit of 20,000,000 members, and an error bound of 0 for the logarithms. The tests find 46 in `run.ml` and 59 in the definition or the code, 15 of these at the end of a range. `build.sh` refuses 69 changes of the proofs, tools and files. 21 runs are of settings and old files, with the lines against them and without. 16 are in the part for Lean. That a proof fails for a mistake does not show that it would for another one. The solver has a limit, and on a machine with much other work a law that holds can fail at it: in one full run the law for `strong at the limit, in both` did, and run alone it held. So a failed proof here can also be such a one, and is no sign that a law is false.
- `against_reference.py` asks the same questions of a program that another author wrote from the rule alone ([reference/report_texts](../../reference/report_texts/README_1.md)). About 61,600 made-up questions, 6,000 for each section and the published table besides: no answer differs. Each of 50 mistakes planted in that program is seen in about 5,100 questions. A limit that is changed there changes the questions too, so limits are held only by the unchanged program: 100 parts are answered and 101 refused by both. `build.sh` does not run it.
- The speed: a question with logarithms takes 8 to 23 ms, one without less than 0.1 ms.

## How the rule was read

- **Half a mark** in a fraction of section 12, such as `M 1 0`, is *Range*, as is a mark with reason 0.
- **A list of columns** in section 11: a number twice or out of range is *Argument*, and an empty list *Size*. The rule puts the columns among the arguments and their number among the sizes, and the section has both in one sentence.
- **What is no question.** Section 13 has no answer for a line of a wrong form. Here it is 2, for each line that is in none of the formats above: `there` other than 0 and 1, a list that is absent and has members, a number of cells, of watersheds, of columns or of patterns that is no number or below 0, a kind other than 0 and 1, and words too many or too few. A number of 0 is a form, so `F` = 0 or `W` = 0 in section 11 is *Size*, or *Argument* for `w`.
- **Other words**, such as `7.0` or `m`: *Argument* in place of an argument and *Range* in place of a cell. In place of a number that says how the line goes on they make it no question.
- **A doubt in section 7** has a reason of its own, 6. The rule names none, since it decides over the real numbers.
- **The number of patterns** is a length, so 101 patterns are *Size* although the table is an argument.
- **Section 9, part with `years`**: the mean of b / a is rounded once, after the exact fractions are added.
- **Section 6, `cut`** is 0 when no feature is chosen.

No sentence of the rule was found to contradict another.

## What was taken from other folders

- The array library of Vox, and `real_spec`, `walk_spec` and `maps_spec` of [native/zones](../zones), as they are, for the number of a character. `build.sh` holds their checksums. [zones/lean/translate.py](../zones/lean/translate.py) writes `numbers_spec.ml` in Lean.
- By copying and changing the text: `scan`, `text_laws`, `same_laws`, `run.ml`, `marks.py` and the form of `build.sh` and `breaks.py` from [native/village_texts](../village_texts), whose `marks.py` compares the equations with the definitions, [native/village_records](../village_records) and [native/report_indicators](../report_indicators), and `Look.lean`, `check.py` and the sines from [native/places/lean](../places/lean). Their readers and writers take -1,000,000,000,000 for the mark, so the reader has a word of its own for the letter M here, and the writer too.
- Not taken: the cells and figures of these two folders, for the same reason. `Levels`, `Mode` and the sorting of [native/library](../library): they work on arrays of machine numbers, and the numbers here have no bound, or go to 10^300. The largest features need the place beside the area. The logarithm has no model there.

## Not said

- Whether a cell is right: how a layer is read, how a trend, an area or a class is worked out is for other programs, or for nobody yet.
- Whether a limit, or a choice of an argument, is a good one. The arguments that the rule marks as choices are all arguments here. Fixed, as the rule has them, are: falling water bodies count only when known (3), the cut at 0 with `over` beside it (8), sign 0 for a mean of 0 and years without drought as other years (9), class 4 without an answer (10), and that two villages can meet the two conditions on castes and tribes (12).
- The wording of the reports. The program was not run on the project's data, nor beside the project's code.
- Stack and memory, of which no proof speaks.
