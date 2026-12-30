# The engine of the patterns: from the stored cells to the patterns of a tehsil

Section 5 of the [rule](../../experiments/coverage/chains/rule_3.md) in Vox, entry 315 of the catalogue: which patterns, such as drought or low yield, hold in each watershed of a tehsil, how many hold there, and which are patterns of the tehsil. One question has the cells of the layers, the names of the classes, the lists of villages, the figures that are wanted, and the table of the patterns as data. So it stays right when somebody adds a pattern. No step is left to the caller, and nothing is rounded: each figure goes to its conditions as an exact fraction.

```
native/pattern_engine/build.sh                  # proves everything, links the runner and tests it
python3 -I native/pattern_engine/breaks.py      # deliberate mistakes, two at a time or POOL, or one kind: breaks.py LOOSE
```

## Input and output

`native/build/pattern_engine/pattern_engine IN OUT`. Each line of IN is one question: whole numbers, or `M`, with blanks between them. OUT has one line for each.

`5 315 W unknown unrated crit C N V F P`, and behind it

| How many | Each |
|---|---|
| C columns | how many years a row has, then for each of the W watersheds its row: a value and a reason for each year |
| N columns of names | for each watershed `0 reason`, or `1 k` and k characters by their numbers in Unicode. With W = 0 they have no words |
| the lists of villages, once | `0` for no layer, or `1`, how many lines, and each line: `watershed M` for a blank one, or `watershed n` and n villages |
| V layers of amounts | `0` for no layer, or `1`, how many lines, and each line: `village amount`, the amount `M` when it is blank |
| F figures | `kind gaps extra n` and n numbers of columns, counted from 1 |
| P patterns | `counted n` and n conditions `figure op above below`: the figure, compared with above / below |

A cell is two words, a value and a reason: `7 0`, or `M` and why it is missing, 1 no layer, 2 no line, 3 differ, 4 blank, 5 no answer.

| Word | |
|---|---|
| `unknown` | 0 `open`, 1 `fails` |
| `unrated` | 0 `stressed`, 1 `blank`: with 1 the class "not assessed" is a blank cell |
| `gaps` | 0 `strict`, 1 `skip` |
| `kind` | 1 mean, 2 trend, 3 part, 4 total, 5 years, 6 there, 7 name, 8 village |
| `extra` | the limit of `years`; the table of `name`, 0 `aquifer` or 1 `groundwater`; 0 for the others |
| `op` | 1 =, 2 ≠, 3 >, 4 <, 5 ≥, 6 ≤ |

The answer is 0; then for each watershed three numbers for each pattern, its state 1, 0 or `M`, the reason, and how many of its conditions hold; then its intensity and how many of the patterns that count are unknown. Behind all watersheds stand three numbers for each pattern: in how many watersheds it holds, in how many it is unknown, and 1 when it is a pattern of the tehsil, else 0.

A question that is refused has one number alone: 2 no question, 11 *Argument*, 12 *Size*, 13 *Range*, the first that holds.

One watershed, one column of one year with 7, its mean, and one pattern that asks whether it is above 6:

```
5 315 1 0 0 384145882 1 0 0 1 1 1 7 0 0 1 1 0 1 1 1 1 1 3 6 1
0 1 0 1 1 0 1 0 1
```

The published table of 13 figures and 8 patterns stands in [examples.py](examples.py), as `FIGURES` and `PATTERNS`.

**What the caller does.** It turns decimals into whole units and writes the limits in the same units: a value of a column is from -10^14 to 10^14, and 30 ha is 3,000,000,000 cm². It gives each layer its lines, and says for a cell without a value why there is none.

`done`, the exit codes 0, 1 and 3, and all that concerns files are those of native/watershed_texts: [run.ml](run.ml) is the same text but for the name.

## Proved

**The program** (`contract` in [build.sh](build.sh)). For each file it gives one line for each line, and each is right by the second statement for the line in its place. All proved code is total. Numbers are of any size.

**One answer only** (`no_other`, `no_other_values`). Two answers that are right for a line are equal, those that refuse too.

**The second statement** ([lines_plain.ml](lines_plain.ml), [patterns_plain.ml](patterns_plain.ml), [rule_plain.ml](rule_plain.ml)) says every state, reason and number by places of the line, and uses neither the reader nor a name of the definition:

| | Definition | Second statement |
|---|---|---|
| a total of several columns | the rows are joined to one list of pairs | sums over the columns of sums over places |
| years | a test for each year is a cell of the next total | a count of the years whose sum is known and reaches the limit |
| the list of a watershed | the bags of its key, all the same | the place of its first line, and no line for it that says something else |
| the amount of a village | the amounts of its key, all the same | the place of its first line, and no line for it that says something else |
| the villages of a list | each different one once, in the order in which they first come | every entry from 1 on; one that comes twice does no harm |
| a pattern | a list of states | whether one fails, the first reason, and how many are fulfilled |
| the tehsil | a pass through the figures of all watersheds | counts over the watersheds; that a pattern holds somewhere is said without the count |
| refusals | what is in its range | what is outside |

The code looks up lists and amounts in trees, and [index.ml](index.ml) proves that it gives the same answer as the definition, which looks through all lines.

### For a reader

These laws have their own words in [figure_plain.ml](figure_plain.ml), which are comparisons and sums over lists of any length. So a cap or a least share that the rule does not have is refused also when it stands in both statements alike. They hold for every line that is answered and every right answer to it:

- **When a pattern holds** (`whole_answer`). It holds exactly when all its conditions do. It is unknown exactly when `unknown` = `open`, none fails, and one at least is undecided; its reason is that of the first of these. Else it fails. The intensity and the numbers of the tehsil are counts of these states.
- **What a figure is** (`each_figure`). A mean is the sum of the known years by their number, however few they are; a total is the sum of all known cells; a part is the sum of the quotients over the years whose second number is above 0, by their number; `years` counts the years whose cells are all known and add up to the limit at least. Each is there exactly when one is known, and with `strict` when all are. A trend is -1, 0 or 1, and is there from five known years on.
- **Villages** (`each_village_figure`). A condition holds exactly when one village of the list has a known amount that meets it, however many others are not known. It is undecided when none does and one is not known. Without a list the figure is missing.
- **Lines** (`amount_of_lines`, `list_of_lines`). A village has the amount v exactly when it has a line and each of its lines says v. The same holds for the list of a watershed.

And for lists of any length, with one more thing put in at any place:

- **A condition** more (`condition_more`): the pattern holds when it held and this one holds. Two neighbours that change places change the reason and nothing else (`conditions_in_any_order`).
- **A watershed** more (`watershed_more`, `others_stay`, `watersheds_in_any_order`) adds its own 1 or 0 to the two numbers of a pattern and leaves the answers of the others. Two neighbours that change places change the order of the answers and nothing of the tehsil.
- **A village** more (`village_more`, `village_twice`) never undoes a condition that holds. One that is in the list, a number below 1 and `M` change nothing.
- **A year** more (`year_more`, `year_of_share_more`, `year_of_years_more`) adds its own value, quotient or test when it is known, and else only a cell that is not known. For `years` it is one behind the others.
- The patterns that hold, that are unknown and that fail are together those that count (`counted_together`), and with `fails` none is unknown.
- With `unrated` = `blank` a class with the code 4 gives the figure of a blank name, and `Not Accessed` has this code (`unrated_is_blank`, `not_accessed_is`).

**What the words mean.** `words.ml` and `letters.ml` have an equation for each of 398 words, and `marks.py` holds each against the text of its definition. The laws for a reader use six names of the definition without an equation: `reply`, held by `right_values`; `amount_of` and `list_at`, held by the laws on lines; `code_of`, which is section 16 as proved in native/watershed_texts; `engine_of`, which reads the line; and `engine_figures`, held by the laws on figures.

**The laws are about something** (`premises.ml` in build.sh). For each whole number from -10^14 to 10^14 there is a line with one watershed, one figure and one pattern that is answered. There are rows of the same length for any row, and rows of any number of years.

## What the contract does not say

- That the rule is right, or that both statements read it right.
- For a reader, when a trend is up or down: only when it is there and that it is -1, 0 or 1. The second statement says which, in the words of native/watershed_texts.
- That the layers are the right ones. A layer of mines that covers a part of the watersheds, with "no line" for the others, gives "no mine" there.
- That the figures are in the units of their limits.
- That any order of conditions or watersheds gives the same: this follows from the law on two neighbours, by an argument that is not in Vox.

## Reused, and what did not fit

Taken from native/watershed_texts without a changed line, by checksum: words, cells, rows, grids, names, the table of conditions, the reading and writing of lines, their second statements and laws. [glue.txt](glue.txt) has the kind of each function of this folder, and [glue.py](glue.py) adds them up. Which kind a function has is our judgement.

| Lines | |
|---|---|
| the calculation itself, new here | 124 |
| said or proved again, as the finished text did not fit | 241 |
| glue, the frame: reads the question, refuses, writes the answer | 735 |
| glue that joins two steps | 165 |
| for a reader | 526, not in the 1,265 above |

The lists of villages are proved in native/village_texts and native/village_chains, and are said and proved again here, 27 lines of definition, for two reasons. Their mark for a missing amount is the number -10^12, which is an amount like others here. And their files have the same names as those of native/watershed_texts (`cell_spec`, `plain`), so one program cannot have both.

## Tested only

- `examples.py`: the examples of section 5 of the rule, and 6,462 questions more with their answers written out, 5,687 of which have two reasons to be refused at once. Lists that are long have an answer that hangs on the last entry, or on one known of many: 1,000 years, 10,000 villages, 5,000 villages of which one is known. 25,000 more are by chance against `model.py`. 31,500 in all.
- `model.py`: the rule once more in Python with fractions, by the same author. It finds slips and no wrong reading. It has to give the answers that are written out too.
- `native/every_change.py` changes `model.py` in 968 small ways. 77 are not found by 804 answers by hand, and one takes too long to be judged. 51 of the 77 are in the lines that write a question and take no part in an answer. We read the other 26, and none alters an answer: the first of a list that has one, or whose entries are all the same; a year compared with itself; a sum that was found to be other than 0 before; `@` and `[` made small, which are in no name of the tables; `True` for 1; and the least number of columns of `years`, where a list of none is refused by the test behind it. The one that takes too long reads the columns of names without a watershed, which have no words.
- `effects.py` changes each of 435 words of its questions alone. Each leads to another answer, but for those that are listed there with the reason.
- `runner_test.py`: 53 runs from file to file, among them 100,000 watersheds and one more. native/watershed_texts tries pipes, signals and settings with the same `run.ml`.
- `against_reference.py` compares the program with [a second one](../../reference/pattern_engine/README.md), which another author wrote from the words of the rule alone. For the seeds 1, 4 and 5 and 2,000 questions of each kind 24,152 answers were compared, 11,524 of them refusals by name, and 0 differ. 448 more were left out, as this format cannot write them. `build.sh` runs 200 of each kind.
- `breaks.py` plants 274 mistakes. 8 more changes are no mistake and are accepted.

| Kind | | Rejected by |
|---|---|---|
| in the definition | 141 | a proof, and an answer written out |
| in the rows and conditions of native/watershed_texts | 22 | a proof, and an answer written out |
| in the second statement, which then says less | 34 | a law |
| in both statements and the laws between them alike | 29 | `words.ml`, which repeats the text, and an answer written out; 24 of them also by a law for a reader |
| in `model.py` | 16 | `examples.py` |
| steps on trust, false laws, laws that are not total or say less, hidden words, a changed file of another folder, emptied tests, a function without its kind, another compiler, solver or interpreter | 32 | `build.sh` |

For each mistake in the definition the program was also built without the laws, as if the mistake were in all statements alike. An answer that is written out in `examples.py` finds each.

**Time**, on a desktop with 12 cores of arm64, one of which is used, with the reading and the writing of the files. On an older x86_64 server in use the same runs took 2 to 9 times as long:

| Question | Seconds |
|---|---|
| the published table, 90 watersheds, 8 years, 20 villages in each | below 0.1 |
| the published table, 100,000 watersheds, 5 years, 20 villages in each: 45 MB | 20 |
| shares of 1,000 years in 50 watersheds, 100 conditions | 4 |
| 20 columns of 1,000 years, 50 watersheds | 3 |
| 1,000 figures and 100 patterns of 20 conditions, 20 watersheds | 2 |
| the same with 200 watersheds | 21 |

The largest table takes long, since each condition goes through the list of the figures to find its own. The published table has 13 figures.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones, which takes a character as its number; and [run.ml](run.ml), which is that of native/watershed_texts.

## How the words were read

- **`W` first.** A `W` that is out of its range or `M` is *Argument* also when a word behind it is neither a number nor `M`. The rule has one sentence for each of the two, and this is the reading of "whatever stands beside it". A `W` that is itself no word is no question.
- **`gaps`** is asked for each figure and has its range also where it has no effect.
- **`years` with several columns** has the years of its first column, and the others have as many or the question is refused.
- **`part` of a column with itself** is taken: the rule lets a column come twice there.
- **A name that has a text and a reason at once** cannot be written in this format.
- **A line of a list or an amount whose key is above `W`, or that nobody asks for**, is looked at for *Range* and has no other effect.
- **The number of columns** has no limit, and without a watershed neither has that of the columns of names, which then have no words.
