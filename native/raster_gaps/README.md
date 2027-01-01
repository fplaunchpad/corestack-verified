# The gaps of a raster

The [rule](../../experiments/coverage/images/rule_8.md) in Vox, sections 0, 1 and 2: each gap of an evapotranspiration raster is filled from the nearest valid cell in each of four quarters, weighted by the inverse of its distance. One question takes the whole raster and gives every cell with its mark. The value of a gap holds square roots. It is rounded once, exactly, by a decision about whole numbers. [guess_spec.ml](guess_spec.ml) works out approximate roots by Newton's rule for a first guess, and these cost or save time only: the answer does not depend on them.

```
native/raster_gaps/build.sh                    # proves everything in Vox, links the runner and tests it, about 70 s
python3 -I native/raster_gaps/lean/check.py    # what the rounding says about real roots, in Lean with Mathlib, 1 to 2 min and about 3 GB for a while
python3 -I native/raster_gaps/breaks.py        # deliberate mistakes, two at a time
```

## Input and output

`native/build/raster_gaps/raster_gaps IN OUT`. Each line of IN is one question in JSON, and OUT has one line for each. This is the form of [reference/raster_gaps](../../reference/raster_gaps/README.md), each question and each answer on a line of its own:

```
{"question": "gaps", "cells": [[0, null, 9], [4, -1, null]], "low": 0, "reach": "size", "tie": "mean", "a": 10, "b": 1}
{"question": "gaps", "cells": [[5]], "low": 0, "reach": 0, "tie": "mean", "a": 1, "b": 1}
{"values": [[0, 44, 90], [40, 61, 90]], "marks": [[0, 1, 0], [0, 1, 1]]}
{"refused": "Reach"}
```

`cells` has the rows from the top, and `null` for `M`. `reach` is a number or `"size"`, and `tie` is `"mean"`, `"column"` or `"row"`. The seven members stand in any order, each once. A line that is no question gets `null`: rows of different length, a member too many, missing or twice, another word, a number with a point, an exponent, a plus or a zero in front.

The program prints `done` and ends with 0, also when questions are refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, a reader goes away, the stack is full or anything else fails. OUT is opened when all answers are there.

## Which system holds what

| Part | |
|---|---|
| which cells are valid, which quarter a cell is in, the nearest ones, ties, `reach`, marks, refusals, the raster, the format | Vox |
| the answer k of a gap is reached, and k + 1 is not, where *reached* is a decision about whole numbers ([root_plain.ml](root_plain.ml)) | Vox |
| that decision is the sign of the real sum Σ c / √n, also when it is 0 (`sum_right`) | Lean |
| so k is the floor of the real value (Σ v / √n) / (Σ 1 / √n) · a / b + 1/2 (`largest_right`) | Lean |
| a number below one that is reached is reached too (`falls`) | Lean |
| there is one right answer | Vox, with `falls` as a premise |

The links between the two are these. `lean/check.py` writes `root_plain.ml` in Lean from the syntax tree of the compiler, and `build.sh` has the checksum of the text for which Lean passed. [Said.txt](lean/Said.txt) has what the theorems, the statements and the translated definitions say as Lean has read them, without notations and with the full names. It was read beside the files that it comes from, and `lean/check.py` refuses any other text. So a weaker statement under the same name is seen. `for_lean` in Vox says that the numbers of each quarter of each gap meet what the theorems of Lean ask for.

The premise `falls` has one source, at the end of `root_plain.ml`: `falls_at` for given numbers, and the type `falls`, which says it for all. The theorems on one answer take a function of this type. `translate.py` writes the same type in Lean as `∀ a b ... : Int, falls_at a b ... = true`, and this is `Asked.falls`, which Lean proves. So no two texts have to be compared.

One step is left to reading: *for all whole numbers* means the same on both sides. In Vox it is a total function from any numbers of `Bigint.t` to `{u : unit | falls_at ...}`. In Lean it is `∀` over `Int`. No system proves that these are one statement, or puts the theorem of Lean in the place of the premise. `translate.py` takes no type with a condition on an argument, or with an argument that is no `Bigint.t`.

## Files

| | |
|---|---|
| [gaps_spec.ml](gaps_spec.ml), [question_spec.ml](question_spec.ml) | the definition of section 2, and the refusals. It is also the code |
| [root_plain.ml](root_plain.ml) | when a whole number is reached, and the premise `falls`. Both statements use it |
| [guess_spec.ml](guess_spec.ml) | approximate roots by Newton's rule, for a first guess of the number. Nothing is proved about them. A bad one costs time only |
| [token_spec.ml](token_spec.ml), [json_spec.ml](json_spec.ml), [json_program.ml](json_program.ml) | the format, and the program that reads it |
| [rule_plain.ml](rule_plain.ml), [json_plain.ml](json_plain.ml) | the second statement: of the rule, and of the line |
| [pile_laws.ml](pile_laws.ml), [count_laws.ml](count_laws.ml), [best_laws.ml](best_laws.ml), [quarter_laws.ml](quarter_laws.ml), [root_laws.ml](root_laws.ml), [raster_laws.ml](raster_laws.ml), [rule_laws.ml](rule_laws.ml) | that both say the same, and that one answer is right |
| [token_laws.ml](token_laws.ml), [json_laws.ml](json_laws.ml), [member_laws.ml](member_laws.ml), [print_laws.ml](print_laws.ml), [line_laws.ml](line_laws.ml) | the same for the format and for all lines |
| [heart_laws.ml](heart_laws.ml) | what a reader would expect |
| [lean/](lean/) | `Asked.lean` has the statements, `Roots.lean` and `Results.lean` the proofs, `translate.py` and `check.py` run the check. `Said.txt` has what Lean has read |
| [run.ml](run.ml) | opens files and writes, not proved |
| [build.sh](build.sh), [marks.py](marks.py), [said.txt](said.txt) | the checks, and the contract written out once more. `build.sh` also writes `contract.ml`, `words.ml`, `letters.ml` and `premises.ml`, which are named below |
| [model.py](model.py), [examples.py](examples.py), [effects.py](effects.py), [runner_test.py](runner_test.py), [breaks.py](breaks.py), [against_reference.py](against_reference.py) | tests |

## Proved

**The program** (`contract` in [build.sh](build.sh)). For each file it gives one line for each line, and each is right by the second statement for the line in its place. So each cell of each raster that is not refused, up to 4,000 by 4,000, has the value and the mark of the rule. All proved code is total: it ends and raises nothing, as long as there is memory and stack. Numbers are of any size. What ties the program that runs to this is the type of `Json_program.next`, which [run.ml](run.ml) asks for one line after the other and which `said.txt` has in full: the lines from a place on are the one that it gives and then those from the later place on, which is further on in the input, and it ends only where no line is left. `Json_program.first` is the start of the input. The loop in `run.ml` that asks it and writes each line is read and tested, and not proved.

**The second statement** uses no word and no type of the definition of the rule:

| | Definition | Second statement |
|---|---|---|
| a cell | the rows are taken off the line one after the other | the cell in column x and row y is at place 7 + y W + x of the words |
| nearest cell | one pass down and one up, with a pile of columns on each side of a gap | the smallest n for which the count over all cells of the raster is not 0: valid, in the quarter, and n away |
| `mean` | a sum and a count that go along | sum and count over all cells that are n away |
| `column`, `row` | the first or the last that is found | the cell whose number of columns, or of rows, to the gap is the smallest one that occurs |
| `reach` | the search starts with one more than its square | n is looked for up to its square |
| the number | a guess, and then steps that grow | reached, and the next one is not |
| rounding of a valid cell | a division | an inequality |
| refusals | what is in its range | what is outside, by its place |

*Shared* by both: `root_plain.ml`, whose meaning Lean holds; the tokens and members of the format in `token_spec.ml` and `json_spec.ml`; and `put_rows` of `json_spec.ml`, which writes the tokens of rows. `json_plain.ml` uses it for `values` and `marks`. The laws tie `put_rows` to the reader and to the writer. If the same mistake is in all three, only `words.ml`, `letters.ml` and the examples hold it.

**One answer only** (`no_other`, `no_other_values`). Two answers that are right for a line are equal, refusals included. This has the premise `falls`.

**The format.** `written_is_read`: one to seven members in any order, with blanks, tabs and returns between the tokens, are read as these members. `read_is_written`: a line has words only when its tokens are those of such members. `whole_is_question`: they are a question exactly when each of the seven is there once and all rows have one length. `member_at_its_place`, `cell_at_its_place`: each number stands where the second statement looks for it. `contract` also says that each line that is given out has the tokens of its answer and is one line.

**What a reader would expect**:

| Law | |
|---|---|
| `each_cell` | in an answer with a raster each cell has the value and mark of the rule, and there are as many as cells |
| `no_nearer_cell`, `one_has_it` | no valid cell of a quarter is nearer than the distance that counts, and one has this distance. The quarter is empty only when none is in reach |
| `reached_is_filled` | one valid cell in reach, in any quarter, is enough for a number |
| `valid_is_kept` | a valid cell comes back with the mark 0 and its own number, scaled and rounded once. With `a` = `b` = 1 it is the same number |
| `gap_is_gap` | `M` in the place of a number below `low` that is not too large to be allowed, or the other way round, changes no answer |

**The conditions are met** (`premises.ml`). Each condition of a law above has inputs that meet it, among them rasters of each size from 2 columns on.

**What the words mean.** `words.ml` and `letters.ml` have an equation for each of 214 words of the second statement, the format and the laws, and `marks.py` holds each against the text of its definition, sign by sign.

**What the statements are read as.** [said.txt](said.txt) is what the compiler reads in all statements of `contract.ml`, with every name in full. It has the 16 types that they reach, all types and laws of `json_program.ml`, the names of the 168 words, and checksums of the statements of `contract.ml` and `premises.ml`, of the equations and of the definitions of all words. [said.py](../said.py) makes it anew in each build and compares it with the text that is kept here. So when a statement, a type or a word gets another meaning, the build stops, however the change is written. One word with a star is an exception, the answer to a question: its definition is neither in it nor in its checksums. `right_values` and `no_other_values` say what it is. Four words have no equation and stand there with their definitions: `all_cells`, `some_wide` and `is_wide`, which only `premises.ml` names, and `code_of`, which is a step on trust. After a wanted change the new text is `native/build/raster_gaps/said.txt`, and `said_whole.txt` beside it has in full what the checksums stand for.

None of this says that the rule is right, or that both statements read it right.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones, which takes a character as its number; Lean and Mathlib; `translate.py` with [vox2lean.py](../lean/vox2lean.py), and that a definition of Vox and its translation mean the same; that *for all whole numbers* is one thing in both systems, for `falls`; and [run.ml](run.ml), with a checksum of the text that was read and tested. [trusted.py](../trusted.py), which looks for steps on trust, has a checksum too.

## Tested only

- `examples.py`: the examples 1 to 11 of the rule in 36 questions, 197 refusals, 113 questions at the ends of the ranges and 85 with ties, quarters, `reach` and `size`, among them ties of three, four and six cells. 300 small rasters, 124 lines that write a question in another way or are none, 19,377 rasters made by chance, and 623 questions with one member changed. These agree with `model.py`.
- `model.py`: the rule once more in Python, by the same author. It looks at all cells for each gap and decides the rounding in another way than `root_plain.ml`. It finds slips and no wrong reading.
- `effects.py` changes each of the 35 members and cells of two questions alone. Each leads to another answer but for those that are listed.
- `runner_test.py`: 432 runs. Files, pipes, names, signals, a full disk, a full stack, all bytes, and 25,000,000 lines.
- `against_reference.py`, beside `build.sh`: made-up questions, answered by [a second program](../../reference/raster_gaps/README.md) that another author wrote from the words of the rule alone. For the seeds 1, 4 and 5, 15,000 questions, no answer differs. Each run adds 60 questions that are made in `against_reference.py` and answered by both, with five or six cells of a quarter at one distance, as the other author has few of them. None differs. 18 larger rasters of the same author, up to 200 by 200, 1 by 4,000 and 4,000 by 1, do not differ either.
- `breaks.py` plants 254 mistakes and settings, and each is found where it should be. A step that the solver gave up is reported as `GAVE UP` and counts as not found: there is none. 6 more changes are no mistake and are accepted. Two of these leave out the step that takes hidden cells off a pile: the answers stay right and only the time grows, so no proof guards the speed.

| Kind | | Rejected by |
|---|---|---|
| in the definition, which is the code | 86 | a proof in a law |
| in the reader, which is code alone | 7 | its own proof |
| in the second statement or in the premise, which then says less | 19 | a law |
| in both alike, or in what both share: the format and `root_plain.ml` | 47 | `words.ml` or `letters.ml`, and `examples.py` |
| in `run.ml` | 6 | `runner_test.py` |
| in the statements, or in a type or a word of them, so that they say less or could | 19 | `marks.py` or `said.py`. All proofs hold |
| steps on trust, laws that are false, not total or say less, names hidden, a type with a condition, a changed file of another folder, emptied tests, another compiler, solver or interpreter | 43 | `build.sh` |
| in `root_plain.ml`, or in the statements and proofs of Lean | 23 | `lean/check.py` |
| in the statements of Lean, with proofs that fit: a notation behind `//-`, a name of its own in the place of a real one, a statement that says less, a condition that nothing meets | 4 | `lean/check.py`, by `lean/Said.txt` |

A mistake that is made alike in the definition, the second statement, `words.ml` and `model.py` passes the build when no example shows it. Reviews found nine of these: with a tie, a mean that is rounded first, or to a tenth, or takes four columns at most, or weighs once for each cell; `reach` that does not hold in one of three quarters, or there by columns only; and `size` that is at most 1 more than the smaller number, in each raster or in a high one. Examples with answers worked out by hand show each, also when `model.py` has the mistake too. All are among the planted ones.

## Kinds of hole

| Kind | What holds it |
|---|---|
| refuses everything | `right` says for each reason when it holds, in both directions |
| empty after a refusal | a refused question has one name and nothing else, by the rule |
| the same mistake twice | the second statement, `words.ml` and the examples. A wrong reading of the rule would be in all of them. The second program is by another author |
| one direction | each cell has exactly one right value and mark |
| length or outside | the length is in `each_cell`, and the form of the rows in `contract` |
| empty hypothesis | `premises.ml` |
| claims too much | the table *Which system holds what* |
| unlinked argument | a raster has its own numbers of rows and columns, and `all rows have one length` is checked |
| the runner is not proved | a checksum and `runner_test.py` |
| may stop or never end | all proved functions are total. Memory and stack are tested only |
| the text between two tokens | that a text with the right tokens is written in one of the ways of `written_is_read` is not proved. The equations of `letters.ml` and 124 lines in `examples.py` hold it |

## Speed

Measured once each on a Mac mini (arm64) with other work on it. India at 0.1° is about 300 by 300 cells.

| Raster | 300 by 300 | 1,000 by 1,000 |
|---|---|---|
| gaps in a disc | 0.7 s | 8.6 s |
| half of the cells by chance | 0.7 s | 7.7 s |
| 1 valid cell in 100 | 1.0 s | 11 s |
| one valid cell | 0.4 s | 5 s |
| valid cells on a diagonal | 1.3 s | 23 s |
| valid cells in the top row | 0.9 s | 10 s |

This takes up to 58 MB and 531 MB of memory.

The daily raster of the code has a box of about 17 by 34 degrees (`FLDAS_CA_DAILY_BBOX`), so about 1,700 by 3,400 cells if its step is 0.01 degrees. We have not looked at such a file. For a made-up raster of this size, where 41 in 100 cells are gaps, the sea on one side and a lake, measured once with little other work on the computer:

| Columns by rows | Time | Memory |
|---|---|---|
| 1,700 by 3,400 | 44 s | 2.6 GB |
| 3,400 by 1,700 | 41 s | 2.6 GB |

With valid cells on a diagonal it would take longer. This was not measured at this size.
 A gap looks at one column after the other on each side, from the nearest one, and ends when no column further away can hold a nearer cell. A column that a nearer one hides is off the pile, so few are left. No bound for the time is proved.

The whole file, the raster and all answers are in memory. A row of W cells and a column of H cells take stack: 1,000 by 1,000 runs with `OCAMLRUNPARAM=l=20k` and ends with 3 with `l=10k`, and 4,000 columns do so with `l=8k`. The usual stack of OCaml is much larger. One row of 4,000 columns and one column of 4,000 rows were run. A raster of 4,000 by 4,000 was not: it would take about 8 GB.

## How the words were read

- *Size*, as the examples say, is the reason for a raster without a row and for rows without a cell. The width of `[]` counts as 0.
- `reach` is a distance: a cell is in reach when its n is at most `reach`², also for `size` (example 4).
- A line that is no question has no name in section 1. It gets `null` here. The same for a member that is given twice, and for a word that is no choice of `tie` or `reach`.
- `-0` is read as 0. JSON allows it.

## Differences to the code of CoRE Stack

The rule names five. Four are ties, the last column, `M` for a gap out of reach, and exact rounding to a scale. The fifth is for the caller: the code reads fractions of 32 bits, and this program whole numbers. The caller chooses a unit, makes whole numbers of the fractions, and gives `M` for NaN, for an infinite number and for the mark. A number just below 0 that is rounded to 0 becomes valid, so the unit has to be fine enough, or the cell is given as `M`. Nothing here checks this step.

## Used from other folders, without a change

| | | |
|---|---|---|
| [native/zones](../zones/) | `real_spec`, `walk_spec`, `maps_spec` | the number of a character |
| [native/watershed_texts](../watershed_texts/) | `word_spec`, `cell_spec`, `text_spec`, `scan`, `text_laws`, `plain`, `place_laws` | words, lines, digits, rounding, places. Its program and its laws of a whole file did not fit: they read words between blanks, and ask for a theorem on one answer without a premise. A program with the reader as an argument, and `one_answer` with a premise, would have fitted |
| [native/lean](../lean/) | `vox2lean.py`, `look.py`, `Look.lean` | the reader of the syntax tree, and the comparison of the compiled proofs with `Said.txt` |

`marks.py`, `run.ml` and the frame of `build.sh`, `breaks.py` and `runner_test.py` are copies from [native/image_scores](../image_scores/), and those of `lean/` from [native/image_values](../image_values/), changed for this folder.
