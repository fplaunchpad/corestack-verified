# Weeks of drought, and what explains them

The [rule](../../experiments/coverage/drought/rule_2.md) in Vox, sections 7, 8 and 9 with section 1 and what section 10 says about them, with all arguments: how many weeks of a season are in each drought class, how often and how strong; the most frequent class of an index over a season; and the causes of the drought windows of a season. These are entries 68, 70 and 71 of the catalogue. Sections 2 to 6 are not here.

```
native/dry_weeks/build.sh             # proves everything, links the runner and tests it, about 100 s
python3 -I native/dry_weeks/breaks.py # deliberate mistakes, two at a time, about 30 min
```

## Input and output

`native/build/dry_weeks/dry_weeks IN OUT` writes one line for each line of IN. A line is one question. All numbers are whole, decimal and of any size, with blanks, tabs or returns between them. The first number says what is asked.

| Line | Asks |
|---|---|
| `1 onset crop empty n`, then n labels | section 7. `empty`: 0 `missing`, 1 `zero`. n has to be 25 |
| `2 index limits empty n`, then n values | section 8. `index`: 1 VCI, 2 MAI, 3 SPI. `limits`: 0 `script`, 1 `manual`. `empty`: 0 `missing`, 1 `worst` |
| `3 n`, then n marks | the sums beside section 8: how many windows have a 1 |
| `4 0` or `4 1 p q` | the class of the area sown: the percent is missing, or p / q |
| `5 onset crop sown usual least top n`, then `dry scanty spi vci mai` for each of n windows | section 9. n has to be 22. Missing: -1, and -1000000 for the SPI |
| `6 class dry scanty spi vci mai sown` | a cause as text. `spi` is 1 when it is a trigger. The last three are levels |

An answer begins with 0. Any other line is one number, which says why the question is refused.

| Asked | Behind the 0 |
|---|---|
| 1 | nothing without an onset; only the weeks in the season with `crop` 0; else these weeks, the weeks in class 0 to 3, how often at 0 to 3, how strong at 0 to 3 in thousandths, -1 for missing: 13 numbers |
| 2 | the class and the number of its values. Class 0 is none |
| 3, 4 | the count; the class |
| 5 | nothing when the season is not known. `weeks 0` when it is no drought year. Else `weeks 1`, the 25 labels, the list of the windows of class 2 and 3, and that of the windows of class 1. A list is `windows different given`: all its windows, its different causes, and how many of these are given. Then for each cause given 8 numbers: `class dry scanty spi vci mai sown windows` |
| 6 | the text, such as `0 severe: dry spell + SPI; VCI severe, MAI moderate, area sown severe` |

| Why | |
|---|---|
| 1, 2 | a word that is no whole number; numbers in none of these formats, also an empty line, a wrong count, or a choice that is not listed |
| 10, 11, 12 | *Labels*, *Onset*, *Crop* |
| 20 | *Windows* |
| 30, 31 | number of windows not from 1 to 60; a mark that is not 0 or 1 |
| 40 | q below 1 |
| 50 to 55 | *Windows*, *Onset*, *Flag*, *Value*, *Least*, *Top* |
| 60, 61, 62 | class not from 1 to 3; a trigger not 0 or 1, or no trigger; a level not from 0 to 2 |

The first reason in this order is given. The program prints `done` and ends with 0, also when questions were refused. It ends with 3 when a file cannot be read or written or the stack is full, and OUT can then be there in part. OUT is opened when all its lines are there, so a full stack leaves it as it was. IN and OUT can be one file, and then a full disk or a failure to write loses the input. It ends with 1 for other words. When standard error is closed the message is lost and the code is the same. No code stands for a refusal. A 2 is none of its codes: the system of OCaml ends a program with 2 when it cannot go on.

## Files

| | |
|---|---|
| [rule_spec.ml](rule_spec.ml), [question_spec.ml](question_spec.ml), [text_spec.ml](text_spec.ml) | the definition: the figures; reading, refusing and answering a question; characters. The first two are also the code |
| [scan.ml](scan.ml), [program.ml](program.ml) | the code that reads a line from its end, and that goes from line to line |
| [plain.ml](plain.ml) | the second statement, about the numbers of a line and of its answer. The first half of [whole_laws.ml](whole_laws.ml) and parts of [text_laws.ml](text_laws.ml) say the same for characters |
| the `_laws` files | that both say the same; [unique_laws.ml](unique_laws.ml) and [same_laws.ml](same_laws.ml) that the second allows one answer only |
| [build.sh](build.sh) | the checks, and the contract written out once more |
| [model.py](model.py), [examples.py](examples.py), [effects.py](effects.py), [runner_test.py](runner_test.py), [marks.py](marks.py), [breaks.py](breaks.py) | tests, and what looks at the proofs |
| [run.ml](run.ml) | opens files and writes, not proved |

## Proved

**One contract**, `everything` in [whole_laws.ml](whole_laws.ml), which [build.sh](build.sh) writes out again as `contract` and has proved from it, for every input, accepted or refused, from its characters to the lines that are given out. It asks the program for one line after the other until there is none, as `run.ml` does. The lines that come are those of the definition (`output`), and each is right by the second statement (`line_right`): as many as the input has, and in the same order. The input is cut into lines without a loss (`cut_into`). All proved code is total: it ends, and raises nothing, as long as there is memory and stack.

`line_right` says of a line and what is given out for it, that it has one line feed, at its end, and that it is

- `1`, and some word is no whole number; or
- `2`, and the numbers are no question by their places (`is_question`); or
- one other number, a reason that holds while no reason before it does (`is_refused`); or
- no reason holds, and it is an answer with everything in the table below, or the text of a cause.

The numbers of an answer are those that a reader finds who cuts the line as an input, with one blank between two and no 0 in front.

**The second statement** uses no function and no type of the definition for figures, refusals and places. Each number of a line is named by its place alone: the label of week w is number w - 14 of the line, and number j of the window that starts in week s is number 8 + 5 (s - 19) + j, all counted from 0. It has no variable that a reader would have to choose: it can be worked out from the two lines.

| Figure | Second statement |
|---|---|
| labels, weeks and how often | counted over the weeks from the onset to 43 by their places |
| how strong | an inequality on both sides, in which a half goes up |
| class of an index | the lowest and the highest whole number of each class |
| most frequent class | it has that many values; every other class has fewer, or as many and a smaller number. None exactly when no class has a value |
| marks | their sum |
| class of the area sown | above 333 and above 500 tenths of a percent |
| levels, triggers | ranges of whole numbers; the area in hundredths |
| class of a window | three levels without a 0 that add up to 5 or more; two that are not 0 |
| label of a week | for each class: one of the four windows with this week counts and has at least that class |
| drought weeks, drought year | weeks with such a window of class 2 or more |
| windows of a list, different causes | windows that belong to it; those that are the last with their cause |
| causes given | each has as many windows as is said, at least one, and stands before the next. A window whose cause is not given has one that stands behind the last, and then there are `top`. The number given is `top` or that of all different causes, the smaller one |
| order of the causes | by its own table for triggers and levels |
| text | each word letter by letter, by the places in the alphabet |
| refusals | the numbers just outside the range |

**One answer only.** `only_one` in [same_laws.ml](same_laws.ml): two lists of lines that are both right by the second statement for the same input are equal, character by character. So the second statement alone fixes what is given out, for all six questions, refusals and lines that are no question. On the way, two answers in numbers for one accepted line are equal, at most one reason fits (`one_answer` and `one_reason` in [unique_laws.ml](unique_laws.ml)), and a text that is `neat` is the one that is written for its numbers. The first two were proved by a reviewer of version 1.

This says nothing about whether the one answer is the right one: a second statement that misreads the rule fixes a wrong answer just as well. By reading only: that it says what the rule says. Where both statements misread the rule in the same way, no proof fails, and only the examples can show it. These are the places where that is most likely, as both have the same limits, or say a thing in nearly the same way. [examples.py](examples.py) has examples for each, from the words of the rule:

| Alike in both | Examples |
|---|---|
| which characters stand between numbers and end a line | each byte (`runner_test.py`), the usual ones |
| which number of a line is what, and how many there are | changed alone (`effects.py`), one number more or less |
| `lines_from`, `cut`: one definition for both | empty lines, the last line, blanks at both ends |
| the order of the reasons | for each question every two faults with different reasons, and one of each reason |
| what is refused | the first and last number that is allowed and the two beside them, in the first and the last window |
| that values without effect are refused too | each of them before a known onset, without an onset and without cropland |
| what is missing: -1, -1000000, and a percent, for which -1 is a number | each beside its neighbours, -1 / 1 percent |
| limits of the classes of an index, of the levels, of SPI as a trigger, and 33.3 and 50 percent | the number at the limit and the two beside it; for fractions also a very small step beside it |
| class from the levels | all 27 |
| four weeks for a window, from the week of the onset on | first, last and other windows, with the onset one week before, in and after their week |
| a half goes up | 62.5 and 187.5, and means whose fraction is below and above a half |
| ties: class of an index, order of causes | two and three equal classes; the seven kinds of triggers, seven pairs of levels, class before triggers before levels |
| `least`, `top` | exactly, one more, one less, the ends of the range |
| words | each word at each place |

**Shared by both statements**: `lines_from` and `cut`, which cut the input into lines and words. Of each a law says what it is: glued together the pieces are the text, and none has a line feed or a blank (`cut_into`, `is_cut`). One list of pieces only can be so (`one_cutting`, `one_cut` in [same_laws.ml](same_laws.ml)). `append` is used in the first of these. Whole numbers and lists are those of Vox.

**Ties and order.** The order of the causes is total: `rank` in [order_laws.ml](order_laws.ml) puts it into one whole number, which is different for different causes. The level of the area sown stands last in the order and never decides, as section 10 says.

**Numbers.** All numbers of questions and answers are Bigint, so nothing overflows, whatever is in a file. Machine numbers are only the places of characters in the input and the codes of characters. Vox asks for a proof that places stay within the input.

## Tested only

- [run.ml](run.ml), which opens, reads and writes: `runner_test.py`, 355 checks, compares OUT byte for byte. Among them are one file for IN and OUT, a pipe on either side, a full disk at several sizes, a longer file from before, standard error closed, full or not read, no room for `done`, a reader of OUT that goes away, OUT named `-`, OUT that is a link or has a second name, who may read OUT, an answer of 423 characters with 22 causes, 60,000,000 lines, the same with a full stack at the end, 140,000,000 characters, 3,000,000 lines with 1,024 words of stack, a line of 1,000,000 numbers, and a full stack, also with one file for both. Each of the 256 bytes stands in three places of a line. A fault that shows only for other sizes would not be found: no input is above 140 MB or 60,000,000 lines.
- Stack and memory, of which the proofs say nothing. Without memory the program should end with 3. That was not tested, so a version that ends with 0 would pass.
- `examples.py`: 836 lines. They are all examples of sections 7, 8 and 9 and others for ties, for both sides of each limit and for each reason, worked out by hand; and tables of cases, such as all pairs of faults, whose answer is written down from the words of the rule.
- `model.py`, the rule once more in Python on fractions: 50,000 made-up questions with few different values, so that ties and limits are common. No line differs. The same author wrote it, so it finds slips and no wrong reading.
- `effects.py`: below.
- `breaks.py` plants mistakes and says which tool rejects each:

| Kind | | Rejected by |
|---|---|---|
| in the definition, and in the code too | 175 | a file of laws, in Vox |
| in the code alone, or in the definition of its part alone | 18 | the contract of the code, in Vox |
| in the second statement, which then says less | 19 | a file of laws, in Vox; 18 of them in the proofs that one answer is right, or one way to cut |
| in the definition, the code and the second statement alike | 13 | `examples.py`; every proof holds |
| in `run.ml` | 34 | `runner_test.py` |
| in a program built without the laws | 16 | the test that is named: 6 `effects.py`, 7 `examples.py`, 3 `runner_test.py` |
| steps on trust, laws that are not total or say less, files left out or added, modules with the name of a file, another compiler or solver, `trusted.py` that fails | 36 | `build.sh` |

Four changes that are no mistake are accepted. That a proof fails does not show that the law is false. Six more runs show that the cache of Vox, another library of OCaml in `OCAMLLIB` and an old compiled file change nothing, and that each would without the line of `build.sh` for it.

It has seen no real season.

### Beside a second program

`against_reference.py` compares every number of the answers, the text of a cause and the reason of each refusal with [reference/dry_weeks](../../reference/dry_weeks), which another author wrote from the rule alone: 36,000 made-up questions with three seeds, no difference. Of twelve mistakes planted in the second program eleven show as differences and one stops it.

### Inputs that do not change an answer

A proof cannot show that an input was left out of every statement. `effects.py` changes each number of 19 questions alone, and looks for another answer that is no refusal. It ends with an error when the numbers without one are not exactly these:

| Number | Why the rule wants that |
|---|---|
| labels and windows before the onset | only weeks and windows from the onset on count |
| everything but `onset` and `crop`, when there is no onset or `crop` is 0 | nothing is given, or only the weeks in the season |
| `empty`, when each figure has a week or a value | it says only what stands for none |
| `limits`, for the SPI or without any value | SPI has the same classes for both |
| VCI and MAI of a window without a trigger | such a window does not count |
| both areas, when no window counts (and `least` is 0, or no year would be one of drought) | no level is looked at |
| the area sown when the usual area is missing or 0, and the usual area when the area sown is missing | the level is normal |
| `top` in a season that is no drought year, or when no list has more than one cause | no cause is left out |
| in a season that is no drought year: another trigger beside one that is there, and a level beside two that make class 2 | only whether the window has class 2 or more matters for the weeks |

They are read and refused all the same when out of range. A test with 19 questions does not show that a number matters wherever it should. The second statement does.

## How the rule was read

- *Weeks*: with `onset` -1 nothing is given also when `crop` is 0.
- *A number of labels, values or windows* that is not the one asked for is refused by the reason of the rule. A count that is not that of the numbers behind it is reason 2, as are choices that the rule does not list.
- *A class without a value* cannot win in section 8, so a class of 1 or more has at least one value.
- *The sums beside section 8* have no refusals in the rule. Here a mark other than 0 and 1 is refused, and a number of windows not from 1 to 60. The percent of the area can be any fraction, also below 0, which is class 3.
- *Labels in section 9*: section 9 does not list them in the answer, and section 10 says that they are given with the causes. So they are there in a drought year, all 25, and 0 before the onset.
- *How many causes are given* is not asked for by the rule. It stands in the answer so that a list can be read from its beginning.
- *A window with the SPI missing* has 0 as its SPI trigger in the cause.
- *The text* is a question of its own. Whether the class goes with the levels is not looked at. The rule has no reasons for it.
- *Value* is one reason for the SPI, VCI, MAI and both areas. Which one it was is not said.

## Not said

- That labels, marks and indices are those of a watershed and season, and that `dry` and `scanty` are what [native/drought](../drought/README.md) and [native/onset/rain](../onset/rain/README.md) make of the rain. Whoever writes the questions has to see to it. No law joins the class of a window here with `class_of` in [drought_spec.ml](../drought/drought_spec.ml), which is about machine numbers.
- That a rounded index keeps its side of a limit. The rule decides on the whole numbers that it is given.
- That the rule is what the team wants, or what CoRE Stack does.

## Trusted

Vox and Z3, the OCaml compiler and its system, and the array library of Vox with its view of a string, whose ten files `build.sh` compares with a checksum. One step on trust is compiled here, `code_of` in `native/zones/maps_spec.ml`: a character has a number, always the same. That it is the number of the byte is tested. `build.sh` ends with an error

- when [trusted.py](../trusted.py) does not come to its end, or finds another step in this folder or in the three shared files that are compiled,
- when `marks.py` finds a function of these files that is not total, by asking the compiler, or in this folder a constant or a step that would run when the program starts, also inside a module,
- when what is written out in `build.sh` does not follow from the laws: the contract, one answer only, one way to cut into lines and words. It is written with full names and opens nothing,
- when a file holds a module with the name of another file or of a module of OCaml that is used here, or `order.txt` has other files than `build.sh`, and
- when the compiler, `areas/voxc` or Z3 is not the one with the known checksum. `OTHER_VOX=1` allows another, and the last line then says so.

It clears the files of the last build first, uses no cache of Vox, and unsets what would lead the compiler or Python to other libraries. What this does not catch: a definition or a second statement that is changed to say something else and allows one answer all the same. The names `cut_into`, `all_right` and `output` in the contract mean what the files say. So a reader has to read [plain.ml](plain.ml), `line_right` in [whole_laws.ml](whole_laws.ml) and `sort_of`, `cut_into` and `is_cut` in [text_laws.ml](text_laws.ml). `python3`, `shasum` and the other programs that `build.sh` calls are taken as they are found, and `build.sh`, `trusted.py` and `marks.py` themselves are not checked. [total.py](../total.py) finds nothing here either. It is not used in place of `marks.py`, as it lets constants pass, and code that is not total.

## Library and speed

`areas/voxc` is used. No block of [native/library](../library/README.md) is, as they work on arrays of machine numbers, and here numbers have no bound and stand in lists.

| Did not fit | On what | Smallest change |
|---|---|---|
| `mode` | needs an array of classes, and no total function makes one | a form over a list |
| `levels` | machine numbers; the side of a limit it has | Bigint values |
| `rounding` | the same | a form in Bigint |

`scan.ml`, `text_spec.ml`, `program.ml`, `text_laws.ml` and `run.ml` come from [native/near](../near/README.md) with changes. `marks.py` and the check of the compiler come from [native/judged](../judged/README.md).

A file of 45 MB with 100,000 questions of section 9 takes about 13 s on a Mac mini that was also doing other work. The whole input and output are in memory, and lists of Bigint are slower than arrays of machine numbers. The time grows with the square of the digits of a number: one of 50,000 digits takes 0.7 s, of 100,000 2.7 s, of 200,000 11 s. Nothing was done for speed.
