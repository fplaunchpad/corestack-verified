# Indicators of a watershed from its own figures

The [rule](../../experiments/coverage/report_indicators/rule_1.md) in Vox, all sections, from the bytes of a file to the bytes given out. These are entries 259, 273, 274, 276, 279, 280, 281, 284, 286, 290 and 291 of the catalogue.

These choices of the rule are arguments: `gaps`, the marks, `second`, `part`, `quiet`, `edge`, the limits `L` and `t`, `year` and `e`. These are fixed as the rule has them, and cannot be chosen: a blank part makes the area and the flag of section 3 missing; the fourth figure of section 4 is a part of the forest lost; how names are cleaned and compared, and that an aquifer without a name is missing (section 5); a blank list is not an empty one, and each watershed upstream counts once (section 7); the jumps at the ends and the eleven percents (section 8); three years (section 9); a season without labels is missing (section 12).

```
native/report_indicators/build.sh             # proves everything, links the runner and tests it, about 1 min
python3 -I native/report_indicators/breaks.py # deliberate mistakes, two at a time, about 22 min
```

## What section 2 guarantees

One block, `cell` and `figure` in [cell_spec.ml](cell_spec.ml), says what is missing. The other sections use it. Of each figure of each accepted question of sections 2 to 4 and 6 to 12, [heart_laws.ml](heart_laws.ml) and `build.sh` prove:

- **No figure rests on a missing value without saying so.** The value is `M` exactly when the reason is not 0 (`no_silent_gap`). A figure that has a missing cell among those that it names is `M`.
- **0 is never used for missing**, and a known 0 is a known value. Two zeros for a blank are asked for by an argument: fires with `quiet` = 1, and the mark 0 in `write`, which refuses a column with a known 0.
- **The reason is that of the first missing cell**, in the order in which the rule names the cells, unless the figure departs, below. When none is missing it is 0, or 5 for no answer. `reasons_2` to `reasons_12` say the reason of each figure, those that depart too.

These figures keep to it: the cell of section 2, both of section 3, all four of section 4, the cropped share of section 6, all four of section 8, all five of section 12. These depart from it, as the rule says. What their reason is stands in the same laws, and for section 5, `read` and `write`, which have no layers, in the second statement (`name_says`, `reads_say`, `writes_say`):

| Departs | How |
|---|---|
| lists with gaps (sections 6 and 9) | with `skip` a missing year gives no reason while another is known. This holds for each way to be missing: a year in which two lines of the watershed differ is passed over like a blank one, though it may be a fault in the layer. `k` and `n` stand beside the figure and tell |
| section 5 | a known text can have reason 4, and there is reason 6 |
| mean share, section 6 | an area of 0 has reason 5 before a missing year |
| upstream, section 7, and streams, section 10 | an `M` inside a known list has reason 4 |
| fires, section 7 | a blank is 0 with `quiet` = 1 |
| shares of loss and gain, section 9 | the list with gaps comes first, then the own cell, then 5 |
| area ever cropped, section 11 | a missing year is passed over |

The laws `section_3` to `section_11` in `build.sh` speak of the figures of the definition. Most hold for cells whose numbers are not below 0, as those of every accepted question are, and `section_8` for eleven of them. `premises.ml` in `build.sh` has such cells, and an accepted question for each section. `reasons_N` speak of the numbers that a question gets for a watershed (`figures_of`), from the cells of its layers. `contract` ties these to the bytes given out, as the program writes the answer of the definition.

The rule's section 14 has a new point 8, on the cropped share of section 6: it counts land that was cropped in any year, while the shares beside it are means over years. The program gives this share as the rule defines it, and says nothing of the difference.

The guarantee is about the `M` and the reason. With `skip`, and in section 11, a figure can rest on fewer years than were asked for: a reader sees it only in `k` and `n`, and in section 11 only in the year taken. No number says there which years were missing.

## Input and output

`native/build/report_indicators/report_indicators IN OUT` writes one line for each line of IN. A line is one question. Words stand between blanks, tabs or returns. A number is a minus or none and then digits, of any size. `M` is -1000000000000.

### Sections 2, 3, 4 and 6 to 12

`section a b W q n`, then q watersheds that are asked for, in section 11 the n years, then the first layer, and in sections 3, 4 and 6 to 9 the second. A layer is `0` when it is absent, or `1 m` and m lines. A line is its key and its fields, `M` for a blank. A field that is a list is its count and as many numbers, or `M` alone for a blank. What has no meaning in a section is 0.

| Section | a | b | n | Fields of the first layer | of the second |
|---|---|---|---|---|---|
| 2 | 0 | 0 | 0 | a number | |
| 3 | `second`: 0 `all`, 1 `less` | `L` | 0 | `fb fs` | `ds td ts all` |
| 4 | `part` | 0 | 0 | `up` | `down farm` |
| 6 | `gaps`: 0 `strict`, 1 `skip` | 0 | years | `A x1 ... xn` | `C` |
| 7 | `quiet` | 0 | 0 | a list | fires |
| 8 | `edge`: 0 `with`, 1 `below` | `t` | 0 | `v1 ... v11` | `C` |
| 9 | `gaps` | 0 | 0 | trees in 2017, 2018, 2019 | `d g` |
| 10 | 0 | 0 | 0 | a list | |
| 11 | `year`: 0 `asked`, 1 `latest` | `e` | years | `s`, and an area for each year | |
| 12 | 0 | 0 | 0 | a list | |

The answer is 0, and then for each watershed that is asked for, in this order, these numbers. A figure is two, its value and its reason.

| Section | |
|---|---|
| 2 | the cell |
| 3 | area, flag |
| 4 | `up`, `down`, `farm`, the part of `down` |
| 6 | mean share, `k`, `n`, cropped share |
| 7 | how many upstream, fires |
| 8 | percent, lower bound, upper bound, area |
| 9 | mean, `k`, `n`, share of loss, share of gain |
| 10 | length |
| 11 | area, and the year taken: 0 for `s`, `M` when the area is missing |
| 12 | labels that are 0, 1, 2, 3, and all others |

Reasons of a figure: 0 known, 1 no layer, 2 no line, 3 differ, 4 blank, 5 no answer, 6 no such name.

Example 6.2 is `6 1 0 1 1 3 1 1 1 1 10000000000 1000000000 -1000000000000 3000000000 1 1 1 5000000000`, and its answer `0 2000 0 2 3 5000 0`.

### Names and columns

| Line | Asks | Behind the 0 |
|---|---|---|
| `5 table n`, then n signs, each as its number in Unicode | code of a name. `table`: 1 aquifer, 2 groundwater, 3 drainage, 4 texture. A blank name has n = 0, as an empty one | code, reason |
| `51 code` | name of a landform | the reason, how many signs, the signs; or the reason and `M` |
| `21 k`, then k marks, `n`, then n pairs `1 x`, or `0 0` for a blank | `read` of a column | n numbers |
| `22 1 mark n` or `22 0 0 n` for the mark `none`, then n numbers | `write` of a column | n pairs: `1 v`, or `0 0` for a blank |

### Refusals

One number alone. The first that holds is given.

| | |
|---|---|
| 2 | no question: a line in none of these formats, also an empty one, a wrong count, or a word that is no whole number where a section or a count stands |
| 11 | *Argument* |
| 12 | *Size* |
| 13 | *Range* |
| 14 | *Clash* |

The program prints `done` and ends with 0, also when questions were refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, a reader of OUT goes away, the stack is full or anything else fails. A signal to stop ends it as the system does, and so does a want of memory (SIGABRT, 134 in a shell). `-` is a file with this name. OUT is opened when all its lines are there, so it is as it was when IN cannot be read or the stack is full. After a full disk it can be there in part. IN and OUT can be one file, and then a failure to write loses the input. When standard error is closed the message is lost and the code is the same. A 2 is none of its codes: the system of OCaml ends a program with 2 when it cannot go on.

## Files

| | |
|---|---|
| [cell_spec.ml](cell_spec.ml), [rule_spec.ml](rule_spec.ml), [names_spec.ml](names_spec.ml), [question_spec.ml](question_spec.ml), [text_spec.ml](text_spec.ml) | the definition: sections 1 and 2; the figures; section 5; reading, refusing and answering; characters. Most of it is also the code |
| [tree.ml](tree.ml), [index.ml](index.ml), [scan.ml](scan.ml), [writing.ml](writing.ml), [program.ml](program.ml) | code that does the same faster: the lines of a layer in a tree by their keys, words read from the end of a line, numbers written, line after line |
| [plain.ml](plain.ml), [names_plain.ml](names_plain.ml) | the second statement, about the numbers of a line and of its answer. The first half of [whole_laws.ml](whole_laws.ml) and parts of [text_laws.ml](text_laws.ml) say it for characters |
| the other `_laws` files | that both say the same; [unique_laws.ml](unique_laws.ml) and [same_laws.ml](same_laws.ml), that the second allows one answer; [heart_laws.ml](heart_laws.ml), section 2 |
| [build.sh](build.sh) | the checks, and the contract written out once more |
| [model.py](model.py), [examples.py](examples.py), [effects.py](effects.py), [runner_test.py](runner_test.py), [marks.py](marks.py), [breaks.py](breaks.py) | tests, and what looks at the proofs |
| [run.ml](run.ml) | opens files and writes, not proved |
| [said.txt](said.txt) | what the compiler reads in the statements of `build.sh` |

## Proved

**One contract**, `contract` in [build.sh](build.sh), for every input, accepted or refused. The lines that the program gives, one after the other until there is none, are those of the definition, and each is right by the second statement (`line_right`) for the line of the input in its place. The input is cut into lines without a loss. All proved code is total: it ends, and raises nothing, as long as there is memory and stack. What ties the program that runs to this is the type of `Program.next`, which [run.ml](run.ml) asks for one line after the other and which `said.txt` has in full: the lines from a place on are the one that it gives and then those from the later place on, which is further on in the input, and it ends only where no line is left. `Program.first` is the start of the input. The loop in `run.ml` that asks it and writes each line is read and tested, and not proved.

**The second statement** uses no function and no type of the definition for places, refusals, cells and figures. Each number is named by its place in the line.

| | Second statement |
|---|---|
| cell | the last line with the key; whether some line with the key has another value |
| reasons | the first place that is missing |
| rounding | an inequality on both sides, in which a half goes up |
| different watersheds | the entries that do not stand once more behind |
| percent in section 8 | two steps, each weighed with how near the limit is to the other value |
| year taken | the first of e, e - 1, ... that has a known area |
| labels | how many are in a range; the others by subtraction |
| names | compared sign by sign, a letter by its place in the alphabet, without a cleaned text |
| refusals | the numbers just outside the range |

**One answer only** (`no_other`): two lists of lines that are right by the second statement for one input are equal, character by character, refusals included. Also the ways to cut an input into lines and a line into words are the only ones (`no_other_lines`, `no_other_words`).

**Section 2**, as above: `no_silent_gap`, the statements `section_3` to `section_11`, and `reasons_2` to `reasons_12` in `build.sh`, which also says what the words `honest` and `rests_on` mean.

**What the words mean.** `words.ml` and `letters.ml`, which `build.sh` writes, have an equation for each word of the second statement, of the definition and of the laws on missing values. The tables of names stand there as numbers of characters, as in [names_spec.ml](names_spec.ml). So a second statement that says less, or a limit that is put into the definition and the second statement alike, ends the build, until `build.sh` is changed too. `marks.py` takes the names of the words from the syntax tree of the compiler and looks that each of the 306 has its equation, with the parameters, the types and the text of its definition and nothing beside it, and that no type has a condition.

**What the statements are read as.** [said.txt](said.txt) is what the compiler reads in all statements of `contract.ml`, with every name in full. It has the 20 types that they reach, all types and laws of `program.ml`, the names of the 300 words, and checksums of the statements of `contract.ml` and `premises.ml`, of the equations and of the definitions of all words. [said.py](../said.py) makes it anew in each build and compares it with the text that is kept here. So when a statement, a type or a word gets another meaning, the build stops, however the change is written. One word has no equation and stands there with its definition: `code_of`, which is a step on trust. After a wanted change the new text is `native/build/report_indicators/said.txt`, and `said_whole.txt` beside it has in full what has a checksum only.

**Limits, tables and lists**, written out in `build.sh` from the rule, of the definition: which of the reasons 11 to 14 refuses a question and in which order, and that no other limit does; which lines are no question, answer 2, stands in `is_question` and the words under it in `words.ml`; the arguments; the sizes, for both layers of every section; the range of each field, the same for each year; that each line, field and entry is held to it; the signs that change in a name; how many names each code has in each table; `no data` in each table; the percents of section 8.

This does not say that the one answer is the right one. Where both statements and `build.sh` misread the rule in one way, no proof fails, and only the examples can show it.

**Shared by both statements**: `cut` and `lines_from`, whose results a law fixes (`cut_into`, `is_cut`); the character at a place (`at`, in the test whether a line feed ends the input); whole numbers and lists of Vox. The reading of a number from its digits, the sums, the rounding, the first of a list and the number at a place are said a second time in other words. Alike in both, though in other words, are the order of the numbers in a line, the limits and the order of the reasons. All of it is written out in `build.sh`. Whether that is what the rule says, a reader and the examples have to tell.

## Tested only

- [run.ml](run.ml): `runner_test.py`, 363 checks, compares OUT byte for byte. Among them are one file for IN and OUT, pipes, a full disk at several sizes, standard error closed, full or not read, no room for `done`, a reader of OUT that goes away, links, IN or OUT named `-`, SIGTERM, SIGINT and SIGHUP while it waits for IN, a file for which there is no memory, a full stack, also with standard error closed and with one file for both, 210,000,000 characters, 60,000,000 lines, an answer of 1,000,000 values, and each of the 256 bytes in three places of a line. A fault that shows only for other sizes would not be found.
- Stack and memory, of which the proofs say nothing. macOS sets no limit of memory for one program, so only an IN of 2^50 bytes was tried, which it cannot hold: the runtime of OCaml stops the program with SIGABRT, and OUT is as it was. Memory that ends in the middle of the work, and a signal in the middle of writing OUT, were not tried.
- 10,000,000 lines in a layer take 4.2 GB of memory. The questions with so many, and one more in either layer, run only with `BIG=1`, which `build.sh` does not set. They were run once by hand, and gave the right answers.
- `examples.py`: 3,012 questions, with all examples of the rule. The answers were worked out by hand from its words, or for tables of cases written down from them. They stand at each limit and on both sides, for each reason, and for pairs of reasons, in late fields, lines and entries and in both layers; and with each cell missing alone, by each reason. Of some at a limit it is only checked that they are accepted. Numbers that other programs take for a mark, such as -1, -9999 and 65535, stand in each place that may have any number, and lists, columns, names and layers of 100,001 and 1,000,001 are asked for where the rule has no limit or a lower one.
- `model.py`, the rule once more in Python, by the same author: 50,000 random questions in `runner_test.py`, no difference. It finds slips and no wrong reading.
- `effects.py` changes each number of 19 questions alone. Every one leads to another answer but those listed there with the reason, such as `W`, or a line for another watershed.
- [against_reference.py](against_reference.py): the program that another author wrote from the rule alone ([reference/report_indicators](../../reference/report_indicators/README.md)) gives the same answers and refusals for some 130,000 made-up questions. Of 20 mistakes in a copy of that program all are seen.
- `breaks.py` plants mistakes:

| Kind | | Rejected by |
|---|---|---|
| in the definition, most of them in the code too | 132 | a law, in Vox |
| in the code alone | 24 | the contract of the code, in Vox |
| in the second statement, which then says less | 24 | a law, in Vox |
| in the definition, the second statement and the laws alike | 33 | the words that `build.sh` writes out for the second statement and `cell_spec.ml`, in Vox, and `examples.py` 32 of them. The other is a limit whose question takes 3.5 GB |
| in the statements, or in a type or a word of them, so that they say less or could | 18 | `marks.py` or `said.py`. All proofs hold |
| in `run.ml` | 40 | `runner_test.py` |
| in a program built without the laws | 13 | the test that is named |
| steps on trust, laws that are not total or say less, files left out, modules with the name of a file, emptied tests, another `run.ml` or `said.txt`, another compiler, solver or interpreter | 40 | `build.sh` |

Five changes that are no mistake are accepted. Nineteen more runs show that these change nothing, and that all but the last would without the lines of `build.sh` for it: the cache of Vox, another library of OCaml, an old compiled file, `CDPATH`, another `python3` in the `PATH`, `BASH_ENV`, functions in the settings, a compiler whose name ends with a blank, and words that could be meant to skip the new start. That a proof fails does not show that the law is false.

**The first review**, of version 1, found no wrong answer in the program. It made 20 changes of the definition. With the second statement left alone a proof rejected each. With the same mistake in the second statement and the laws, 17 passed every proof, and of these 9 were found by no test either: limits tried for one layer or in the first fields only, lengths that no question had, signs from beyond the first 300, and a name too many in a table. It also showed that `CDPATH`, another `python3` and `BASH_ENV` could make version 1 of `build.sh` pass with a false step. The 9 are planted in `breaks.py`.

**The second review**, of version 2, found no wrong answer in the program. It made 20 changes of the definition, and with the second statement left alone a proof rejected each. With the same mistake in the second statement and the laws, 14 were found by a test or by `build.sh`, and 6 by nothing: limits for lines, values to write and the length of a list, and -1 or -9999 taken for a mark in three places. Of 20 changes of the code alone, 12 failed in a proof and 7 in a test. One was found by nothing: only the first 1,000,000,000 characters of IN are read. It also showed that a `VOX` with a blank at its end ran another compiler than the one whose checksum was taken, and that `line_right` or `all_up` could be emptied and the build passed. These and the 6 are planted in `breaks.py`. The one about 1,000,000,000 characters is still not tried: the largest IN in the tests has 210,000,000.

It has seen no real figures of a tehsil.

## How the rule was read

- *Several watersheds in one line* are one question here, and are refused together. The rule asks for one watershed. With q = 1 a line is the rule's case.
- *A word that is no whole number* is *Argument* in the place of an argument, a mark, `W` or a watershed that is asked for, and *Range* in the place of a value, a key or a year. In the place of a section or a count the line is no question.
- *A year twice*: two words that are no whole numbers are not the same year. So this is *Range*.
- *A layer that stands in two places*, such as one that has both `A` and `C` in section 6, is given twice.
- *A list in section 2* cannot be asked for. The cells of lists show in sections 7, 10 and 12.
- *A blank name and an empty one* are the same line, as both have reason 4.
- *The number behind the 0 of a blank* in `read` has to be a whole number and is not used.
- *A landform without a name* has `M` in the place of the number of its signs.
- *`edge`, when the limit is one of several equal values*: j counts all of them with `with` and none with `below`.
- *The bounds* are missing with the percent, for the same reason.
- *`n` in section 9* is 3, also when the layer is absent.

## Not said

- That a figure is about the watershed, year or unit that it is meant for. Whoever writes the questions has to see to it.
- Whether a layer is absent or empty, and whether an empty list means a blank. The rule leaves this to whoever reads the layers.
- That the rule is what the team wants, or what CoRE Stack does.
- Nothing joins this proof to [native/indicators](../indicators/README.md).

## Trusted

Vox and Z3, the OCaml compiler and its system; bash, `/opt/homebrew/bin/python3`, and the tools of the system that `build.sh` calls (`env`, `grep`, `sed`, `shasum` and others in `/usr/bin` and `/bin`), which have no checksum here; and the array library of Vox, whose ten files `build.sh` compares with a checksum. One step on trust is compiled here, `code_of` in `native/zones/maps_spec.ml`: a character has a number, always the same. That it is the number of the byte is tested.

`build.sh` ends with an error when [trusted.py](../trusted.py) finds another such step, when `marks.py` finds a function that is not total, something that runs at the start, a name that is given twice or hides another, a type with a condition, or a word whose equation is gone or says something else than its definition, when `said.py` finds that the compiler reads something else in the statements than [said.txt](said.txt), when `run.ml`, `marks.py` or `said.py` has another checksum, when what is written out in `build.sh` does not follow from the laws and the definition of each word, when the path of the compiler, the interpreter, Z3 or this folder has a blank or another unusual sign, when a file holds a module with the name of another file, when `order.txt` has other files than `build.sh`, or when the compiler, `areas/voxc` or Z3 has another checksum, or another interpreter is asked for. `OTHER_VOX=1` allows these, and the last line then says so. It clears the files of the last build. It starts itself again with an empty environment when it finds a setting besides `VOX`, `PYTHON`, `ONLY`, `OTHER_VOX`, `HOME` and `TMPDIR`; no word skips that. A `BASH_ENV` can still end a `bash build.sh` before its first line, or print what it likes. Called by its name, `native/report_indicators/build.sh`, it does not read it.

What this does not catch is a second statement that is changed together with `build.sh`. So a reader has to read `contract.ml`, `words.ml` and `letters.ml` in `build.sh`. They say everything that [plain.ml](plain.ml), [names_plain.ml](names_plain.ml), `line_right` in [whole_laws.ml](whole_laws.ml) and the words of [text_laws.ml](text_laws.ml) and [text_spec.ml](text_spec.ml) say, which have the explanations. `build.sh` and `trusted.py` are not checked themselves, and of `marks.py` and `said.py` there is only a checksum.

## Library and speed

`scan.ml`, `text_spec.ml`, `program.ml`, `text_laws.ml`, `same_laws.ml`, `run.ml` and `build.sh` come from [native/dry_weeks](../dry_weeks/README.md) with changes, and `marks.py` is that of [native/village_indicators](../village_indicators/README.md). No block of [native/library](../library/README.md) is used: they work on arrays of machine numbers, and here numbers have no bound and stand in lists.

4 MB of input for 100,000 watersheds take 1.3 s in section 4, and 11 MB of section 8 take 2.6 s, on a Mac mini that was also doing other work. 300,000 watersheds in three such lines take 3.5 s; `W` is at most 100,000 in one. A tehsil of 5,000 watersheds takes 0.05 s. The whole input and output are in memory. In section 2 a layer of 10,000,000 lines was answered, and one with a line more refused. The time grows with the square of the digits of a number, of the entries of one list in section 7, and of the years in section 11. The rule bounds the last two.
