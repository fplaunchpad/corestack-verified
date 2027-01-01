# Indicators of the villages of a watershed and of a tehsil

The [rule](../../experiments/coverage/report_indicators/rule_2.md) in Vox, all sections, from the bytes of a file to the bytes given out. These are entries 275, 277, 278 and 293 of the catalogue.

These choices of the rule are arguments: `of`, `over`, `gaps`, `weigh`, and `W` and `S`. These are fixed as the rule has them, and cannot be chosen: a large animal counts three times (section 3); a line that is not `full` is no line of the layer, and a layer with lines but no full one is absent (section 4); relief below 0 has no answer (section 5); the order of the rows (section 6).

```
native/village_indicators/build.sh             # proves everything, links the runner and tests it, about 2 to 4 min
python3 -I native/village_indicators/breaks.py # deliberate mistakes, two at a time, about 40 min
```

## What section 2 guarantees

Of each figure of each accepted question, [heart_laws.ml](heart_laws.ml) and `build.sh` prove:

- **No figure is missing without a reason.** The value is `M` exactly when the reason is not 0 (`no_silent_gap`). In section 6, which has no reasons, the panchayat of a row is `M` exactly when its kind is 3.
- **The reason is the first that holds**, in the order of the rule. This is said for each figure of each section, in section 3 for the numbers of one watershed. That the answer has these one watershed after the other is the equation of `watersheds`:

| Law in `build.sh` | Figures | Order of the reasons |
|---|---|---|
| `reasons_3`, `reasons_of_a_village` | bank, cooperative, animals, groups | the list of the watershed; no village in it, 5; the villages in the order of the list. In a village: `a`, `b`, `c` for the bank, `o`, `l` before `s`, `g`. With `largest` and `skip` a missing village gives no reason while another is known; with `first` the first village alone |
| `reasons_4` | both of each watershed, each sector, and the lines without a sector | absent, or lines and none full: 1. Else none |
| `reasons_5`, `reasons_of_a_place` | mean of the tehsil | the watersheds 1 to W, in each `m` and then the area, with `skip` only when none is known; then a sum of areas of 0, 5 |
| the same | relief | `hi`, `lo`, then `hi` below `lo`, 5 |
| the same | relative height | the own `m`, then the reason of the mean |

- **0 is never used for missing**: a known 0 is a known value with reason 0. For an empty layer in section 4 `reasons_4` says that no figure has a reason, and for an absent one that all have; that the counts of an empty one are 0 is in the definition and the second statement.

The guarantee is about the `M` and the reason. With `skip` a figure can rest on fewer villages or watersheds than there are: a reader sees it only in `k` and `n`.

## Input and output

`native/build/village_indicators/village_indicators IN OUT` writes one line for each line of IN. A line is one question. Words stand between blanks, tabs or returns. A number is a minus or none and then digits, of any size. `M` is -1000000000000.

A layer is `0` when it is absent, or `1 m` and m lines. A line is its key and its fields, `M` for a blank. A list is its count and as many numbers, or `M` alone for a blank.

| Section | A line of IN |
|---|---|
| 3 | `3 of over gaps W q`, q watersheds that are asked for, and four layers: lists (a list), distances (`a b c o`), animals (`l s`), people (`g`). `of`: 0 `all`, 1 `any`; `over`: 0 `first`, 1 `largest`; `gaps`: 0 `strict`, 1 `skip` |
| 4 | `4 S W` and one layer (`full sector`) |
| 5 | `5 gaps weigh W` and two layers: heights (`lo hi m`), areas (`A`). `weigh`: 0 `equal`, 1 `area` |
| 6 | `6 n`, the n villages of ours, `m`, and m pairs `village panchayat` |

The answer is 0 and then these numbers.

| Section | Behind the 0 |
|---|---|
| 3 | for each watershed that is asked for, in this order, the bank, the cooperative, the animals and the groups, each as value, reason, `k`, `n` |
| 4 | for each watershed 1 to W the flag, its reason, the number of features, its reason; for each sector 1 to S its number and its reason; the lines without a sector and the reason |
| 5 | the mean, its reason, `k`, `n`; for each watershed 1 to W the relief, its reason, the relative height, its reason |
| 6 | how many of ours have no number, how many have two panchayats or more, and the rows `kind village panchayat`. Kind 1 is one of ours, 2 is added, 3 is one of ours without a panchayat, which is then `M` |

Reasons of a figure: 0 known, 1 no layer, 2 no line, 3 differ, 4 blank, 5 no answer.

Example 5.6 is `5 0 0 1 1 1 1 5 4 4 0`, and its answer `0 4 0 1 1 -1000000000000 5 0 0`.

A refusal is one number alone, the first that holds: 2 no question (a line in none of these formats, also an empty one, a wrong count, or a word that is no whole number where a section or a count stands), 11 *Argument*, 12 *Size*, 13 *Range*.

The program prints `done` and ends with 0, also when questions were refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, a reader of OUT goes away, the stack is full or anything else fails. A signal to stop ends it as the system does, and so does a want of memory (SIGABRT, 134 in a shell). `-` is a file with this name. OUT is opened when all its lines are there, so it is as it was when IN cannot be read. After a full disk it can be there in part. IN and OUT can be one file, and then a failure to write loses the input.

## Files

| | |
|---|---|
| [cell_spec.ml](cell_spec.ml), [rule_spec.ml](rule_spec.ml), [question_spec.ml](question_spec.ml), [text_spec.ml](text_spec.ml) | the definition: sections 1 and 2; the figures; reading, refusing and answering; characters. Most of it is also the code |
| [tree.ml](tree.ml), [sort.ml](sort.ml), [index.ml](index.ml), [scan.ml](scan.ml), [writing.ml](writing.ml), [program.ml](program.ml) | code that does the same faster: lines in a tree by their keys, two lines for each key that say what all of its lines say, rows sorted by merging, words read from the end of a line, numbers written, line after line |
| [plain.ml](plain.ml) | the second statement, about the numbers of a line and of its answer. The first half of [whole_laws.ml](whole_laws.ml) and parts of [text_laws.ml](text_laws.ml) say it for characters |
| the other `_laws` files | that both say the same; [unique_laws.ml](unique_laws.ml) and [same_laws.ml](same_laws.ml), that the second allows one answer; [heart_laws.ml](heart_laws.ml), section 2 |
| [build.sh](build.sh) | the checks, and the contract written out once more |
| [said.txt](said.txt) | what the compiler reads in it |
| [model.py](model.py), [examples.py](examples.py), [effects.py](effects.py), [runner_test.py](runner_test.py), [marks.py](marks.py), [breaks.py](breaks.py) | tests, and what looks at the proofs |
| [run.ml](run.ml) | opens files and writes, not proved |

`scan.ml`, `text_spec.ml`, `writing.ml`, `program.ml`, `text_laws.ml`, `cell_laws.ml`, `same_laws.ml`, `run.ml` and `runner_test.py` are copies from [native/report_indicators](../report_indicators/README.md), most of `build.sh` and `breaks.py` from [native/village_records](../village_records/README.md), and `marks.py` from [native/watershed_texts](../watershed_texts/README.md), with changes in some. They are copies, so that a later change there cannot change what is proved here. No file in these three folders is read. No block of [native/library](../library/README.md) is used: they work on arrays of machine numbers, and here numbers have no bound and stand in lists.

## Proved

**One contract**, `contract` in [build.sh](build.sh), for every input, accepted or refused. The lines that the program gives, one after the other until there is none, are those of the definition, and each is right by the second statement (`line_right`) for the line of the input in its place. The input is cut into lines without a loss. All proved code is total: it ends, and raises nothing, as long as there is memory and stack. What ties the program that runs to this is the type of `Program.next`, which [run.ml](run.ml) asks for one line after the other and which `said.txt` has in full: the lines from a place on are the one that it gives and then those from the later place on, which is further on in the input, and it ends only where no line is left. `Program.first` is the start of the input. The loop in `run.ml` that asks it and writes each line is read and tested, and not proved.

**The second statement** uses no function and no type of the definition for places, refusals, cells and figures. Each number is named by its place in the line.

| | Second statement |
|---|---|
| cell | the last line with the key; whether some line with the key has another value |
| villages of a list | the entries of 1 or more that do not stand before |
| largest of the villages | a value that some village has and none is above |
| mean and relative height | an inequality on both sides, in which a half goes up |
| rows of section 6 | each row is right by its kind; they are in order and no two alike; each pair of the source that has to be there is, and each village of ours |
| refusals | the numbers just outside the range |

**One answer only** (`no_other`): two lists of lines that are right by the second statement for one input are equal, character by character, refusals included. Also the ways to cut an input into lines and a line into words are the only ones (`no_other_lines`, `no_other_words`).

**What the words mean.** `words.ml` and `letters.ml`, which `build.sh` writes, have an equation for each word of the second statement, of the definition and of the laws on missing values. So a second statement that says less, or a limit that is put into the definition and the second statement alike, ends the build, until `build.sh` is changed too. `marks.py` takes the names of the words from the syntax tree of the compiler and looks that each of the 268 has its equation, with the parameters, the types and the text of its definition and nothing beside it, and that no type has a condition. A law can also say less through its premise or through a type. So `premises.ml` proves that accepted questions of each section exist for every choice, every `W` from 1 to 100,000 and every `S` from 0 to 1,000, with each layer absent or with 0 to 10,000,000 lines, 0 to 1,000 entries in each list and any number of watersheds that are asked for; their keys and values are all 1. In one of the two families for section 4 no line has a sector, as with an `S` of 0 none is allowed; in the other each has sector 1, and `S` is 1 or more. And the last part of `contract.ml` makes a thing of each type that a law ranges over from any parts, and names all forms of those with several.

**What the statements are read as.** [said.txt](said.txt) is what the compiler reads in all statements of `contract.ml`, with every name in full. It has the 24 types that they reach, all types and laws of `program.ml`, the names of the 255 words, and checksums of the statements of `contract.ml` and `premises.ml`, of the equations and of the definitions of all words. [said.py](../said.py) makes it anew in each build and compares it with the text that is kept here. So when a statement, a type or a word gets another meaning, the build stops, however the change is written. One word has no equation and stands there with its definition: `code_of`, which is a step on trust. After a wanted change the new text is `native/build/village_indicators/said.txt`, and `said_whole.txt` beside it has in full what has a checksum only.

**Limits**, written out in `build.sh` from the rule, of the definition: which of the reasons 11 to 13 refuses a question and in which order (`refused`); the sizes, for each layer of each section (`sizes_are`); the range of each field (`ranges_are`); that each line and field is held to it (`ranges_hold`). Which lines are no question stands in `is_question` and the words under it in `words.ml`.

This does not say that the one answer is the right one. Where both statements and `build.sh` misread the rule in one way, no proof fails, and only the examples can show it.

**Shared by both statements**: `cut` and `lines_from`, whose results a law fixes; the character at a place; whole numbers and lists of Vox. Alike in both, though in other words, are the order of the numbers in a line, the limits and the order of the reasons. All of it is written out in `build.sh`. Whether that is what the rule says, a reader and the examples have to tell.

## Tested only

- [run.ml](run.ml): no proof speaks of it. It is tested and read, and its checksum in `build.sh` only shows that it is the text that was read. `runner_test.py`, 471 checks, compares OUT byte for byte. Among them are one file for IN and OUT, pipes, a full disk, standard error closed, full or not read, a reader of OUT that goes away, links, IN or OUT named `-`, signals while it waits for IN, a file for which there is no memory, a full stack, files of 4,096, 65,536, 131,072 and 1,048,576 characters, a last line of blanks, a byte order mark, each of the 256 bytes in three places of a line, 41 names for IN and for OUT, such as `d.csv`, with commas and other signs between the numbers, an empty environment, and each word that stands in the program as the name of a setting, with four values. A fault that shows only for other sizes, names, settings or contents is not found.
- The largest inputs that were run, beside the limits that are proved only:

| | Run | Limit |
|---|---|---|
| characters of IN | 600,000,000 (604 MB of memory) | none in the rule |
| lines of IN | 200,000,000, with an OUT of 400,000,000 characters (1.2 GB) | none |
| one answer | 61,388,901 characters, of 2,500,000 villages (2.2 GB). One of 250,000,000 needs more than 3 GB | none |
| lines of one layer | 1,000,001, of each | 10,000,000, proved |
| villages of ours in section 6 | 2,500,000 | 10,000,000, proved |
| villages of one list | 1,000 and 1,001 | 1,000 |
| `W` and `S` | 100,000 and 100,001; 1,000 and 1,001 | 100,000 and 1,000 |
| watersheds asked for in one question | 200,001 in the tests, 1,000,001 by hand | none |

- Stack and memory, of which the proofs say nothing.
- `examples.py`: 3,259 questions, with all examples of the rule. The answers were worked out by hand from its words, or for tables of cases written down from them. They stand at the limits but that of 10,000,000 lines and on both sides, though not in each field, line and entry; in keys, values and lists that play no part in the answer; for each pair of neighbouring reasons in one question; with three and four lines of one key in which the first value comes again behind another one, in each field that is compared; with each layer missing and the others there, and there alone. Of some at a limit it is only checked that they are accepted. Numbers that other programs take for a mark, such as -1, -9999 and 65535, stand for villages and panchayats and, where the range allows them, for values. Layers, and the lists of section 6, with 100,001 and 1,000,001 lines are asked for, and 100,001 and 200,001 watersheds in one question of section 3.
- `model.py`, the rule once more in Python, by the same author: 50,000 random questions in `runner_test.py`, no difference. It finds slips and no wrong reading.
- `effects.py` changes each number of 8 questions alone. Every one leads to another answer but those listed there with the reason.
- `breaks.py` plants mistakes:

| Kind | | Rejected by |
|---|---|---|
| in the definition, most of them in the code too | 100 | a law, in Vox |
| in the code alone | 24 | the contract of the code, in Vox |
| in the second statement, which then says less | 29 | a law, in Vox |
| in the definition, the second statement and the laws alike | 14 | the words that `build.sh` writes out, in Vox, and `examples.py` 13 of them. The other is a limit whose question takes more than 3 GB |
| in `run.ml` | 54 | `runner_test.py` |
| in a program built without the laws | 31 | the test that is named |
| in the statements, or in a type or a word of them, so that they say less or could | 19 | `marks.py` or `said.py`. All proofs hold |
| steps on trust, laws that are not total or say less, an emptied second statement, files left out, links, names in other letters, a changed shared file, structures that are opened, names given twice or hidden, types with a condition, another `run.ml`, another text of the statements, another compiler, library, solver or interpreter | 67 | `build.sh` |

Five changes that are no mistake are accepted. Twenty-one more runs show that these change nothing, and that all but the words at the end would without the lines of `build.sh` for it: the cache of Vox, another library of OCaml, an old compiled file, `CDPATH`, another `python3` in the `PATH`, `BASH_ENV`, functions in the settings, a compiler whose name ends with a blank, a compiled file in the place of `model.py`, and words that could be meant to skip the new start. That a proof fails does not show that the law is false.

**Not run**: the questions with 10,000,000 lines in a layer, and one more, which take more than 3 GB. They are in `runner_test.py` and run with `BIG=1`, which `build.sh` does not set. With them stand 1,000,001 watersheds in one question; a question like it was run once by hand, and its answer was right. So the limit of 10,000,000 lines is proved of the definition and the code, and tried by no test.

- [against_reference.py](against_reference.py) asks a [second program](../../reference/report_indicators/README.md), which another author wrote from the rule alone, the same made-up questions, and compares every number and reason: about 29,000 questions, no difference. It sees all of 32 mistakes planted in a copy of the second program.

**The first review**, of version 1, found no wrong answer in the program, and none of its 40 changes to statements was accepted. Of its 20 changes to the code, six in `run.ml` were found by no test. A step on trust in `native/zones` passed when that folder was a link, and so did a step at the start inside `open struct ... end`. No example showed five mistakes: four in what is looked at though it plays no part, and one in a single value. Many lines of one village took long. All of these are planted in `breaks.py` or asked in the tests.

**The second review**, of version 2, found no wrong answer, and none of its 40 changes to statements was accepted. Four changes to `run.ml` passed: an input and an output cut above 270,000,000 characters, an answer of 60,000,000 characters or more left out, and the first line of a file named `.csv` passed over. A mistake in the code that three lines of one key would show was stopped by the proof but by no example. The README said that accepted questions exist for every `S`, and the proof began at 1. All of these are repaired, and the five mistakes are planted in `breaks.py`. This repair has not been reviewed.

It has seen no real figures of a tehsil.

## How the rule was read

- *Several watersheds in one line* of section 3 are one question here, and are refused together. The rule asks for one watershed. None is no question.
- *A `W` that is no whole number* is *Argument*, and a whole `W` below 1 in sections 4 and 5 is *Size*. In section 3 a `W` below 1 leaves no watershed that can be asked for, so it is *Argument*. *`S` that is no whole number* is *Argument*.
- *`full` that is blank* is *Range*, as the rule gives it only 0 and 1.
- *A sector that is not from 1 to S* is *Range* also in a line that is not full.
- *Areas with `equal`* have to be laid out as a layer, and nothing else of them is looked at: neither size nor range.
- *Words that are no whole numbers* are *Range* in section 6, which has no *Argument*, and in the place of a value, a key or an entry of a list.
- *Numbers of villages and panchayats* have no upper limit, and those below 1 are no villages.
- *A list with the count `M`* is a blank list.
- *Two rows with the same panchayat and village* cannot have different kinds. The order asks for the kind last, and it never decides.
- *`n` in section 5* is `W`, also when a layer is absent.

## Not said

- That a figure is about the watershed, village or unit that it is meant for. Whoever writes the questions has to see to it.
- Whether a layer is absent or empty. In section 4 this is the difference between `M` and 0, and the rule leaves it to whoever reads the layers.
- What section 8 of the rule tells a reader to look at, such as that a village with a sliver in the watershed counts, and that `skip` leaves villages out. The program gives `k` and `n` and no more.
- That the rule is what the team wants, or what CoRE Stack does.

## Trusted

Vox and Z3, the OCaml compiler and its system; bash, `/opt/homebrew/bin/python3`, and the tools of the system that `build.sh` calls, which have no checksum here; and the array library of Vox, whose ten files `build.sh` compares with a checksum. The three files of `native/zones` have a checksum too. One step on trust is compiled here, `code_of` in `native/zones/maps_spec.ml`: a character has a number, always the same. That it is the number of the byte is tested.

`build.sh` ends with an error in each of these cases:

- [trusted.py](../trusted.py) finds another such step, or a file or folder of the proof is a link or has its name in other letters.
- A file of this folder holds a module, a structure or an attribute that `build.sh` does not know, or opens anything but a file, or there is a file that is not in its list.
- `marks.py` finds a function that is not total, something that runs at the start, also in a structure that is opened or included, a name that is given twice or hides another, a type with a condition, a sign with a meaning of its own, or a word whose equation is gone or says something else than its definition.
- `said.py` finds that the compiler reads something else in the statements than [said.txt](said.txt).
- What is written out in `build.sh` does not follow from the laws and the definition of each word.
- A path has a blank or another unusual sign, or `order.txt` has other files than `build.sh`.
- `run.ml`, `marks.py` or `said.py` has another checksum than the text that was read.
- The compiler, its library and runtime, `areas/voxc` or Z3 has another checksum, or another interpreter is asked for.

`OTHER_VOX=1` allows the last of these, and the last line then says so. The folder of the build is made new each time. It starts itself again with an empty environment when it finds a setting besides `VOX`, `PYTHON`, `ONLY`, `OTHER_VOX`, `HOME` and `TMPDIR`. A `BASH_ENV` can still end a `bash build.sh` before its first line. Called by its name it does not read it.

What this does not catch is a second statement that is changed together with `build.sh`. So a reader has to read `contract.ml`, `words.ml` and `letters.ml` in `build.sh`. `build.sh` and `trusted.py` are not checked themselves, and of `marks.py` and `said.py` there is only a checksum.

## Speed

On a Mac mini that was also doing other work:

| | |
|---|---|
| section 3, 5,000 watersheds of 5 villages | 0.14 s |
| section 3, 100,000 watersheds of 8 villages | 5.2 s, 351 MB |
| section 3, 1,000 watersheds of 1,000 villages | 8.9 s |
| section 3, 8,000 watersheds that share one village with 8,000 alike lines in each layer | 0.09 s |
| section 3, one watershed asked for 1,000,001 times in one question | 12 s, 2.9 GB |
| section 4, 100,000 watersheds | 0.4 s |
| section 5, 100,000 watersheds | 1.2 s |
| section 6, 650,000 lines, 500 villages of ours, or 100,000 | 1.1 s, 3.0 s |
| section 6, 2,000,000 villages without a panchayat | 16 s, 1.8 GB |

The whole input and output are in memory. The time grows with the square of three things: the entries of one list, which the rule bounds; the digits of a number; and the villages or panchayats above 1,000,000,000,000,000 that leave the same rest when they are divided by it. 8,000 such villages take 1.9 s.
