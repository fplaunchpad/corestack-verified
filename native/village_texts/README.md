# The figures in the texts of the village and planning reports

The [rule](../../experiments/coverage/report_texts/rule_2.md) in Vox, sections 1 to 16, from the bytes of a file to the bytes given out. Section 17 is for readers of the figures and has nothing to calculate. These are the entries 318, 320 to 322, 324 and 326 to 331 of the catalogue and what was missing of 289, 292 and 319. What other folders prove, such as the trend and the mean shares of section 7, is [given](../../experiments/coverage/report_texts/boundary_2.md) here as an input.

These choices of the rule are arguments: `put`, `take`, `need`, `gaps`, `use`, `top`, `with`, and the limits. The others are fixed as the rule has them, such as two digits of a year, one name in two spellings, one watershed is enough, the acre and the scores 100, 66 and 33.

```
native/village_texts/build.sh             # proves everything, links the runner and tests it, about 3 min
python3 -I native/village_texts/breaks.py # deliberate mistakes, two at a time, about 50 min
```

## Input and output

`native/build/village_texts/village_texts IN OUT` writes one line for each line of IN. A line is one question. Words stand between blanks, tabs or returns. A number is a minus or none and then digits, of any size. `M` is -1000000000000.

Each line is `kind a b c d e` and three tables. The kind is the section of the rule. A table is `0` when it is absent, or `1 m` and m lines. A *bag* is a text or a list of numbers: `M`, or how many it has and then these, a text by the number of each character in Unicode. So `5 72 105 103 104 33` is `High!`. What a kind does not have is 0.

| Kind | a | b | c | d | e | Lines of table 1 | Tables 2 and 3 |
|---|---|---|---|---|---|---|---|
| 3 | | | | | | stamp and kind, two texts | |
| 4 | `from` | `to` | `put`: 0 `start`, 1 `days` | `take`: 0 `sum`, 1 `last` | `gaps`: 0 `strict`, 1 `skip` | `year month day length value` | |
| 5 | `la` | `lb` | `need`: 0 `both`, 1 `one` | `gaps` | | rows: `village` | census: `village p a b` |
| 6 | `W` | `gaps` | | | | villages asked for: `village` | lists: `watershed` and a list. Marks: `watershed m` |
| 7 | `l` | | | | | `r z t` | |
| 8 | `use`: 0 `name`, 1 `number`, 2 `either` | `low` | `high` | `top`: 0 `in`, 1 `out` | | `v` and the name, a text | |
| 9 | `le` | `lh` | | | | `e h` | |
| 10 | | | | | | settlement and type, two texts | |
| 11 | `least` | | | | | `share` | |
| 12 | `W` | | | | | patterns: `pattern kind` and a list of watersheds | |
| 13 | | | | | | four groups | |
| 14 | | | | | | `area` | |
| 15 | `with`: 0 `alone`, 1 `approved`, 2 `later` | | | | | `side status out` | |

Absent can be: the census, the lists, the marks and the patterns.

The answer is 0 and then these numbers. A *figure* is two, its value and its reason: 0 known, 1 no layer, 2 no line, 3 differ, 4 blank, 5 no answer, 6 not in the list of names.

| Kind | |
|---|---|
| 3 | for each work: year (a figure), kind |
| 4 | for each year kharif, rabi and zaid: value (a figure), `k`, `n`, days with a known value, days of the season |
| 5 | rows without a number; marked villages, their people, the first group, the second, the others (figures); `k`, `n`; then for each village its number and level (a figure) |
| 6 | villages with 1, with 0, with `M`; watersheds without a list; for each village its mark (a figure), `k`, `n` |
| 7 | for each watershed: score, flag (figures) |
| 8, 9 | for each line: class (a figure), score |
| 10 | how many groups; for each record its group; for each group its first record |
| 11 | percent of the rest, shown, over (figures); then in their order each share's place and percent |
| 12 | different stresses (a figure); for each watershed how many (a figure) |
| 13 | for each settlement: class (a figure), and for each group 1, 0 or `M` |
| 14 | for each area: acres, km² (figures) |
| 15 | side 1: pending, submitted, approved, reverted, rejected, without a status; side 2 the same; left out |

Example 7.1 is `7 300000 0 0 0 0 1 1 300001 300001 0 0 0`, and its answer `0 100 0 1 0`.

**Refusals** are one number alone. The first that holds is given: 2, no question (a line in none of these formats, also an empty one); 11, *Argument*; 12, *Size*; 13, *Range*.

The program prints `done` and ends with 0, also when questions were refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, a reader of OUT goes away, the stack is full or anything else fails. A signal to stop ends it as the system does, and so does a want of memory. `-` is a file with this name. OUT is opened when all its lines are there, so it is as it was when IN cannot be read or the stack is full. After a full disk it can be there in part. IN and OUT can be one file, and then a failure to write loses the input.

## Files

| | |
|---|---|
| [cell_spec.ml](cell_spec.ml), [words_spec.ml](words_spec.ml), [rule_spec.ml](rule_spec.ml), [question_spec.ml](question_spec.ml), [text_spec.ml](text_spec.ml) | the definition: sections 1 and 2; cleaning, dates and names; sections 3 to 15; reading, refusing (16) and answering; characters. Most of it is also the code |
| [tree.ml](tree.ml), [sort.ml](sort.ml), [rank_laws.ml](rank_laws.ml), [index.ml](index.ml), [scan.ml](scan.ml), [writing.ml](writing.ml), [program.ml](program.ml) | code that does the same faster: lines in a tree by their keys, names sorted by merging and found in a tree, answers with these, words read, numbers written, line after line |
| [plain.ml](plain.ml), [plain_texts.ml](plain_texts.ml), [plain_answers.ml](plain_answers.ml) | the second statement: places, refusals and cells; texts; answers. The first half of [whole_laws.ml](whole_laws.ml) and parts of [text_laws.ml](text_laws.ml) say it for characters |
| the other `_laws` files | that both say the same; [unique_laws.ml](unique_laws.ml) and [same_laws.ml](same_laws.ml), that the second allows one answer; [heart_laws.ml](heart_laws.ml), section 2 |
| [build.sh](build.sh) | the checks, and the contract written out once more |
| [model.py](model.py), [examples.py](examples.py), [effects.py](effects.py), [runner_test.py](runner_test.py), [marks.py](marks.py), [breaks.py](breaks.py) | tests, and what looks at the proofs |
| [run.ml](run.ml) | opens files and writes, not proved |

## Proved

**One contract**, `contract` in [build.sh](build.sh), for every input, accepted or refused. The lines that the program gives, one after the other until there is none, are those of the definition, and each is right by the second statement (`line_right`) for the line of the input in its place. The input is cut into lines without a loss. All proved code is total: it ends, and raises nothing, as long as there is memory and stack.

**The second statement** uses no function and no type of the definition for places, refusals, texts, cells and figures. Each number is named by its place in the line.

| | Definition | Second statement |
|---|---|---|
| cleaned text | a new text, made in four steps | none is made: the characters are read one by one, and a space counts when a letter was in front of it and one follows |
| letters | plus 32 | by the place in the alphabet |
| dates of a season | a count of days since a fixed day | goes on from one day to the next |
| days in a season | the common part of two spans | how many days of the period lie in it |
| rounding | a division | an inequality on both sides, in which a half goes up |
| cell | all lines with the key, compared | the last line with the key; whether another differs |
| villages, stresses, groups | a list of those seen | the entries that do not stand once more in front or behind |
| order of the shares and groups | sorted by insertion | by counting how many are in front |
| acre | 390,625,000 / 158,080,329 | 4,840 × 0.9144² m² |
| refusals | what is in the range | the numbers just outside it |

**One answer only** (`no_other`): two lists of lines that are right by the second statement for one input are equal, character by character, refusals included. Also the ways to cut an input into lines and a line into words are the only ones (`no_other_lines`, `no_other_words`).

**Section 2** ([heart_laws.ml](heart_laws.ml), and the laws from `cells` to `section_14_areas` in the contract). For each figure of the answer to an accepted question the value is `M` exactly when the reason is not 0, and the law says when the reason is which: that of the first missing input, or 5. With `skip` a missing place gives no reason while another is known (`gaps`). For sums this rests on the ranges of the rule: a season has at most 123 days, so no sum comes near to `M`. The kind of a work, the counts, and the numbers of section 15 are no figures and never `M`.

**What the words mean.** `words.ml` and `letters.ml`, which `build.sh` writes, have a general equation for each word that ten files define with `[@def]`: the eight of the definition and of the second statement, and `text_laws.ml` and `whole_laws.ml`, whose words on characters make up `line_right`. These are 383 words, also the small ones. None is held by an example only. The words of the faster code and of the other laws have none, as no statement in `build.sh` is made of them but `is_place`, from where the program reads on, and `stands`, a condition of the laws.

`marks.py` checks that no equation is missing and that each is whole. It takes the names from the syntax tree of the compiler, so it does not matter how a word is written. An equation has to have the parameters and types of the definition and, in one bracket, its text, sign by sign but for the names of modules. Nothing else may stand in the two files, and an equation may name no word that has none. So a missing equation ends the build, and so does one with `|| true` or a condition behind it, one that explains a word by itself, one for a type that hides a condition, and one by a word without an equation. That is all this check is worth: it does not say that the definition is the right one. That a reader has to tell.

**Limits and tables**, in `contract.ml` from the rule, of the definition: which reason refuses a question and in which order (`refused`), and that nothing else does; the arguments; the sizes; the range of each number; the three classes and the names that count as none, letter by letter; that a kind of work is the number of its name among seven; which signs change in a text. The names of the seven kinds and of the months, and which lines are no question, stand in `words.ml`.

**The types carry no condition.** For each type that a law ranges over `contract.ml` makes a thing from any parts (`any_line`, `any_view` and others), and lists the forms of those that have several.

**The conditions of the laws can be met.** `premises.ml` in `build.sh` has an accepted question of each section with any number of lines from 0 to the limit of the rule (`met_alike`, `met_periods`, `met_villages`).

This does not say that the one answer is the right one. Where both statements and `build.sh` misread the rule in one way, no proof fails, and only the examples can show it.

**Shared by both statements**: `cut` and `lines_from`, whose results a law fixes (`cut_into`, `is_cut`); the character at a place; whole numbers and lists of Vox. Alike in both, though in other words, are the order of the numbers in a line, the limits and the order of the reasons. All of it is written out in `build.sh`. Whether that is what the rule says, a reader and the examples have to tell.

## Tested only

- [run.ml](run.ml): no proof speaks of it. It is tested and read, and its checksum in `build.sh` only shows that it is the text that was read. `runner_test.py`, 493 checks, compares OUT byte for byte. Among them are one file for IN and OUT, pipes, a full disk, standard error closed, a reader of OUT that goes away, links, IN or OUT named `-`, signals, a full stack, a file of 300,000,000 blanks, one of 130,000,000 empty lines with an answer of 260 MB, an answer of more than 1,000,000 numbers, each of the 256 bytes in three places of a line, names for IN and OUT such as `d.csv`, an empty environment, and each word that stands in the program as the name of a setting, with four values. The tests would not find a fault that shows only for other sizes, names, settings or contents.
- Stack and memory, of which the proofs say nothing. Memory that ends in the middle of the work, and a signal in the middle of writing OUT, were not tried.
- **The limit of 10,000,000 lines was never reached by a run.** It is proved. `BIG=1` asks for 10,000,001 lines, takes more than 3 GB, and was not run. Questions with 100,000 lines were, and those with 10,000 and 10,001 periods, 1,000 and 1,001 shares and characters, and 100,000 and 100,001 entries of a list.
- `examples.py`: 5,438 questions, with all examples of the rule. The answers were worked out by hand from its words. About 3,000 are at the ends of the ranges, and their answers come from a short line of Python that says the words of the rule: for each number with a range the least, the next one, the one before the largest and the largest, in a question whose answer depends on it, and for wide ranges each power of ten with its neighbours. Two ends have no such question. A first day before 1 July 1900 or after 30 June 2201 is in no season that can be asked for. And of 9,999,999 and 10,000,000 lines there is none, because of their size. The others stand at the limits and on both sides, for neighbouring reasons of a cell and of a refusal, and with each input of a figure missing alone. Others are signs that look like a hyphen, a space or a letter, leap years, the first and last day of each season, and villages such as 999999, twice. For each list of words in the rule there are words near it that a programmer might add, such as `null`, `none`, `unknown`, `others`, `n.a.` and a long dash: as a stamp, as a kind, as a class, as a settlement and as a type. Each two digits of a year are there, and years such as 1969, 1970 and 2038.
- `model.py`, the rule once more in Python, by the same author: 50,000 random questions in `runner_test.py`, no difference. It finds slips and no wrong reading.
- `effects.py` changes each of 333 numbers of 16 questions alone. Every one leads to another answer but those listed there with the reason, such as a line for another village. For 34 changes it says which numbers of the answer move, and that no other does.
- [against_reference.py](against_reference.py) asks a [second program](../../reference/report_texts/README.md), which another author wrote from the rule alone, the same made-up questions, and compares every number, reason and refusal: 78,000 questions, no difference. It sees all of 44 mistakes planted in a copy of the second program. The first run found one, about the village 3/2 asked for twice, which the rule had left open; the rule now says *Range*. Most lists that are too long are not compared.
- `breaks.py` plants mistakes:

| Kind | | Rejected by |
|---|---|---|
| in the definition, most of them in the code too | 135 | a law, in Vox |
| in the faster code alone | 25 | its contract, in Vox |
| in the second statement, which then says less | 30 | a law, in Vox |
| in the definition, the second statement and the laws alike | 16 | the words that `build.sh` writes out, in Vox, and `examples.py` 15 of them. The other is the limit of 10,000,000 lines |
| in `run.ml` | 46 | `runner_test.py` |
| a word more in a list, a village of 2 people that is never marked, or another class at the largest distance, in the definition, both statements, the laws and `build.sh` alike | 4 | `examples.py`, as all proofs pass |
| in a program built without the laws | 16 | the test that is named |
| steps on trust, laws that are not total or say less, files left out, shared files that are changed, links, other names, names given twice or hidden, types with a condition, words without an equation or with a weak one, an emptied test, another `run.ml`, another compiler, library, solver or interpreter | 87 | `build.sh` |

Three changes that are no mistake are accepted. Twenty-one more runs show that a setting of the caller, an old file or a planted compiled file changes nothing, and that all but one would without the lines of `build.sh` for it. That a proof fails does not show that the law is false. The first run of `breaks.py` showed three gaps in the examples: a blank in front of a known value in two lines of one key, one known village among many with `skip`, and a village 999999 that comes twice. Examples for them are in `examples.py`.

**The first review**, of version 1, found no wrong answer. Of its 60 changes none was accepted. It ran the program on the published works, census, fortnights and watersheds of Chintamani. No survey of villages, distances to schools or plan was there to run. It showed that

- `null` as a name that counts as none, put into the definition, the second statement, the laws and `build.sh` alike, passed the whole build, as no example had it. This is planted in `breaks.py`, and the examples have such words;
- a new word without an equation passed when it was written in another way than `build.sh` looked for. Twelve ways are planted;
- one very long number took long. The program reads 15 digits at a time, and takes 5 s and not 20 s for 400,000 digits.

**The second review**, of version 2, found no wrong answer either. It listed 60 other changes, and ran most of them. Two, made alike in all files and in `build.sh`, passed the whole build: a village of 1 or 2 people that is never marked, and class 2 for class 3 at the largest distance. Both are planted in `breaks.py`, and the examples at the ends of the ranges find them. A mistake that is made alike everywhere, and shows only for numbers that no example has, would still pass. It also showed that

- the check of the words took weak equations, such as `... || true`. Nine ways are planted, and the equation of `append` that is left out;
- a test or `marks.py` could be emptied without an error. Each has its checksum in `build.sh`, and an emptied one of each is planted.

## How the rule was read

**Texts.** The rule speaks of characters and not of bytes. So a text is given as the numbers of its characters, and nothing is decoded here: who writes IN decodes the file. A number that is no Unicode character (below 0, above 1,114,111, or 55,296 to 57,343) makes the line no question. The limit of 1,000 counts these numbers. IN itself is bytes, and a byte that is no digit, minus, blank, tab, return or line feed makes its word no number.

**Where the rule left room.**

- *Several watersheds, villages or settlements in one line* (sections 7, 9 and 13) are one question and refused together. The rule asks for one. The limit is that of a list, 10,000,000.
- *A word that is no whole number* is *Argument* in the place of an argument, and *Range* in the place of a key, a value or an entry of a list. In the place of a kind of question, a count, the 0 or 1 in front of a table or a character the line is no question.
- *An argument or a table that the section does not have* is 0, or the line is no question.
- *An absent list of works, periods, rows, villages asked for or records* is no question. The rule lets only layers and patterns be absent.
- *`M` asked for twice* in section 6 is one number twice, so *Size*. The rule compares only whole numbers, so two words that are none are *Range*.
- *`M` for the list of a pattern* (section 12) is *Range*, as the rule names no `M` there. An empty list is taken.
- *A list of a watershed that is `M` in one line and known in another* differs, as for numbers.
- *Keys of the lists and marks in section 6* have no upper limit.
- *The percent of an `M` share* is `M` without a reason of its own.
- *Spaces at the end of a stamp* have no effect, as nothing behind the space is looked at. They matter only for a blank stamp.
- *`strict` over villages* (section 5): the reason is that of the first village without a level, in the order of the rows.
- *Section 4, days with a known value*: they count for each question, also when the period is no place of it, as the rule says.

No contradiction was found in sections 1 to 16.

## Not said

- How the sentence of a report goes on after its figure, and in which words.
- That an input is true: that the shares and the trend of section 7 come from the programs that prove them, that a stamp is the day of the work, or that a number is in the unit that it is meant for.
- Whether a layer is absent or empty, how a file is decoded, and which cells of a sheet are `M`.
- That a percent, shown in hundredths, adds up with the others. Each is rounded alone.
- That the rule is what the team wants, or what CoRE Stack does.

## Trusted

Vox and Z3, the OCaml compiler and its system; bash, `/opt/homebrew/bin/python3`, and the tools of the system that `build.sh` calls, which have no checksum here; `trusted.py`, which other folders share; and the array library of Vox and three files of `native/zones`, which `build.sh` compares with checksums. These are all files from outside this folder that are compiled. One step on trust is compiled here, `code_of` in `native/zones/maps_spec.ml`: a character has a number, always the same. That it is the number of the byte is tested.

`build.sh` ends with an error when

- [trusted.py](../trusted.py) finds another such step, when its last line is not the expected one, when a file or folder is a link or has another name than `order.txt` says, when a file is in this folder that it does not know, or when a shared file has another checksum;
- a file of the proof holds a module or a structure, opens anything but a file, has an attribute that is not known, or has the name of a module of the compiler;
- `marks.py` or a test has another checksum than the text that was read;
- `marks.py` finds a word without a whole equation, a function that is not total, something that runs at the start, a name that is given twice in a file, or one that hides a name of a file that is opened, or of Bigint;
- what is written out in `build.sh` does not follow;
- `run.ml` has another checksum than the text that was read;
- a path has an unusual sign, or the compiler, its library and runtime, `areas/voxc`, Z3 or the interpreter is not the known one. For the interpreter only its place is compared. The assembler, the linker and the libraries of the system are not compared. `OTHER_VOX=1` allows another compiler, and the last line then says so.

It makes its folder new, and starts itself again with an empty environment when it finds a setting besides `VOX`, `PYTHON`, `ONLY`, `OTHER_VOX`, `HOME` and `TMPDIR`; no word skips that. The tests take no compiled file of Python that lies about.

Who changes a second statement or a check together with `build.sh` passes. So a reader has to read `contract.ml`, `words.ml` and `letters.ml` in `build.sh`. `build.sh` and `trusted.py` are not checked themselves, and of `marks.py` and the tests only that they are the texts that were read.

## Library and speed

Taken as they are from [native/village_records](../village_records/README.md): `text_spec.ml`, `writing.ml`, `program.ml`, `text_laws.ml`, `same_laws.ml`. With changes: `scan.ml`, which reads long numbers faster here, `cell_spec.ml`, `tree.ml`, `sort.ml`, `whole_laws.ml`, `run.ml`, `marks.py`, `build.sh`, `breaks.py` and the frame of the tests. The array library and `native/zones` as they are.

What did not fit:

- The trend of [native/indicators](../indicators/README.md). The rule takes the trend of section 7 as an input, so no trend is worked out here. That program gives it, and the caller hands it on.
- The blocks of [native/library](../library/README.md), such as its sums by key and its rounding. They work on arrays of machine numbers. Here numbers have no bound, stand in lists and can be missing for six reasons.

One question on a Mac mini that was also doing other work, with the time of `model.py` in it:

| Question | Time |
|---|---|
| 3, 100,000 stamps | 2.5 s |
| 4, 10,000 periods and 100 years | 0.6 to 0.7 s |
| 5, 100,000 villages with as many lines of the census | 1.5 s |
| 5, one village 100,000 times, with as many lines | 0.6 s |
| 6, 100,000 villages in 5,000 lists | 1.1 s |
| 6, one village in 100,000 lists | 1.2 s |
| 8, 100,000 names | 1.0 s |
| 10, 100,000 records, mixed names | 2.9 s |
| 11, 1,000 shares | below 0.1 s |
| 12, 100,000 lines of patterns | 0.8 s |

The whole input and output are in memory. A long line needs a deep stack, which OCaml looks through again and again, so the time grows somewhat faster than the number of words. One long number is worse: its time grows with the square of its digits. 400,000 digits take 3 to 5 s, and 1,000,000 take 16 to 36 s, the longer times on a busy machine. It cannot be cut short, as the rule gives no limit to a key in section 6 and to an entry of its lists, and compares them.
