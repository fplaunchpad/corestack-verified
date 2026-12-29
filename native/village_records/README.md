# Records of villages, and the figures of watersheds that go with them

The [rule](../../experiments/coverage/places/rule_2.md) in Vox, sections 1 to 9, from the bytes of a file to the bytes given out. These are entries 346, 347, 348 and 349 of the catalogue, and what was missing of 129 and 131. What rests on positions and shapes is [rule 1](../../experiments/coverage/places/rule_1.md), and not here.

These choices of the rule are arguments: `quiet`, `repeat`, `gaps`, `weigh`, `from`, `least`, `lo`, `hi` and the allowed names. These are fixed as the rule has them, and cannot be chosen: two records of one village are one row, and what differs is missing; a village in two pieces has two rows; one number decides the village (section 3); a village without a record has missing totals (section 4); an absent column is reported, how names are cleaned, and that nothing is corrected (section 5); a watershed at the limit is too small (section 7); each pixel counts the same (section 8).

```
native/village_records/build.sh             # proves everything, links the runner and tests it, about 2 min
python3 -I native/village_records/breaks.py # deliberate mistakes, two at a time, about 31 min
```

## What section 2 guarantees

One block, `cell` and `figure` in [cell_spec.ml](cell_spec.ml), says what is missing. The other sections use it. [heart_laws.ml](heart_laws.ml) and the contract in `build.sh` prove, for layers in the ranges of section 9, which those of every accepted question are (`accepted_is_fine`):

- **The value is `M` exactly when the reason is not 0** (`honest`), so a missing figure is never a number and a known one never `M`. Laws: `cells`, `section_3_coverage`, `section_4_sums`, `section_6_figures`, `section_7_area`, `section_7_flag`, `section_8_figures`.
- **0 is never used for missing**, but where the rule says so: a blank count with `quiet` = 1 (`section_4_quiet`), and the flags of a small watershed (`section_7_flag`).
- **The reason is that of the first missing cell**, in the order in which the rule names them (`rests_on`), or 5 for no answer. The reasons of a cell are looked at in the order 1, 7, 2, 3, 4 (`cells`, `cell_reasons`).

These figures keep to it: the values of section 3, the sums of section 4 once a blank with `quiet` is 0, and `x` × `p` of a place in section 6. These depart from it, as the rule says, each with a law of its own:

| Departs | How |
|---|---|
| coverage, section 3 | it has no cells. 1 without a layer, and this before 5 for no rows |
| animals and mean, section 6, and heights, section 8 | lists with gaps. With `skip` a missing place gives no reason while another is known (`sections_6_and_8_gaps`). No place is 5. With people of 0 the mean is 5, but with `strict` a missing place comes first |
| area, section 7 | with `each` the reason is that of `shape`. With `column` one known `own` decides for all |
| flags, section 7 | a small watershed has 0, whatever its terrain is |

With `skip` a figure can rest on fewer places than there are. A reader sees it only in `k` and `n`. No number says which places were missing. The entries of section 5 have no reasons. That `M`, a blank text and `no data` count as missing and as nothing else is in the definition, the second statement and `missing_names`.

## Input and output

`native/build/village_records/village_records IN OUT` writes one line for each line of IN. A line is one question. Words stand between blanks, tabs or returns. A number is a minus or none and then digits, of any size. `M` is -1000000000000.

Each line is `kind a b c d`, then a first and a second table. A table is `0` when it is absent, or `1 m` and m lines. A line is a key and its fields. What has no meaning is 0, and a table that the kind does not have is `0`.

| Kind | Section | a | b | c | d | First table | Second table |
|---|---|---|---|---|---|---|---|
| 3 | 3 | `F` | | | | rows: `village` | records: `village F v1 ... vF`, the count F in each line |
| 4 | 4 | `quiet` | | | | villages asked for: `village` | `village` and ten counts |
| 51 | 5, numbers | 1 if there is a `lo`, else 0 | `lo`, or 0 | 1 if there is a `hi`, else 0 | `hi`, or 0 | the column: `1 v`, `0 0` for `M`, `2 0` for `N` | |
| 52 | 5, names | | | | | allowed names: `1 n s1 ... sn` | the column: `1 n s1 ... sn`, `0 0` for `M` |
| 6 | 6 | `repeat`: 0 `once`, 1 `each` | `gaps`: 0 `strict`, 1 `skip` | `weigh`: 0 `equal`, 1 `people` | | rows: `village group` | records: `village a x p c` |
| 7 | 7 | `W` | `from`: 0 `own`, 1 `shape`, 2 `each`, 3 `column` | `least` | | areas: `watershed own shape` | terrain: `watershed label` |
| 8 | 8 | `gaps` | | | | heights: `h` | |

A text is given as how many signs it has and the number of each in Unicode. Absent can be: the records of kinds 3, 4 and 6, the columns, both layers of kind 7, and the heights.

The answer is 0 and then these numbers. A figure is two, its value and its reason.

| Kind | |
|---|---|
| 3 | rows, without a number, matched, coverage (a figure); villages, matched, coverage (a figure); keys in no row; then for each row its state and a figure for each field |
| 4 | for each village asked for: cattle, buffalo, sheep, goats, pigs, large, small, all (figures); how many counts are known |
| 51 | `ok` (a figure), and unless the column is absent: missing, no number, below, above, the first place |
| 52 | `ok` (a figure), and unless the column is absent: the number of each allowed name, missing, other, the place of the first other |
| 6 | for each group: its number, rows, places, matched; animals (a figure), `k`; mean (a figure), `k`; how many of class 1, 2, 3 and missing |
| 7 | for each watershed: area, plains, slopes (figures) |
| 8 | lowest, highest, mean (figures), `k`, `n` |

Reasons of a figure: 0 known, 1 no layer, 2 no line, 3 differ, 4 blank, 5 no answer, 7 no number. These are also the states of a row.

Example 8.1 is `8 1 0 0 0 1 4 70025 70075 -1000000000000 71050 0`, and its answer `0 700250 0 710500 0 703833 0 3 4`.

**Refusals** are one number alone. The first that holds is given: 2, no question (a line in none of these formats, also an empty one); 11, *Argument*; 12, *Size*; 13, *Range*.

The program prints `done` and ends with 0, also when questions were refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, a reader of OUT goes away, the stack is full or anything else fails. A signal to stop ends it as the system does, and so does a want of memory. `-` is a file with this name. OUT is opened when all its lines are there, so it is as it was when IN cannot be read or the stack is full. After a full disk it can be there in part. IN and OUT can be one file, and then a failure to write loses the input.

## Files

| | |
|---|---|
| [cell_spec.ml](cell_spec.ml), [rule_spec.ml](rule_spec.ml), [column_spec.ml](column_spec.ml), [question_spec.ml](question_spec.ml), [text_spec.ml](text_spec.ml) | the definition: sections 1 and 2; sections 3, 4, 6, 7 and 8; section 5; reading, refusing and answering; characters. Most of it is also the code |
| [tree.ml](tree.ml), [sort.ml](sort.ml), [index.ml](index.ml), [scan.ml](scan.ml), [writing.ml](writing.ml), [program.ml](program.ml) | code that does the same faster: lines in a tree by their keys, groups in order, answers with both, words read, numbers written, line after line |
| [plain.ml](plain.ml) | the second statement, about the numbers of a line and of its answer. The first half of [whole_laws.ml](whole_laws.ml) and parts of [text_laws.ml](text_laws.ml) say it for characters |
| the other `_laws` files | that both say the same; [unique_laws.ml](unique_laws.ml) and [same_laws.ml](same_laws.ml), that the second allows one answer; [heart_laws.ml](heart_laws.ml), section 2 |
| [build.sh](build.sh) | the checks, and the contract written out once more |
| [model.py](model.py), [examples.py](examples.py), [effects.py](effects.py), [runner_test.py](runner_test.py), [marks.py](marks.py), [breaks.py](breaks.py) | tests, and what looks at the proofs |
| [run.ml](run.ml) | opens files and writes, not proved |

## Proved

**One contract**, `contract` in [build.sh](build.sh), for every input, accepted or refused. The lines that the program gives, one after the other until there is none, are those of the definition, and each is right by the second statement (`line_right`) for the line of the input in its place. The input is cut into lines without a loss. All proved code is total: it ends, and raises nothing, as long as there is memory and stack.

**The second statement** uses no function and no type of the definition for places, refusals, cells and figures. Each number is named by its place in the line.

| | Second statement |
|---|---|
| cell | the last line with the key; whether some line with the key has another value |
| rounding | an inequality on both sides, in which a half goes up |
| different villages, different keys | the entries that do not stand once more behind |
| groups | each the next larger number that some row has, and `M` at the end |
| lowest, highest | some pixel has it, and none is lower or higher |
| flags | the labels by their numbers, and 0 at or below the limit |
| names | compared sign by sign, without a cleaned text, a letter by its place in the alphabet |
| refusals | the numbers just outside the range |

**One answer only** (`no_other`): two lists of lines that are right by the second statement for one input are equal, character by character, refusals included. Also the ways to cut an input into lines and a line into words are the only ones (`no_other_lines`, `no_other_words`).

**What the words mean.** `words.ml` and `letters.ml`, which `build.sh` writes, have an equation for each of the words that the second statement is made of, from the number at a place up to `answer_says` and `line_right`, for those of the definition, and for `honest`, `rests_on`, `is_up` and `is_fine` of the laws about missing values. The words of `tree.ml`, `sort.ml`, `index.ml`, `scan.ml`, `writing.ml` and of the other files of laws have none, as no statement in `build.sh` is made of them. The only one that is, `is_place`, says from where the program reads on. So a second statement that says less, or a limit that is put into the definition and the second statement alike, ends the build, until `build.sh` is changed too.

**Limits and lists**, in `contract.ml` from the rule, of the definition: which of the reasons 11 to 13 refuses a question and in which order (`refused`), and that nothing else does; the arguments; the allowed names; the sizes; the range of each field; which signs change in a name, and what `no data` is. Which lines are no question stands in `words.ml`.

**The types carry no condition.** For each type that a law ranges over `contract.ml` makes a thing from any parts (`any_line`, `any_view` and others), and lists the forms of those that have several.

**The conditions of the laws can be met.** `premises.ml` in `build.sh` has an accepted question of each kind, and cells and layers for the laws of section 2.

This does not say that the one answer is the right one. Where both statements and `build.sh` misread the rule in one way, no proof fails, and only the examples can show it.

**Shared by both statements**: `cut` and `lines_from`, whose results a law fixes (`cut_into`, `is_cut`); the character at a place; whole numbers and lists of Vox. Alike in both, though in other words, are the order of the numbers in a line, the limits and the order of the reasons. All of it is written out in `build.sh`. Whether that is what the rule says, a reader and the examples have to tell.

## Tested only

- [run.ml](run.ml): no proof speaks of it. It is tested and read, and its checksum in `build.sh` only shows that it is the text that was read. `runner_test.py`, 455 checks, compares OUT byte for byte. Among them are one file for IN and OUT, pipes, a full disk, standard error closed, a reader of OUT that goes away, links, IN or OUT named `-`, signals, a full stack, a file of 300,000,000 blanks (304 MB of memory), one of 130,000,000 empty lines with an answer of 260 MB (671 MB), an answer of 1,000,000 values, each of the 256 bytes in three places of a line, 41 names for IN and for OUT, such as `d.csv`, with commas and other signs between the numbers, an empty environment, and each word that stands in the program as the name of a setting, with four values. The tests would not find a fault that shows only for other sizes, names, settings or contents.
- Stack and memory, of which the proofs say nothing. Memory that ends in the middle of the work, and a signal in the middle of writing OUT, were not tried.
- **The limits of 10,000,000 lines and of 1,000,000,000 heights were never reached by a run.** They are proved. `BIG=1` asks for 10,000,001 rows and as many watersheds, takes more than 3 GB, and was not run. Lists of 1,000,001 were.
- `examples.py`: 1,054 questions, with all examples of the rule. The answers were worked out by hand from its words. They stand at each limit and on both sides, for each pair of neighbouring reasons of a cell and of a refusal, in late fields and lines and in both tables; with each number of a village, a watershed or a list of heights missing alone beside one that has all, for each choice of the arguments: blank, and but for heights also by two lines that differ. Of some at a limit it is only checked that they are accepted. Others are signs that look like a hyphen, a space or a letter, and numbers that other programs take for a mark, such as -1 and -9999; names such as `NA` and `null`; villages such as 999999, twice; one known place among up to 20,001 and one missing among as many; and halves with divisors up to 100,000.
- `model.py`, the rule once more in Python, by the same author: 50,000 random questions in `runner_test.py`, no difference. It finds slips and no wrong reading.
- `effects.py` changes each number of 11 questions alone. Every one leads to another answer but those listed there with the reason, such as a line for another village. For 22 changes it says which numbers of the answer move, and that no other does.
- `breaks.py` plants mistakes:

| Kind | | Rejected by |
|---|---|---|
| in the definition, most of them in the code too | 82 | a law, in Vox |
| in the code alone | 21 | the contract of the code, in Vox |
| in the second statement, which then says less | 25 | a law, in Vox |
| in the definition, the second statement and the laws alike | 21 | the words that `build.sh` writes out, in Vox, and `examples.py` 20 of them. The other is the limit of 10,000,000 lines |
| in `run.ml` | 46 | `runner_test.py` |
| in a program built without the laws | 14 | the test that is named |
| steps on trust, laws that are not total or say less, files left out, shared files that are changed, links, other names, names given twice or hidden, types with a condition, another `run.ml`, another compiler, library, solver or interpreter | 54 | `build.sh` |

Three changes that are no mistake are accepted. Twenty-one more runs show that a setting of the caller, an old file or a planted compiled file changes nothing, and that all but one would without the lines of `build.sh` for it. That a proof fails does not show that the law is false.

- [against_reference.py](against_reference.py) asks a [second program](../../reference/places/README.md), which another author wrote from the rule alone, the same made-up questions, and compares every number and reason: 42,000 questions, no difference. Of 32 mistakes planted in a copy of the second program it sees all. Lists that are longer than the rule allows are not compared.

It has seen no real records of a tehsil.

**The first review**, of version 1, found no wrong answer in the program. Of its 60 changes none was accepted with a wrong result. It showed that a false step in `native/zones` could pass the whole build in three ways: by a type in front of the step that is allowed, by a link in the place of the folder, and by the ending `.ML`. It also found that no example had a place without an index and with people, that many rows and lines of one village took long, and that a planted compiled file could stand for `examples.py`. All of these are planted in `breaks.py` or asked in `examples.py`.

**The second review**, of version 2, found no wrong answer and no way past the proof. None of its 40 changes to statements was accepted. Five changes to `run.ml` passed: an input cut above 250 MB, an output cut above 200 MB, answers left out behind 150 MB, commas read as blanks in a file named `.csv`, and a setting that names another IN. Five changes made alike in the definition and both statements were stopped by `build.sh` but by no example. All ten are planted in `breaks.py`, and the tests and examples find them.

## How the rule was read

- *Several villages in one line* are one question in section 4, and are refused together. The rule asks for one village. It gives no limit for their number, and there is none.
- *`M`, `N` and `none` in section 5* are given apart from the number, as a column can hold -10^12. So `1 -1000000000000` is a number (5.10), and `0 0` is missing. A limit `none` with another number than 0 beside it is *Argument*.
- *A word that is no whole number* is *Argument* in the place of an argument, a village asked for in section 4 or a sign of an allowed name, and *Range* in the place of a key, a value or a sign of an entry. In the place of a section, a count or the 0, 1 or 2 in front of a table or an entry the line is no question.
- *The signs of a text* can be any whole number. The rule gives them no range.
- *An absent list of rows, of villages asked for or of allowed names* is no question. The rule lets only layers, columns and the map of heights be absent.
- *A missing or low village and no layer* (section 3): the state is 1, as the table of section 2 has it, but the row counts among those without a number, as example 3.6 has it.
- *A key 0 in section 3* is a village without a number when it is a row, and *Range* when it is in the records.
- *`strict` with people of 0* (section 6): a missing place comes before the reason 5, as section 2 says.
- *A layer with a line that nobody asks for* can still refuse a question, as section 9 says.

No contradiction was found in sections 1 to 9.

## Not said

- That a number of a village is the right one, that the records are those of the map, or that a figure is in the unit that it is meant for. *Matched* means that the number was found.
- Whether a layer is absent or empty, and what in a file is `N`. The rule leaves this to whoever reads the file.
- Anything about section 10 of the rule.
- How the labels of the terrain, the pixels of a watershed or its outline come about. Those proofs are in the folders that the rule names, and nothing joins them to this one.
- That the rule is what the team wants, or what CoRE Stack does.

## Trusted

Vox and Z3, the OCaml compiler and its system; bash, `/opt/homebrew/bin/python3`, and the tools of the system that `build.sh` calls, which have no checksum here; `trusted.py`, which other folders share; and the array library of Vox and three files of `native/zones`, which `build.sh` compares with checksums. These are all files from outside this folder that are compiled. One step on trust is compiled here, `code_of` in `native/zones/maps_spec.ml`: a character has a number, always the same. That it is the number of the byte is tested.

`build.sh` ends with an error when

- [trusted.py](../trusted.py) finds another such step. It reads files that end in `.ml` in folders that are no links, so `build.sh` also ends when a file or folder is a link or has another name than `order.txt` says, letter by letter, when a file is in this folder that it does not know, and when a shared file has another checksum. What the allowed step says rests on the types in front of it, and these stand in the shared files;
- a file of the proof holds a module or a structure, opens anything but a file, has an attribute that is not known, or has the name of a module of the compiler;
- `marks.py` finds a function that is not total, something that runs at the start, a name that is given twice in a file, or one that hides a name of a file that is opened, or of Bigint;
- what is written out in `build.sh` does not follow;
- `run.ml` has another checksum than the text that was read;
- a path has an unusual sign, or the compiler, its library and runtime, `areas/voxc`, Z3 or the interpreter is not the known one. Known means: the checksum of the file `ocamlopt`, one of the compiled files of the standard library and the runtime, those of `voxc` and of the file `z3`, and for the interpreter only its place. The assembler, the linker and the libraries of the system are not compared. `OTHER_VOX=1` allows only this last, and the last line then says so.

It makes its folder new, and starts itself again with an empty environment when it finds a setting besides `VOX`, `PYTHON`, `ONLY`, `OTHER_VOX`, `HOME` and `TMPDIR`; no word skips that. The tests take no compiled file of Python that lies about.

Two reviews found no way past these in version 2 but `run.ml`, which does not show that there is none. Who changes a second statement or a check together with `build.sh` passes. So a reader has to read `contract.ml`, `words.ml` and `letters.ml` in `build.sh`. `build.sh`, `trusted.py` and `marks.py` are not checked themselves.

## Library and speed

Taken with changes: `text_spec.ml`, `scan.ml`, `writing.ml`, `program.ml`, `text_laws.ml`, `whole_laws.ml`, `same_laws.ml`, `run.ml`, `marks.py`, `build.sh` and the frame of the tests from [native/report_indicators](../report_indicators/README.md); `tree.ml` and the merge sort in `sort.ml` from [native/village_indicators](../village_indicators/README.md). The array library and `native/zones` as they are. No block of [native/library](../library/README.md) is used, not its sums by key (`by_key.ml`) nor its rounding: they work on arrays of machine numbers, and here numbers have no bound, stand in lists and can be missing for five reasons.

One question with 100,000 records and as many rows, on a Mac mini that was also doing other work:

| Section | Time | Memory |
|---|---|---|
| 3, one field | 1.4 s | 214 MB |
| 3, twenty fields | 6.4 s | 1,039 MB |
| 3, twenty fields, two lines for each of 100,000 villages | 10.2 s | 1,273 MB |
| 4, 100,000 villages | 2.7 s | 401 MB |
| 5, numbers | 0.1 s | 57 MB |
| 5, names, 100 allowed | 1.3 s | 137 MB |
| 6, few groups | 1.2 s | 227 MB |
| 6, each row a group | 2.5 s | 429 MB |
| 7 | 0.6 s | 149 MB |
| 8 | 0.1 s | 41 MB |

The lines of a village are compared once, and not for each row (`squeeze` in `index.ml`): 2,000 rows and 2,000 lines of one village with twenty fields take 0.1 s. The whole input and output are in memory. A long line needs a deep stack, which OCaml looks through again and again, so the time grows somewhat faster than the line. The time grows with the square of the digits of a number.
