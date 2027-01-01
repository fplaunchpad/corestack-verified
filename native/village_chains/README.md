# Whole chains of the reports: villages and settlements

The [rule](../../experiments/coverage/chains/rule_1.md), sections 5 to 8, in Vox: irrigation and works of a village (324), distances to services and the class of the schools (322), structures and households of a settlement (326), and the villages of the marked watersheds (319). Sections 2 to 4 are in [native/report_chains](../report_chains/README.md). One question has all inputs of an entry and gives all its final figures. The steps are proved one by one in [native/village_texts](../village_texts/README.md), [native/watershed_texts](../watershed_texts/README.md) and [native/places](../places/README.md). Here every hand-over between them is inside one contract, with exact numbers. A figure is rounded once, when it is given, and only the score of section 5 needs that.

```
native/village_chains/build.sh                  # proves everything, links the runner and tests it, about 2 min
python3 -I native/village_chains/breaks.py      # deliberate mistakes, two at a time, or one kind: breaks.py LOOSE
```

## Input and output

`native/build/village_chains/village_chains IN OUT`. Each line of IN is one question: whole numbers with blanks between them. OUT has one line for each.

- A **cell** is two words, a value and a reason: `7 0`, or `M` and why it is missing, 1 no layer, 2 no line, 3 differ, 4 blank, 5 no answer. `M` is -1000000000000.
- A **name** or a **list** is how many, and then that many numbers, or `M`. The characters of a name are given by their Unicode numbers.
- A **table** is `1`, how many lines, and the lines. A layer that is absent is `0`.

| Entry | The words |
|---|---|
| 324 | `5 324 gaps absent low high top low high top F`, the first three limits for irrigation. A table with a line for each village: the cells of the index of irrigation, of organic farming and of the F numbers of works, and the name of the class of irrigation |
| 322 | `6 322 far near le lh`. A table with a line for each village: 46, and 23 cells |
| 326 | `7 326 gaps 0 0 0`. A table with a line for each record: the names of the settlement and of the type. A second table with as many lines: the cell of the households |
| 319 | `8 319 by op limit gaps unknown absent W F`. Three tables. The villages asked for, a number each. The lists: a watershed and its list. The data: a key, and F times a value and 0, or `M` and 4. The last two can be absent. With `by` = `villages`, F is 1. A line with F below 0, or with `villages` and another F than 1, is no question (2) |

| Word | 0 | 1 |
|---|---|---|
| `gaps`, `far`, `near` | strict | skip |
| `absent` | missing | zero |
| `top` | in | out |
| `by` | villages | works |
| `unknown` | open | fails |

`op` is 1 for =, 2 ≠, 3 >, 4 <, 5 ≥ and 6 ≤. An answer begins with 0. Behind it:

| Entry | |
|---|---|
| 324 | for each village 11 numbers: its score, a figure; class, reason and score for irrigation, and for the works; the works, a figure; how many of their numbers are known |
| 322 | for each village 33 numbers: ten distances, figures; class, reason and score; ten numbers of known classes |
| 326 | for each group 5 numbers: its first record, how many records, the households, a figure, and how many of these are known |
| 319 | the marks of the W watersheds, figures; how many villages have 1, 0 and `M`; how many watersheds have no known list; for each village its figure, k and n |

A figure is a value and a reason. A question that is refused has one number alone: 2 no question, 11 *Argument*, 12 *Size*, 13 *Range*, the first that holds. A word that is no whole number is *Argument* or *Range* by its place, and no question where the line is laid out by it. Example 7.2 of the rule with its first two records alone, `Asha` with 5 households and `asha ` with a blank:

```
7 326 0 0 0 0 1 2 4 65 115 104 97 -1000000000000 5 97 115 104 97 32 -1000000000000 1 2 5 0 -1000000000000 4
0 1 2 -1000000000000 4 1
```

`done`, the exit codes 0, 1 and 3, and all that concerns files are those of native/village_texts: `run.ml` is the same text but for the name of the folder and of the step that it asks for.

What the numbers count:

| Entry | Input | Output |
|---|---|---|
| 324 | indices of irrigation and of organic farming, and `low` and `high` for irrigation: millionths. Works, and `low` and `high` for works: their number | the score of the village: millionths. Classes 1 to 3. Scores of irrigation and of works: points, 33, 66 or 100. Works: their number |
| 322 | distances, `le` and `lh`: **mm**. Section 9 of native/village_texts takes **m**, so its numbers do not fit here | distances: mm. Class 1 to 3. Score: points |
| 326 | households: their number | households and records: their number |
| 319 | amounts and `limit`: the same unit for both, which the caller chooses. Works: their number | marks 0 or 1. All else is a number of villages or watersheds |

What a caller has to know:

- **`absent` can be without an effect.** It is for the numbers of works. With `by` = `villages` it does nothing, and with `works` nothing when the whole layer is absent: then each mark is `M`, no layer.
- **A 0 with `fails` can mean "not known".** A watershed with one village that fails and nine that are blank gets 0, as one with ten that fail. Ask with `open` to tell them apart.
- **From villages to watersheds and back is our way.** With `by` = `villages` a village can be marked by the value of its neighbour. In the code only works mark villages this way, from the watershed to its villages.
- **Two conditions are two questions.** A question has one `op` and one `limit`. A pattern with two of them, such as one for two castes, is asked twice, and the caller joins the marks.
- **326 takes every record it is given.** The caller leaves out records that were rejected or deleted.

## From where to where

*In full*: one question takes the numbers with which the catalogue begins and gives the figures of the entry, with one contract.

| No. | | Steps in between, no number of which leaves the proof |
|---|---|---|
| 324 | in full | the name cleaned and read, or else the index beside its limits; missing lines read as 0; the sum of the works; its class; its points; the mean with organic farming |
| 322 | in full | the farthest or nearest of each of ten groups; the first two beside their limits |
| 326 | in full | names cleaned and compared; the groups and their order; the records of each; their sum |
| 319 | in full | with `villages`: the amounts looked up, a test for each village of a list, the mark of a watershed. With `works`: F numbers looked up, missing lines read as 0, their sum, the test. Then the marks over the watersheds of each village asked for |

Taken as given: the names, indices, distances, households, amounts, works and lists, from the layers. Before them stand reading the sheets, and turning decimals into whole units.

## Proved

**The program** (`contract` in [build.sh](build.sh)). For each file it gives one line for each line, and each is right by the second statement for the line in its place. All proved code is total. Numbers are of any size. What ties the program that runs to this is the type of `Chain_program.next_line`, which [run.ml](run.ml) asks for one line after the other and which `said.txt` has in full: the lines from a place on are the one that it gives and then those from the later place on, which is further on in the input, and it ends only where no line is left. `Program.first` is the start of the input. The loop in `run.ml` that asks it and writes each line is read and tested, and not proved. `Program.next`, which stands in the same text, is about the answers of native/village_texts, and nothing here asks it. 186 of the words and 17 of the types in `said.txt` come only with it.

**One answer only** (`no_other`, `no_other_values`). Two answers that are right for a line are equal.

**The second statement** gives every final figure from the places of the line itself. For 324 and 322 no list or cell of a step stands in it. For 319 the marks of the watersheds do, each said by places, as they are figures of the answer too:

| | Definition | Second statement |
|---|---|---|
| a missing line as 0 | the cell is changed before the first step | why a place is not known, and what it adds |
| score of a village | the mean of a cell and of a figure of the step before | a whole number beside a fraction with the lower number 2, from the places of organic farming and of the works |
| farthest, nearest | one after the other through a list of cells | some place of the group has it, and none is past it |
| class of the schools | two figures beside two limits | the signs of two differences of numbers that are given out in front |
| households of a group | the cells whose key is that of the group, then their total | what each record adds whose group has this number |
| amount passes | a test that is a cell, then a list of tests | the sign of amount minus limit, at some place of the list |
| mark of a village | the largest of a list of marks | whether at least one of the watersheds that list it has the mark 1 |
| refusals | what is in its range | what is outside |

Which records are one group, the order of the groups, and how a table is found from a key are taken from the second statement of native/village_texts, which says them by places of the line.

**How the figures lie** (the last part of `contract`; [figure_laws.ml](figure_laws.ml)). For every line and every right answer to it, a figure that is there lies so:

- 324: the score of a village from 165,000 to 1,000,000, as the works give at least 33 points of 100; each class 1, 2 or 3; and not more numbers of works are known than there are.
- 322: the class of the schools is 1, 2 or 3, and of a group not more services are known than it has.
- 326: in a group not more records are known than there are, and the households are at most 10,000,000 for each known one.
- 319: each mark is 0 or 1, for watersheds and for villages; not more marks are known than there are watersheds; and the numbers of villages with 1, with 0 and with `M` add up to the villages asked for.

**When a figure is there.** With `skip`, a figure over a list is there exactly when at least one of its numbers is known, and with `strict` exactly when there is one and all are known. This is proved for the works of a village and for those of a watershed, for each of the ten distances, for the households of a group and for the mark of a village. The score of a village is there exactly when its index of organic farming and its works are, and the class of the schools exactly when the distances to elementary and to higher education are.

**What a figure is, in plain comparisons and sums.** These laws say a figure once more, with their own words in [figure_plain.ml](figure_plain.ml). Of the second statement they use only the words on where a table, a line and a value stand, which kinds a group of 322 has, which group a record is in, and which list a village is in. So a limit that the rule does not have, put into the definition and into the second statement of one of these figures alike, is refused here for every length of a list and every size of a number.

| Entry | Law |
|---|---|
| 324 | twice the score is the index of organic farming and 10,000 times the points of the works, or 1 more; works that are there are the sum of the known numbers; their class goes by `low`, `high` and `top`; with `strict` the reason of the works is that of the first number that is missing |
| 322 | the class of the schools goes by the two distances given out and the two limits; no known distance of a group is beyond the farthest one that is given, or nearer than the nearest |
| 326 | households that are there are the sum of the known ones of the records of the group |
| 319, `works` | the mark is whether the sum of the known numbers stands to the limit as `op` says, so it depends on nothing but this sum minus the limit |
| 319, `villages` | with a known list, one entry from 1 on whose known amount stands to the limit as `op` says gives the mark 1, whatever else is in the list, however large the entry is, and with `open` and `fails` alike; with `open` a mark 0 means that the list is known and that each entry from 1 on has a known amount, which does not pass |
| 319, a village | n is how many watersheds have it on a known list, k how many of these have a mark in the same answer that is there, and its own mark, when it is there, is 1 exactly when one of them has the mark 1. With `strict` it can be `M` although one of them has the mark 1 |

**Who gets an answer.** A line that is well formed and whose numbers are inside the ranges is answered, and not refused. The contract has the ranges as numbers, for each of the four entries. That the characters of a name are inside of their range is a part of "well formed".

**What the words mean.** `words.ml` and `letters.ml` have an equation for each of 505 words of the format, the definition of the steps and the second statement, and `marks.py` holds each against the text of its definition. Those of the shared files are taken from the `build.sh` of native/village_texts and proved again here.

**What the statements are read as.** [said.txt](said.txt) is what the compiler reads in all statements of `contract.ml`, with every name in full. It has the 23 types that they reach, all types and laws of `program.ml` and `chain_program.ml`, the names of the 396 words, and checksums of the statements of `contract.ml` and `premises.ml`, of the equations and of the definitions of all words. [said.py](../said.py) makes it anew in each build and compares it with the text that is kept here. So when a statement, a type or a word gets another meaning, the build stops, however the change is written. One word with a star is an exception, the answer to a question: its definition is neither in it nor in its checksums. `right_values` and `no_other_values` say what it is. One word has no equation and stands there with its definition: `code_of`, which is a step on trust. After a wanted change the new text is `native/build/village_chains/said.txt`, and `said_whole.txt` beside it has in full what the checksums stand for.

## What the contract does not say

- That the rule is right, or that both statements read it right.
- That the known numbers of the groups of 326 add up to the records: each record has one group by the second statement, but the sum is not proved as a law.
- That the order of the villages, of the records or of the lines of a table has no effect but on the order of the answer and on the reasons.
- In plain comparisons and sums: the class of irrigation, the first record and the order of the groups, and the reason of a missing figure but for the works with `strict`. The second statement says them, and no law with words of its own does.
- That a nearer school never gives a worse class, that more works never give a worse class, or that one more watershed never takes a mark away. We expect them where all inputs are known, and have not proved them.
- That the figures are those of the steps when these are asked one by one: only that they are what the words of the rule say.

## Reused, changed, proved again

Taken from native/village_texts without a changed line: 33 files with 2,864 lines: cells, names, classes, groups, marks, layers as trees, the reading and writing of lines, its second statement and its laws. All of it is there but `heart_laws`. No finished folder was changed.

The new text has 1,076 lines without comments, empty lines, the laws for a reader and the 160 lines that open files, by [glue.txt](glue.txt), which has the kind of each function, and the script of native/report_chains that adds them up. The glue has two parts: the *frame*, which reads the question, refuses and writes the answer, as each program does, and what *joins* two steps. The kinds are our judgement, made by hand:

| Lines | Definition | Second statement | Laws | Quick code with its laws | Together |
|---|---|---|---|---|---|
| the calculation itself, new here | 14 | 28 | 40 | 0 | 82, 8% |
| said or proved again, as the finished text did not fit | 33 | 33 | 191 | 13 | 270, 25% |
| glue, the frame | 90 | 100 | 326 | 26 | 542, 50% |
| glue that joins two steps | 17 | 15 | 63 | 87 | 182, 17% |
| the laws for a reader | 0 | 29 | 324 | 0 | 353, not in the 1,076 |

What made joining hard:

1. **A step reads a table, and the step before gives a list.** The marks of 319 are a table in section 6 of village_texts, with a cell for each watershed. Here a step makes them. So the walk over the watersheds, k, n and the three counts are said and proved again, `marks_on` for `marks_of`. The tree that turns the lists round could be used as it is.
2. **A step reads one kind of cell.** village_texts has a value or `M` and gives `M` the reason 4. The rule of the chains gives each cell its own reason. So the class of irrigation is that of the step with its reason replaced, `irrigation`, and the total with gaps of native/watershed_texts and the groups of native/places are said again over the cells of village_texts, as one program can have one kind of cell only.
3. **A number that marks a missing value can be a known one.** An amount may be -10^12. In `datum` the reason, and not the value, says whether it is there.
4. **A law about places fixes the places.** The laws of the groups in village_texts speak of a table at place 6 of the line and of nothing else. All of them could be used for 326, 9 lines of definition and 87 lines of laws, since its question has three places without a meaning in front of the table. With the places as a parameter these zeros would not be needed.
5. **The program is closed.** `next` of village_texts asks for its own `reply`. The step of the program, its lines and the law on all lines are repeated for the four new questions, 49 lines.

What made it easy: figures with a reason from the start, `class_of`, `schools`, `sorted`, `mark` and `marks_answer` as functions of figures rather than of a question, and laws on lists of any table.

## Tested only

- `examples.py`: the examples of sections 5 to 9 of the rule; 5,885 questions more with their answers written out, which `model.py` has no part in, among them each of the 23 distances missing alone and each two, for each `far` and `near`; every state of three works, three households and three villages of a list, known, 0 or missing, with each word for the gaps and with limits of 0; and more than ten of all that is repeated, where only the last one decides; lists of which one number alone is known, and numbers beyond a usual size, 21 questions, mostly from the first review; a case for each limit that the rule does not have, such as one of 21 numbers known, 1,001 watersheds or a list of 501 villages, 19 questions from the second review; two long ones, 1,000,001 villages asked for and 100,001 records of one group; 9,075 refusals, each fault alone and each two of different kinds; and questions by chance against `model.py`. 38,994 in all.
- `model.py`: the rule once more in Python, by the same author. It finds slips and no wrong reading.
- `effects.py` changes each of 472 words of 11 questions alone. Each leads to another answer, but for those that are listed there with the reason.
- `runner_test.py`: 60 runs, among them 100,000 villages with 5 works or 23 distances, 1,000 works, 1,000,000 records, 100,000 watersheds with 150,000 villages, and one more than is allowed. 1,000,000 records with 20,000 names took 21 s and 3.1 GB on a Mac, once, and are not in the test.
- `against_reference.py` compares the program with [a second one](../../reference/report_chains/README.md), which another author wrote from the words of the rule alone. For the seeds 1, 4 and 5 and 2,000 questions of each kind, 24,000 in all, 0 answers differ, 7,500 of them refusals by name. `build.sh` runs a few when it is there.
- `breaks.py` plants 295 mistakes. 8 more changes are no mistake and are accepted.

| Kind | | Rejected by |
|---|---|---|
| in the definition | 144 | a proof, and an answer written out |
| in what native/village_texts hands from step to step | 16 | a proof, and an answer written out |
| in the second statement, which then says less | 24 | a law |
| in both statements and the laws alike | 40 | `words.ml`, which repeats the text, and an answer written out; for ten that the second review made, also a law for a reader |
| in `model.py` | 14 | `examples.py` |
| in the statements, or in a type or a word of them, so that they say less or could | 19 | `marks.py` or `said.py`. All proofs hold |
| steps on trust, false laws, laws that are not total or say less, hidden words, a changed file of another folder, emptied tests, another compiler, solver or interpreter | 38 | `build.sh` |

For each mistake in the definition, also those that a proof rejects, the program was built with the mistake and without the laws and the trees, as if the mistake were in all statements alike. An answer that is written out in `examples.py` finds each. The mistakes inside of the shared steps, in the words and in `run.ml` are planted in native/village_texts.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones, which takes a character as its number; and [run.ml](run.ml).

## How the words were read

- **No name** in section 5 is a missing name, or one that is empty or `no data` after cleaning, as in T2 section 8. `na` is a name there, and no class. In section 7 `na` and `n/a` are no name, as in T2 section 10.
- **The reason of a group in section 6** is that of its first missing class, in the order of the table of the rule.
- **An entry twice in a list** changes no mark, so the tests are made for each entry and not for each different one.
- **`fails`** is for the tests of the villages only. A missing list and a missing total are `M` all the same.
- **Two lines of data** differ for one of the F numbers without an effect on the others.
- **A watershed above W** in the lists or the data is taken and has no effect. So is an entry of a list below 1.
- **Range** is asked also for cells that play no part, such as the index beside a name.
