# Employment works by region, year and kind, in one question

The [rule](../../experiments/coverage/chains/rule_2.md) in Vox: section 4, with sections 1 and 7. This is version 1. Sections 5 and 6 are missing; sections 2 and 3 are in [native/shape_chains](../shape_chains/README.md). The steps were proved before: which region holds a position in [native/places](../places/README.md), the year and the kind of a text in [native/village_texts](../village_texts/README.md), and what becomes of a work in [native/villages](../villages/README.md). A caller carried the numbers from one to the next. Here one question takes the outlines, the positions and the texts, and gives the counts.

```
native/shape_chains_2/build.sh                     # proves everything, links the program and tests it, about 3 min
python3 -I native/shape_chains_2/breaks.py         # deliberate mistakes, two at a time
python3 -I native/shape_chains_2/glue.py           # which lines only join finished steps
```

| No. | Section | |
|---|---|---|
| 289, employment works by region, year and kind | 4 | in full. Inputs: the outlines, each work with its position, stamp and kind as texts, and the five arguments |

## Input and output

`native/build/shape_chains_2/shape_chains_2 IN OUT`. Each line of IN is one question: whole numbers with blanks between them, and `M` for a missing one. OUT has one line for each. Positions are in 10^-15 degree, longitude first. A list has its length in front.

| | |
|---|---|
| question | `4 first last unknown shared least`, the regions, the works |
| a region | its number and its outline: a list of parts, each a list of rings, each a list of corners `x y` |
| a work | its position `x y` or `M`, its stamp, its kind |
| a text | `M`, or the list of its characters, each as its number in Unicode |

| Answer | |
|---|---|
| `0` | the list of the regions by growing number; then undated, other years, left out, outside, counted; then the works without a position |
| of a region | its number, 8 counts for each year, for the kinds 0 to 7, the total, and 1 when the total is low |
| else | alone: `2` no question, `11` *Argument*, `12` *Size*, `13` *Range* |

A square, one year, and a work of `5-7-2019` whose kind is `Plantation`:

```
4 2019 2019 2 1 1 1 1 1 1 4 0 0 10000000000000000 0 10000000000000000 10000000000000000 0 10000000000000000 1 5000000000000000 5000000000000000 8 53 45 55 45 50 48 49 57 10 80 108 97 110 116 97 116 105 111 110
0 1 1 0 0 0 1 0 0 0 0 1 0 0 0 0 0 1 0
```

The program prints `done` and ends with 0, also when questions are refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, the stack is full or anything else fails. OUT is opened when all answers are there.

## Proved

**The program** (`contract` in [build.sh](build.sh)). For every input it gives the text of the definition, and that is right by a second statement, from the numbers of the question to its figures. Two right answers are equal (`no_other`, `no_other_for_it`). The code of the proof ends and raises nothing, as long as there is memory and stack.

**The hand-overs.** The second statement takes no number from the step in front of it:

| Hand-over | Definition | Second statement |
|---|---|---|
| lines to regions | the lines of one number are put together | no region is put together: a region holds a position when one of its lines does |
| position to regions | a list of numbers; with `shared` 0 its first | whether the work counts for this region: a line of it holds the position, and with `shared` 0 no line with a lower number does |
| texts to year and kind | the text is cleaned and split | read sign by sign at its place, by the words of native/village_texts |
| what becomes of a work | one number from 0 to 4, by questions in an order | five conditions, of which one holds |
| works to counts | a list of settled works, counted | each count from the works of the question |
| counts to total and low | the counts are made and added once more | the total is what the values of the answer in front of it add up to |

| Law | |
|---|---|
| `written_is_read`, `read_is_written` | a question is read from a line exactly when the line is the one that is written for it, and its texts have only numbers of characters |
| `the_finished_step` | what becomes of a work, and the kind in which it counts, are those of step 7 of pipeline C in native/villages, for all its tables and both sorts of regions |
| `no_work_is_lost` | undated, other years, left out, outside and counted add up to the number of works |
| `no_number_changes` | native/places takes numbers of the machine. Each corner and each number in range is the same there |
| `met_works` | there are questions that are not refused for each number of regions, of works and of characters that the rule allows |

[sum_laws.ml](sum_laws.ml) also proves, for the definition, that the total of a region is how often the counted works count for it. The contract does not repeat that one.

**What the words mean.** `words.ml`, `older.ml` and `letters.ml` have an equation for each word of the format and of the second statement, 159 in all, and `marks.py` holds each against the text of its definition, sign by sign.

## Kinds of holes

| Kind of hole | What is done | What is left |
|---|---|---|
| the definition is wrong | the second statement refuses it | both wrong alike |
| both are wrong alike | the equations of `words.ml`; an answer by hand for each step, limit and end; a second program by another author | the rule is wrong, or all of us read it alike |
| the reader is wrong | the format is proved in both directions | a file that says something else than its author meant |
| a step on trust | `trusted.py`, and warning 228 as an error | what `trusted.py` allows for native/zones and native/outline; the array library of Vox |
| the compiler or the solver is wrong | their checksums | a fault in them |
| `run.ml` | `runner_test.py` | it is not proved: reading and writing files is tested only |

**Not said**

- That the rule is right. That an outline, a position or a text is what it was on the ground.
- That the counts here are the figures of native/villages for the same works. `the_finished_step` is about one work. The counts of that folder come from other tables and are not compared.
- That the order of the regions or of the works has no effect. It has none in the questions that were tried.
- Anything about time and memory.
- `blank` of native/library is not total. It makes an array, is linked nowhere here, and no statement names it.

## Two words of the rule

- *A work on a side is in the region to its east or north.* For a side from south-west to north-east the region to the east is not the one to the north. The definition in section 2 of places decides: an edge counts when it is strictly east. So it is the region to the east.
- *A text.* A number that belongs to no character of Unicode makes the line no question, answer 2, and not a refusal.

## Large inputs

On a Mac mini with 24 GB, one question in a file:

| | Time | Memory |
|---|---|---|
| 1,000,000 works without position, stamp and kind | 1.2 s | 0.3 GB |
| 200 lines of 180 regions, 2,000 works, 100 years | 0.1 s | 41 MB |
| 200 lines of 180 regions, 300,000 works in one place | 4.6 s | 0.9 GB |
| 100,000 regions without a part, one work | 0.7 s | 0.2 GB |
| 10,000,000 lines of one region without a part | 30 s | 4.1 GB |

A count is not made by going through all works: each work puts its numbers into a tree, and a count is looked up there. The code is proved equal to the definition. The limit of 100,000,000 parts, rings and corners was not reached by a test and is held by `words.ml` alone.

## Tested

- `examples.py`: 613 questions with answers worked out by hand, among them each example of section 4 and those of section 7 that apply, and 3,600 made by chance with the answers of `model.py`. No answer by hand is taken from `model.py`. To see what they miss, each number, comparison and condition of `model.py` was changed alone, 320 changes. 30 stay unseen: they are limits for lengths, or change no answer.
- `effects.py`: each number of 96 questions is changed alone. Each has an effect on an answer but the counts, and the position of a work without a kind when these are left out.
- `against_reference.py`: questions of [reference/shape_chains](../../reference/shape_chains), which another author wrote from the words of the rule alone. 6,000 were asked and none differs. The build asks 50.
- `runner_test.py` and `long_lines.py`: files, exit codes, bytes, and long lists.
- `breaks.py`: 103 deliberate mistakes and 3 changes that alter nothing, and all come out as they should. 24 in the definition fail a proof, and so do 10 in the second statement alone. 24 are made in both alike: `words.ml` refuses each, and an answer by hand finds it. For 6 of these `step_laws.ml` fails too, as it compares with the finished folder. 6 are in `run.ml`, and 39 in the build: a step on trust, an emptied test, another solver.

## Reused, and what is glue

No finished folder was changed. 72 files of others are used as they are, with a checksum for each. Lines of this folder without blanks and comments, from `glue.py`, which adds up the list of functions in [glue.txt](glue.txt). Which kind a function has is a judgement.

| | New | Again | Quick | Glue |
|---|---|---|---|---|
| definition | 10 | 3 | 0 | 98 |
| second statement | 14 | 9 | 0 | 40 |
| laws | 101 | 37 | 0 | 67 |
| code | 0 | 0 | 57 | 26 |
| together | 125 | 49 | 57 | 231 |

231 of 462 lines are glue, 50%.

- **New**: the counts for each region, the lowest number, that no work is lost.
- **Again**: what becomes of a work, as native/villages has it for tables of numbers of the machine and not for texts. `step_laws.ml` proves the two the same.
- **Quick**: the tree of the counts.
