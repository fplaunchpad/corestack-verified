# Employment works by region, and streams at a water body, each in one question

The [rule](../../experiments/coverage/chains/rule_2.md) in Vox: sections 4 and 5, with sections 1 and 7. Section 6 is missing; sections 2 and 3 are in [native/shape_chains](../shape_chains/README.md). The steps were proved before, and a caller carried the numbers from one to the next. Here one question takes the outlines, positions, texts and maps, and gives the final figures.

- **Section 4**: which region holds a position is that of [native/places](../places/README.md), the year and the kind of a text those of [native/village_texts](../village_texts/README.md), and what becomes of a work that of [native/villages](../villages/README.md).
- **Section 5**: the centre and the millimetres in a degree are those of [native/zones](../zones/README.md), the area, the margin and the pixels those of [native/shapes](../shapes/README.md).

```
native/shape_chains_2/build.sh                     # proves everything, links the program and tests it, about 6 min
python3 -I native/shape_chains_2/breaks.py         # deliberate mistakes, two at a time
python3 -I native/shape_chains_2/glue.py           # which lines only join finished steps
```

| No. | Section | |
|---|---|---|
| 289, employment works by region, year and kind | 4 | in full. Inputs: the outlines, each work with its position, stamp and kind as texts, and the five arguments |
| 334, largest stream order and catchment at a water body | 5 | in full, but for the simpler outline that Earth Engine draws first, which the rule leaves out. Inputs: the outline, the two maps, and `grow`, `small` and `take` |

## Input and output

`native/build/shape_chains_2/shape_chains_2 IN OUT`. Each line of IN is one question: whole numbers with blanks between them, and `M` for a missing one. OUT has one line for each. Positions are in 10^-15 degree, longitude first. A list has its length in front.

| | |
|---|---|
| question | `4 first last unknown shared least`, the regions, the works |
| question | `5 grow small take`, the outline of the body, the map of orders, the map of catchments. `take` is 0 for `centre` and 1 for `touched` |
| a map | `x0 y0 dx dy` and the list of its rows from the north, each a list of values or `M` |
| a region | its number and its outline. An outline is a list of parts, each a list of rings, each a list of corners `x y` |
| a work | its position `x y` or `M`, its stamp, its kind |
| a text | `M`, or the list of its characters, each as its number in Unicode |

| Answer | |
|---|---|
| `0`, section 4 | the list of the regions by growing number; then undated, other years, left out, outside, counted; then the works without a position |
| of a region | its number, 8 counts for each year, for the kinds 0 to 7, the total, and 1 when the total is low |
| `0`, section 5 | for each map the largest value or `M`, the pixels taken, those with a value; then the area in cm², the margin in mm, the centre in 10^-9 degree, `kx` and `ky` |
| else | alone: `2` no question, `11` *Argument*, `12` *Size*, `13` *Range*, `14` *Centre* |

**The arguments of section 4.**

| | | In the CoRE Stack code |
|---|---|---|
| `first`, `last` | the years, both with their end | for watersheds `last` is one year before its `end_year`, which it leaves out; for villages it is `end_year` |
| `unknown` | what becomes of a work without a known kind: 0 it counts as kind 0, 1 it counts as kind 7, 2 it is left out | 2 |
| `shared` | a work in two regions: 0 it counts for the one with the lowest number, 1 for each | 1 |
| `least` | a region whose total is below this is marked as low | there is none, it is ours. With 0 no region is low |

The kinds are 0 none of these, 1 `SWC - Landscape level impact`, 2 `Agri Impact - HH, Community`, 3 `Plantation`, 4 `Irrigation - Site level impact`, 5 `Irrigation Site level - Non RWH`, 6 `Household Livelihood`, 7 `Others - HH, Community`. Capitals do not matter, and hyphens, low lines and blanks are blanks.

**What a caller has to know.**

- The caller numbers the regions, from 1 to 1,000,000,000. All lines with one number are one region.
- A village with the number 0 has to be left out, and then its works are outside, or be given another number. With 0 the question is refused.
- The total, and with it the mark, is of the works of the chosen years only, and not of all works in a region.
- A work that is listed twice counts twice.
- A work in two equal lines of one number counts once here. In the CoRE Stack code it counts twice.

A word that is no number, and not `M`, makes the line no question (2), also in the place of `take`; the second program calls an unknown word there *Argument*.

A square, one year, and a work of `5-7-2019` whose kind is `Plantation`:

```
4 2019 2019 2 1 1 1 1 1 1 4 0 0 10000000000000000 0 10000000000000000 10000000000000000 0 10000000000000000 1 5000000000000000 5000000000000000 8 53 45 55 45 50 48 49 57 10 80 108 97 110 116 97 116 105 111 110
0 1 1 0 0 0 1 0 0 0 0 1 0 0 0 0 0 1 0
```

Example 5.1 of the rule:

```
5 15000 9000000 0 1 1 4 78000000000000000 13499650000000000 78000100000000000 13499650000000000 78000100000000000 13500350000000000 78000000000000000 13500350000000000 78000000000000000 13500450000000000 300000000000 300000000000 3 2 1 2 2 3 4 2 5 6 78000000000000000 13500450000000000 300000000000 300000000000 3 2 9 9 2 7 9 2 M 9
0 5 3 3 9 3 2 8384397 15000 78000050000 13500000000 108263475 110634813
```

The program prints `done` and ends with 0, also when questions are refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, the stack is full or anything else fails. OUT is opened when all answers are there.

## Proved

**The program** (`contract` in [build.sh](build.sh)). For every input it gives the text of the definition, and that is right by a second statement, from the numbers of the question to its figures. Two right answers are equal (`no_other`, `no_other_for_it`). The code of the proof ends and raises nothing, as long as there is memory and stack.

**The hand-overs of section 4.** The second statement takes no number from the step in front of it:

| Hand-over | Definition | Second statement |
|---|---|---|
| lines to regions | the lines of one number are put together | no region is put together: a region holds a position when one of its lines does |
| position to regions | a list of numbers; with `shared` 0 its first | whether the work counts for this region: a line of it holds the position, and with `shared` 0 no line with a lower number does |
| texts to year and kind | the text is cleaned and split | read sign by sign at its place, by the words of native/village_texts |
| what becomes of a work | one number from 0 to 4, by questions in an order | five conditions, of which one holds |
| works to counts | a list of settled works, counted | each count from the works of the question |
| counts to total and low | the counts are made and added once more | the total is what the values of the answer in front of it add up to |

**The hand-overs of section 5.**

| Hand-over | Definition | Second statement |
|---|---|---|
| outline to centre | the sums of native/zones | the number nearest to the fraction of the sums over the sides, written as in native/shape_chains |
| outline to width | the box around all corners, step by step | no two corners are more than 2 degrees apart |
| centre to scales | the code of native/zones, whose type says what it gives | the numbers nearest to the two formulas. Both take the cosine and the formulas of `real_spec.ml` |
| area to margin | the whole square centimetres in the exact area, compared with `small` | the exact fraction, compared with `small` |
| margin, scales and outline to pixels | `map_found` of native/shapes | the values of the pixels taken are put in a list, and the answer is its largest, its length and how many are known |

| Law | |
|---|---|
| `low_when_below_least` | a total in the answer is marked as low exactly when it is below `least`, for all arguments |
| `two_lists_add_up` | each count, each total and each of the six numbers for two lists of works together is the sum of those for each list |
| `another_region_changes_nothing` | with `shared` 1 a line more, at any place, changes nothing in the row of a region with another number |
| `unknown_moves_kind_0` | against the answer with `unknown` 0, the counts of the kinds 1 to 6 stay, and so do the numbers of the undated works, of those of other years and of those without a position. The count of kind 0 goes to kind 7 with 1, and to no kind with 2 |
| `totals_and_counted` | the totals add up to the counted works with `shared` 0, and to these or more with 1 |
| `order_of_works_is_free` | two neighbours in the list of works change places and the answer stays, so each order gives the same |
| `the_exact_area_decides` | what the pixels are given for the area is below a whole number just when the exact area is |
| `root_is` | the root in the second statement is the largest whole number whose square is not above the number |
| `met_bodies` | there are questions of section 5 that are not refused for each `grow`, `small` and `take` in range and each size of the maps that the rule allows |
| `written_is_read`, `read_is_written` | a question is read from a line exactly when the line is the one that is written for it, and its texts have only numbers of characters |
| `the_finished_step` | what becomes of a work, and the kind in which it counts, are those of step 7 of pipeline C in native/villages, for all its tables and both sorts of regions |
| `no_work_is_lost` | undated, other years, left out, outside and counted add up to the number of works |
| `no_number_changes` | native/places takes numbers of the machine. Each corner and each number in range is the same there |
| `met_works` | there are questions that are not refused for each number of regions, of works and of characters that the rule allows |

The first six are about the values that the program gives for section 4, by their places in the answer ([answer_plain.ml](answer_plain.ml)). Where they compare two questions, they say something when neither is refused.

[sum_laws.ml](sum_laws.ml) also proves, for the definition, that the total of a region is how often the counted works count for it. The contract does not repeat that one.

**What the words mean.** `words.ml`, `older.ml` and `letters.ml` have an equation for each word of the format and of the second statement, 318 in all, and `marks.py` holds each against the text of its definition, sign by sign.

## Kinds of holes

| Kind of hole | What is done | What is left |
|---|---|---|
| the definition is wrong | the second statement refuses it | both wrong alike |
| both are wrong alike | the equations of `words.ml`; answers by hand; a second program by another author | the rule is wrong, or all of us read it alike |
| the reader is wrong | the format is proved in both directions | a file that says something else than its author meant |
| a step on trust | `trusted.py`, and warning 228 as an error | what `trusted.py` allows for native/zones and native/outline; the array library of Vox |
| the compiler or the solver is wrong | their checksums | a fault in them |
| `run.ml` | `runner_test.py` | it is not proved: reading and writing files is tested only |

**Not said**

- In section 5 both statements share the cells of native/shapes from which an area is added up (`cells_of`, `area_sum`), whether an edge is near a point or enters a square (`is_near`, `enters`), and the formulas of the scales with their cosine. Each has its equation in `words.ml`. What a cell is, is proved in native/shapes, and what the formulas have to do with the cosine and with pi in native/zones; the contract here does not repeat it.
- That Earth Engine gives these figures. It draws a simpler outline first, and for a large body it may take larger pixels.
- That the rule is right. That an outline, a position or a text is what it was on the ground.
- That the counts here are the figures of native/villages for the same works. `the_finished_step` is about one work. The counts of that folder come from other tables and are not compared.
- That the order of the regions has no effect. It has none in the questions that were tried.
- Such laws for section 5: what a larger `grow` does, or a part more. They are not proved.
- Anything about time and memory.
- `blank` of native/library is not total. It makes an array, is linked nowhere here, and no statement names it.

## Readings

- *A work on a side* is in the region to the east, also on a slanting side; only on a side along a latitude is it the one to the north. The rule says so.
- *A text.* A number that belongs to no character of Unicode makes the line no question, answer 2, and not a refusal.
- *`least`* and the mark for a low total are ours: the CoRE Stack code has no such limit.
- *A centre beyond the ranges* is asked of the rounded centre, as the rule says. So is the latitude of the scales.

## Large inputs

On a Mac mini with 24 GB, one question in a file:

| | Time | Memory |
|---|---|---|
| 1,000,000 works without position, stamp and kind | 1.2 s | 0.3 GB |
| 200 lines of 180 regions, 2,000 works, 100 years | 0.1 s | 41 MB |
| 200 lines of 180 regions, 300,000 works in one place | 4.6 s | 0.9 GB |
| 100,000 regions without a part, one work | 0.7 s | 0.2 GB |
| 10,000,000 lines of one region without a part, not in the usual run | 30 s | 4.1 GB |
| two maps of 1,000,000 pixels each, a body of 40,000 | 1.0 s | 0.2 GB |
| a body of 10,000 corners | 0.1 s | 29 MB |
| a body of 2,500 parts, two maps, one of 10,000 pixels | 0.7 s | 0.2 GB |

The usual run of `long_lines.py` stays below 3 GB. The line of 10,000,000 regions needs more and is asked only by `long_lines.py FOLDER all`, which the build does not do.

A count is not made by going through all works: each work puts its numbers into a tree, and a count is looked up there. The code is proved equal to the definition. The limit of 100,000,000 parts, rings and corners and that of 1,000,000,000 pixels were not reached by a test and are held by `words.ml` alone.

## Tested

- `examples.py`: 1,157 questions with answers worked out by hand, among them each example of sections 4 and 5 and those of section 7 that apply, and 5,400 made by chance with the answers of `model.py`. No answer by hand is taken from `model.py`. For each list that repeats, regions, lines, works, parts, rings, corners, rows and values, there is one with many, in which the last or a middle one decides, and for a largest value one known value of many.
- [every_change.py](../every_change.py) makes each small change of `model.py`, 1,086, and 73 are found by no answer by hand. 30 are at the limits of lengths: `long_lines.py` has the last number of works that is allowed and the first that is not, the same for the lines of the regions only with `all`, and nothing reaches the limits for corners and pixels. The others change no answer, or one only by far less than a unit of its last digit.
- `effects.py`: each number of 108 questions is changed alone. Each has an effect on an answer but the counts and those that the file names.
- `against_reference.py`: questions of [reference/shape_chains](../../reference/shape_chains), which another author wrote from the words of the rule alone. 6,000 of section 4 and 6,000 of section 5 were asked, and none differs. The build asks 50 of each. A `take` that is no word of the rule is handed on as the number 2.
- `runner_test.py` and `long_lines.py`: files, exit codes, bytes, and long lists.
- `breaks.py`: 200 deliberate mistakes and 3 changes that alter nothing, and all come out as they should. 42 in the definition fail a proof, and so do 21 in the second statement alone. 49 are made in both alike: `words.ml` refuses each, and an answer by hand finds it. 38 are made in `model.py` alone, most of which add a condition that the rule does not have, and an answer by hand finds each. 6 are in `run.ml`, and 44 in the build: a step on trust, an emptied test, another solver.

## Reused, and what is glue

No finished folder was changed. 100 files of others are used as they are, with a checksum for each. Lines of this folder without blanks and comments, from `glue.py`, which adds up the list of functions in [glue.txt](glue.txt). Which kind a function has is a judgement.

| | New | Again | Quick | Glue |
|---|---|---|---|---|
| definition | 10 | 3 | 0 | 168 |
| second statement | 25 | 27 | 0 | 88 |
| laws | 268 | 104 | 0 | 190 |
| code | 0 | 0 | 72 | 36 |
| together | 303 | 134 | 72 | 482 |

482 of 991 lines are glue, 49%. Section 5 has no new calculation.

- **New**: the counts for each region, the lowest number, that no work is lost, and the laws of the answers.
- **Again**: what becomes of a work, as native/villages has it for tables of numbers of the machine and not for texts. `step_laws.ml` proves the two the same.
- **Quick**: the tree of the counts.
