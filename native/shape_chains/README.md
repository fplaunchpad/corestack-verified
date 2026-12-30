# From stored outlines to the figure, in one question

The [rule](../../experiments/coverage/chains/rule_2.md) in Vox: sections 2 and 3, with section 7. This is version 1. Sections 4, 5 and 6 are missing. Nearly all steps of these calculations were proved before, in [native/overlaps](../overlaps/README.md), [shapes](../shapes/README.md), [places](../places/README.md) and [zones](../zones/README.md). A caller carried the numbers from one to the next. Here one question takes the outlines and gives the figures. Between two steps a number is exact, and a figure is rounded once.

```
native/shape_chains/build.sh                       # proves everything, links the program and tests it, about 3 min
python3 -I native/shape_chains/breaks.py           # deliberate mistakes, two at a time
python3 -I native/shape_chains/glue.py             # which lines only join finished steps
```

| No. | Section | |
|---|---|---|
| 341, watersheds that are large enough | 2 | in full, with the outlines, the stored areas and the limit as inputs |
| 325, watershed of a settlement and of a well, centre of the village | 3 | in full, with the outlines and the positions as inputs |

## Input and output

`native/build/shape_chains/shape_chains IN OUT`. Each line of IN is one question: whole numbers with blanks between them, and `M` for a missing one. OUT has one line for each. Positions are in 10^-15 degree, longitude first. A list has its length in front.

| | |
|---|---|
| section 2 | `2 source least`, the watersheds, the stored areas. `source`: 0 `column`, 1 `each`, 2 `drawn`. A watershed is an outline or `M` |
| section 3 | `3 pick among`, the watersheds, the settlements, the wells. `pick`: 0 `largest`, 1 `first`. `among`: 0 `chosen`, 1 `all`. A watershed is its number and its outline. A position is `x y` or `M` |
| an outline | a list of parts, each a list of rings, each a list of corners `x y` |

| Answer | |
|---|---|
| section 2 | `0`, the list of the numbers that remain, then the reason and the area in cm² of each watershed |
| section 3 | `0`, state and number of each settlement, the list of the chosen watersheds, each with its number and its centre in 10^-9 degree, the centre of the village, state and number of each well. A centre that does not exist is `M M` |
| else | alone: `2` no question, `11` *Argument*, `12` *Size*, `13` *Range* |

Example 2.1 of the rule with its first outline alone, and a square with a settlement in its middle:

```
2 2 40000000000 1 1 1 4 78000000000000000 13500000000000000 78033396049277093 13500000000000000 78033396049277093 13510000000000000 78000000000000000 13510000000000000 1 M
3 0 0 1 1 1 1 4 0 0 10000000000000000 0 10000000000000000 10000000000000000 0 10000000000000000 1 5000000000000000 5000000000000000 0
0 0 4 40000000000
0 1 1 1 1 5000000000 5000000000 5000000000 5000000000
```

The program prints `done` and ends with 0, also when questions are refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, the stack is full or anything else fails. OUT is opened when all answers are there.

## Proved

**The program** (`contract` in [build.sh](build.sh)). For every input it gives the text of the definition, and that is right by a second statement, from the numbers of the question to its figures. Two right answers are equal (`no_other`, `no_other_for_it`). All proved code is total: it ends and raises nothing, as long as there is memory and stack.

**The hand-overs.** The second statement takes no number from the step in front of it. It says each figure from the question and from the places of the answer:

| Hand-over | Definition | Second statement |
|---|---|---|
| outline to area, area to limit | a list of fractions, then a list of verdicts | the reason of each watershed from its outline, its stored area and the whole list. The limit is met by products and no quotient |
| verdicts to the answer | the numbers from the first on | how many remain, from the last on, and each number at its place |
| position to watershed | native/places gives four values, of which two are used | which number can be given, seen from all others |
| settlements to the chosen | the numbers that were found, as a list | a watershed is chosen when its number stands in one of the first pairs of the answer |
| chosen to wells | the lines that are chosen, put together anew | the same lines, picked by the answer |
| chosen to centres | the regions as a list; the sums of native/zones | the smallest number above the last one; three sums over the sides, one for each of A, X and Y |

| Law | |
|---|---|
| `written_is_read`, `read_is_written` | a question is read from a line exactly when the line is the one that is written for it |
| `the_finished_step` | where the areas are whole, the reasons and areas of section 2 are those of the finished native/shapes, for each source and list |
| `no_number_changes` | native/places takes numbers of the machine. Each corner and each number in range is the same there |
| `met_areas`, `met_villages` | there are questions of every length of the list of watersheds that the rule allows that are not refused |

**What the words mean.** `words.ml`, `older.ml` and `letters.ml` have an equation for each word of the format and of the second statement, 226 in all, and `marks.py` holds each against the text of its definition, sign by sign. What `area` is on the ground is proved in Lean by native/overlaps, for the same text. No theorem spans both systems.

**Not said**: that the rule is right, or that both statements read it right. That the order of the watersheds has no effect with `largest`. That an area is a fraction with a number above 0 below its line is proved in Lean and not here: the definition would take 0 for another one.

## Large inputs

On a Mac mini with 24 GB, one question in a file:

| | Time | Memory |
|---|---|---|
| 1,000,000 watersheds without an outline | 1.4 s | 0.3 GB |
| 200,000 rectangles in one strip | 25 s | 0.4 GB |
| 100 watersheds of 160 corners | 0.7 s | 16 MB |
| one outline of 1,000 corners; of 10,000 | 0.2 s; 72 s | 13 MB; 54 MB |
| 200 watersheds, 100,000 settlements and 1,000,000 wells | 5 s | 0.6 GB |
| 10,000,000 wells without a position | 66 s | 3.3 GB |

So these two lengths that the rule allows are reached, but not with every content. 1,000,000 watersheds of 160 corners would take about two hours, if the time grows with their number; this was not run. The time of one outline grows with the square of its corners in a strip. 100,000,000 parts, rings and corners need several GB for the words alone and were not run: that limit is held by `words.ml` and no test.

Nearly all the time of an area was in the remainders of the big numbers of Vox: its division tries each group of nine digits by halving. `quick_area.ml` finds a remainder by doubling and taking away, and is proved equal to the definition. For 100 watersheds of 160 very uneven corners this was 2.8 s in place of 67 s.

## Tested

- `examples.py`: 416 questions with answers worked out by hand, among them each example of the rule for these sections, and 3,600 made by chance with the answers of `model.py`. No answer by hand is taken from `model.py`. To see what they miss, each sign and number of `model.py` was changed alone, 859 changes. Those that remain unseen change nothing that can be seen, or are limits for lengths, which `long_lines.py` or `words.ml` hold.
- `effects.py`: each number of 132 questions is changed alone. Each has an effect on an answer but the counts, and the stored areas with `drawn`.
- `against_reference.py`: questions of [reference/shape_chains](../../reference/shape_chains), which another author wrote from the words of the rule alone. 16,600 were asked and none differs. The build asks 50 of each kind.
- `runner_test.py` and `long_lines.py`: files, exit codes, bytes, and long lists.
- `breaks.py`: 114 deliberate mistakes and 3 changes that alter nothing, and all come out as they should. 31 in the definition fail a proof, and so do 11 in the second statement alone. 29 are made in both alike: `words.ml` refuses each, and an example by hand finds it. For 7 of these `step_laws.ml` fails too, as it compares with the finished folder. 6 are in `run.ml`, and 37 in the build: a step on trust, an emptied test, another solver.

## Reused, and what is glue

No finished folder was changed. 42 files of others are used as they are, with a checksum for each. Lines of this folder without blanks and comments, from `glue.py`, which adds up the list of functions in [glue.txt](glue.txt):

| | New | Again | Quick | Glue |
|---|---|---|---|---|
| definition | 5 | 17 | 0 | 193 |
| second statement | 6 | 34 | 0 | 81 |
| laws | 12 | 75 | 0 | 158 |
| code | 0 | 0 | 43 | 33 |
| together | 23 | 126 | 43 | 465 |

465 of 657 lines are glue, 71%.

- **New** is little: which watersheds are chosen, and the outline of all of them.
- **Again**: section 3 of native/shapes is for whole areas, and here the area is a fraction. The centre of native/zones had no second statement for outlines as native/places has them.
- **Glue** is most of it: the format with its reader, three sorts of outlines (native/overlaps, places and zones have one each), limits, and the order of the answer.

### Two folders with one name for a file

A file of OCaml is a module with the name of the file, and one program cannot have two of one name. Three pairs clash here: `outline_spec` of zones and outline, `shape_spec` of shapes and places, `cell_spec` of shapes and watershed_texts. A prefix solves it, and no finished file is changed:

- `In_places:places/site_spec` in `order.txt` is compiled as `in_places__Site_spec.ml`, with `-open In_places`. The file `in_places.ml` has a line `module Site_spec = In_places__Site_spec` for each file of the group. The build makes it.
- A file here says `open In_places`, or `In_zones.Outline_spec.of_outline`.
- 25 files are compiled in this way. Their proofs need no change.

What it costs: one file more in a group changes `in_places.ml`, and then the whole group and all behind it have to be compiled again, after its compiled files are removed. All files of a group have to be in the list for the linker, also `in_places.cmx`. A tool that reads the files, such as `marks.py`, has to know which file a name means: that was the most work, about 30 lines. A step on trust in a file with a prefix is refused as before; `breaks.py` plants one.

`-pack` was not needed.
