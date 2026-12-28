# Trees: patches, ring, trees among shrubs, canopy and change

One program for ten entries of the catalogue: 182, 206, 207, 209, 210, 212, 213, 216, 217 and 218. Entry 215 is the same calculation as 206, and a file for it says 206: one that says 215 is refused. It follows [the rule](../../experiments/coverage/trees/rule.md) and is written and proved in Vox, which is OCaml with refinement types.

    ./build.sh                 checks all proofs, builds native/build/trees_proof/trees, runs the examples and tests (about 1.5 minutes)
    trees IN OUT               reads IN and writes the map OUT
    python3 -I breaks.py       deliberate mistakes (about 5 minutes, after a build, four at a time)

**Left out**: making `w` and `h` of a row from its latitude. Widths, heights and areas are inputs, as section 2 of the rule has them. So a row beyond 60° cannot be refused here.

## What is proved

For the bytes `s` of IN, `Program.plan s` says whether they are refused and how much room is needed, and `Program.answer_of s plan rooms` gives the answer, which is `right`: a definition in [answer_spec.ml](answer_spec.ml), [rule_spec.ml](rule_spec.ml), [window_spec.ml](window_spec.ml) and [file_spec.ml](file_spec.ml). `Program.page_of` gives the characters of the page and `Program.next` the bytes of OUT, four for each pixel. A place in OUT can be used only once, and the next one comes with the bytes. So who asks until there is no more has every pixel once. That the runner does so, and writes what it gets, is tested and not proved.

The definition is close to the code, so both could have the same mistake. For this reason every figure, and every reason to refuse with its order, is said a second time, on the numbers in the file and in other words. These laws are proved for every answer that is `right`:

| File | What it says | In which other words |
|---|---|---|
| `read_laws` | the numbers in IN | from the last byte to the first, with the sign in the last; the place of each pixel by map, row and column |
| `pixel_laws` | 182, 206, 210, 212, 213, 218 | GLC by ranges; votes as pairs of years that agree; tables; the overall change with the strongest reason first, and not line by line |
| `grid_laws` | 216 | 25 squares of 5 m, of which each old pixel holds four. No weights and no halves. The class that wins is compared with each other one |
| `patch_laws` | 217, and the size in 207 | a patch is a list of places, none twice. What a walk over trees reaches is in it, and what is in it is reached. Its area is the sum over the list, and it is unsure when one neighbour of one place is |
| `window_laws` | distances | from the centre to the nearest number of a range, in half millimetres. Nothing beyond 1,000 rows or columns is seen |
| `ring_laws` | 207 | for any place, also far beyond the grid: one without trees that is near enough gives 1, one that is not known does not leave 0. And 1 and -1,000,000 each have such a place |
| `circle_laws` | 209 | the circle is counted by columns and not by rows; more than a half is "more shrubs than others"; a shrub with a tree in its own circle, both ways as for the ring |
| `refusal_laws` | what is refused | a list of faults with a rank for each. An accepted file has none of them. A refused one has a fault of the kind that is said, and none of a lower rank |
| `output_laws` | a pixel in OUT | its four bytes read back give its number; all numbers are from -1,000,000 to 13 |
| `whole_laws` | all of OUT and of the page | asking `next` until it ends gives four bytes for each pixel and no more, and the four at `4 (r D + c)` are read as the pixel in row `r` and column `c`. The line is letters and digits as numbers, 48 to 57, with the rows and then the columns; the six lines of a refusal are written out |

All of this is total: it ends, and it raises nothing, as long as there is stack. The proofs say nothing of how much stack is needed. A million rows of one pixel pass with 100,000 words of it, where OCaml allows 128 million if nobody sets another limit. When the stack is full the program ends with 3; this and the million rows are tested. Between `plan` and `answer_of` the runner calls `Program.space`, which makes three arrays. It is **not** total: that it gives arrays of the right length is proved, and that it gives them at all is not. Vox has no total function that makes an array. `wells` passes a function for it as an argument, and then `run.ml` has to promise that the function returns, with an `external`; this folder has no such line. So `space` is kept to these few lines and is given nothing but the plan. The examples have more than 1,000 rows and more than 1,000 columns for 207, 209 and 217, and 25,000,000 pixels are the most that `speed.py` tries.

## What is only tested

- [run.ml](run.ml), which reads and writes: `runner_test.py`, 44 runs.
- `examples.py`: the 25 examples of the rule, a number on each side of every limit, and the values of each argument, 3,410 cases with results that are written by hand or follow from a list.
- `compare.py`: 1,500 small maps against a slow second program in Python for 207, 209, 216 and 217. The same author wrote both, so this finds slips and no wrong reading.
- [against_reference.py](against_reference.py): the built program against [reference/trees](../../reference/trees/README.md), which another author wrote from the rule alone. With seeds 1 to 3, 15,649 cases on maps of at most 13 rows and columns, no pixel differs, also for the chain from three years to 25 m. Which reason a refusal names is not compared there (`first_told` in `refusal_laws` proves it, and the examples have pairs of reasons), nor how the sides of pixels are made.

## What is trusted

Vox and its solver, the OCaml compiler, and the declarations of Vox for arrays, strings and large numbers. `Map_spec.code` of `land_cover_years` says that the code of a character is from 0 to 255. That is the only trusted step in the files that `build.sh` compiles, those of the array library of Vox aside, and it is not in this folder. `build.sh` ends if `../trusted.py` finds another in this folder or in a shared file that is used, or does not come to its end, and the compiler refuses one too (warning 228 as an error). The array library has trusted steps of its own, and `trusted.py` does not look there: `build.sh` compares its ten files with a checksum. So a new version of Vox ends the build until somebody has looked. The laws are only as good as the shared definitions that they use, such as the walks of `zones`.

## Not said

- That the circle holds an odd number of places. Nothing here depends on it.
- What happens when memory runs out. In the runs that were tried the system of OCaml stops the program (signal 6, which a shell shows as 134) before `run.ml` can end it with 3. Any exception that does reach `run.ml` gives 3, which a stack that is too small shows.
- That the rule is what the team wants.

## Inputs without effect

All are read and checked, and a wrong one is refused. "The same" means that no result differs.

- 217: `w` and `h` of a row. 209: the area.
- 206, 209 and 216 with classes: 0 is the same as missing.
- 206 with `vote` tree: 6 is the same as 13, and all classes without trees are the same. With `vote` class the classes themselves are compared. So this holds there only for the second year, and only when trees come out.
- 216 with classes and `vote` tree: the same two. With `vote` class it was not found for any two classes.
- 209: 6 is the same as 13, and 1 to 5 and 7 to 11 are the same. Without `gaps`, 0 and missing are the same as these too.
- 207, 217 and the trees of 212, without `gaps`: missing is the same as 0.
- 212 with `blank` drop: whether the numbers are densities or heights makes no difference. With `blank` name a missing density is the same as 2, and a missing height as 3.
- 213: the losses 2 to 5 are the same, and the gains 2 to 5, and the healths -2, 0 and 2. Without `gaps`, a missing loss or gain is the same as 0. With `clash` order a loss of 1 is the same as 0. A missing health is the same as 0 with `blank` drop, and as 5 with `clash` open and `blank` name.
- 182: classes that are all forest or all other land are the same, and so are all numbers that are no class.

These were found by trying all values of one pixel, and for the entries with neighbours by made-up maps. That is a test and no proof.

## Checklist

| Kind | Here |
|---|---|
| Refuses everything | `refused_told`: a refused file has a fault, and `Fault.wrong` says which ones there are |
| Empty after a refusal | the answer is a reason and has no map; the runner then does not touch OUT (tested) |
| Same mistake twice | the laws above, and `breaks.py`: 77 mistakes in the definition and the code together, each rejected by a law, and 21 in the code alone |
| One direction | walks, faults, ring and shrubs are stated both ways |
| Length or outside | the sides of the result are said for each entry; places beyond the grid are places like others in `Land.what` and `Circle.plant` |
| Empty hypothesis | the laws ask for `accepted`. The examples have accepted files for each entry. That there is one is shown by them and not by a proof |
| Claims too much | `patch` is a function of what the program found on its way. `reached_is_in`, `in_is_reached` and `once` pin it down, so its places are fixed by the map alone |
| Unlinked argument | everything comes from the bytes of one file |
| The runner is not proved | `runner_test.py`; 19 mistakes planted in it are seen, also an exception that is not caught |
| May stop or never end | all is total but `space` and the runner. A `space` that never ends for more than 1,000 rows, or that stops above 5,000,000 pixels, is seen by a test; one that stops above 30,000,000 would not be. Rows or pixels that fill the stack are seen too |
| Steps on trust | seven planted, one in each folder that is used and in the array library: `build.sh` refuses each |

## Files

**IN** has whole numbers, the lowest byte first. First come eight with 8 bytes: the entry, the rows `H`, the columns `D`, and five arguments. For 207, 209 and 217 there follow three such numbers for each row: `w` and `h` in mm, and the area in cm². All three have to be in their ranges, also those that the entry does not use. Then come the maps, row after row from the north, with 4 bytes and a sign for each pixel. -1,000,000 is missing.

| Entry | Maps | Arguments 1 to 5 |
|---|---|---|
| 182 | GLC | |
| 206, also for 215 | classes of three years | `vote` 0 tree, 1 class; with class, 1 keeps the class for the step to 25 m |
| 216 | classes, or trees | `vote`; 1 when the map has trees (with `vote` tree only) |
| 217 | trees | `join` 4 or 8; `gaps`; `outside`; `least` |
| 207 | trees | the same, and `width` |
| 209 | classes | 0; `gaps`; `outside`; 0; `circle` |
| 210 | three contexts | `tie` 0 smallest, 1 middle |
| 212 | density or height, trees | 0 density, 1 height; `gaps`; `blank` |
| 213 | loss, gain, health | `clash` 0 order, 1 open; `gaps`; `blank` |
| 218 | sizes in both periods | |

`gaps` and `outside` are 0 for none and 1 for open, `blank` is 0 for drop and 1 for name. An argument that an entry does not have is 0.

**OUT** has 4 bytes for each pixel, as the maps of IN. It is a map for the next step, and it can be a part of the 32-bit numbers that `class_areas` reads with `-b`; putting them together is left to the caller. The page has `made ROWS COLUMNS`, or `refused` and one of `entry`, `grid`, `argument`, `length`, `row`, `value`.

**Exit codes**: 0 made, 1 other words than IN and OUT, 2 refused, 3 a file cannot be read or written, or any other exception. For want of memory see "Not said". With 3 a part of OUT may have been written.

## How unclear places were read

- With several reasons to refuse, the first of this order is given: fewer than 64 bytes, entry, grid, argument, length, row, value.
- An argument that a step does not have must be 0. The rule does not say what a number in its place means.
- 216 always gives trees. With `class` the rule has "a class or `M`" and then "ask for trees", and nothing uses the class.
- The trees of a single year have no step of their own in the rule. 206 gives them when it is given the same map three times.
- `class` for 206 gives trees at once, or the class when 216 follows. The caller says which.
- `least` and the areas are compared as whole cm².

## Reused

Unchanged: `library/{values,fill,best,mode}`, seven files of `land_cover_years` and its `map_spec`, `zones/walk_spec` and `zones/trees`. `zones/forest.ml` allows 50,000 columns and this rule 1,000,000,000: `build.sh` changes that one number in its copy, and the proofs hold as they are. `Fill` does not fit where the check speaks of the bytes of a file, as its check is an argument that is there at run time: [made.ml](made.ml) is the same with one that is not. `zones/bodies` finds areas by counting pixels, and here each row has its own area: [patch.ml](patch.ml) adds them up anew.

## Speed

`speed.py`, 5,000 by 5,000 pixels of 10 m, on an Apple M-series Mac mini: 217 2.8 s and 1.7 GB, 207 (50 m) 3.8 s and 1.9 GB, 209 (100 m) 3.9 s and 1.5 GB, 206 2.0 s, 216 2.5 to 3.4 s.

How far each row sees is found with a few thousand steps for each row of the map, whatever the window: 100 rows with pixels of 1 m and a window of 1 km take 0.1 s. What it sees is kept as a list of up to 2,001 numbers for each row, and this is made for all rows before the first pixel: 207 with 20,000 rows of a single pixel of 1 m and a window of 1 km takes 12 s and 1.0 GB, about 48 kB for each row. After that each pixel that needs its window looks at one stretch for each row of it, so 5,000 by 5,000 such pixels would look at up to 2,001 stretches each. That has not been run.
