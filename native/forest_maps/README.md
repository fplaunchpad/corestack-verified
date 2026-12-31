# Forest maps: 25 m grid, changes, distances, threshold, classes and slope

Three programs in one binary, for six entries of the catalogue. They follow [the rule](../../experiments/coverage/additionality/rule_1.md) and are written and proved in Vox, which is OCaml with refinement types. The bounds of real numbers are proved in Lean.

| Program | Word | Entries |
|---|---|---|
| A | `maps` | 183 moving maps to 25 m, 184 distance to the edge of the forest, 185 loss and gain, 187 the distance below which a share of the losses lies |
| B | `classes` | 189 classes of a given risk |
| C | `slope` | 202 slope in thousandths of a degree |

    ./build.sh                          checks all Vox proofs, builds native/build/forest_maps_proof/forest_maps, runs the examples and tests
    ./build.sh lean                     then also checks the bounds in Lean (unpacks 3 GB of Mathlib, and removes it)
    OTHER_VOX=1 ./build.sh              allows a compiler or solver with another checksum, and says so in its last line
    forest_maps maps|classes|slope IN OUT
    python3 -I breaks.py                deliberate mistakes, after a build, two at a time
    python3 -I speed.py PROGRAM         large maps

## What is proved

For the bytes of IN, `answer_of` gives an answer that is `right`: a definition in [maps_spec.ml](maps_spec.ml), [axis_spec.ml](axis_spec.ml), [near_spec.ml](near_spec.ml), [classes_spec.ml](classes_spec.ml) and [slope_spec.ml](slope_spec.ml). `page_of` gives the characters of the page, and `next` the bytes of OUT, part by part. All of this is total: it ends and raises nothing, as long as there is stack.

The definition is close to the code, so both could have the same mistake. So every figure, and every refusal with its order, is said a second time, on the numbers of the file and in other words. These laws hold for every answer that is `right`.

`build.sh` itself writes out what has to be proved for each program: what `run.ml` does with a file, and all the last laws. The compiler has to prove these statements from the files. They use full names and open nothing, so a law that is gone, that stands in a comment or that says less ends the build. The words that the laws are made of, such as `begins`, `counts` or `hold`, are defined in the files of laws and have to be read there.

| Entry | Files | The second statement |
|---|---|---|
| 183 | `maps_laws`, `lean/Bounds.lean` | the middle of a new pixel lies between the two sides of its source pixel; without a source it does not lie before the last side; an end that the bounds do not decide gives no source; the new grid covers the source with no row or column to spare. With metres this is exact and always `sure`. `sure` is true exactly when neither bound would give another number |
| 185 | `maps_laws`, `maps_output` | a state is that of the source pixel; without `regrown` a pixel is no forest from the first year on in which it was none; a change is a difference of two known states; without `regrown` nothing is gained |
| 184 | `distance_laws` | 0 for an edge pixel and no other; -1 for a pixel that is not known, or when there is no edge pixel at all; else no edge pixel is nearer, and one is nearer than a metre more |
| 187 | `threshold_laws` | the losses are counted column by column; with the bin that is given the share is held, and with any smaller number of bins it is not; no loss is nearer than the first bin, and one lies where it begins; `no loss` and `no edge` are said when, and only when, they are true |
| 189 | `classes_laws` | the top is the one in the file or the largest risk in use; the class holds the risk, and no other class does; a larger risk has no lower class; a risk of 0 is in class 1 and the top in class `n` |
| 202 | `slope_laws`, `lean/Bounds.lean` | rise and run between the first and the last of three places that are there; the bounds of the slope for that fraction |
| all | `*_refusals` | a list of faults with a rank for each. An accepted file has none. A refused one has a fault of the kind that is said, and none of a lower rank |
| all | `maps_numbers`, `maps_output`, `*_page` | which bytes of IN are which number; at which byte of OUT each number lies, and how many bytes there are; the page, character by character |

**Distances on large maps.** The definition takes the smallest of all squares. The code goes over the rows twice, down and up, and then solves each row by halves. It is proved to give the same number. How many steps it takes is measured and not proved.

### The real numbers, in Lean

[lean/Results.lean](lean/Results.lean) says word for word what is proved, about `down`, `across` and the arctangent of real numbers, with π, the sine, the root and the logarithm of Mathlib. [lean/Said.txt](lean/Said.txt) has what the theorems and the translated definitions say as Lean has read them, without notations and with the full names. It was read beside the files that it comes from, and `check.py` refuses any other text.

- The two bounds of a length to the south are at most 10⁻⁹ mm apart, and of one to the east 10⁻⁷ mm. The rule asks for 10⁻⁶.
- A row or column that is sure is the right one, and the only one. One that is not sure is off by no more than these lengths, and the middle is that close to a side. The same for "none". A row or column is given only when the middle is before the end of the source, for certain.
- A number of rows or columns is never too large, and enough but for these lengths. When it is sure it is `ceil(length / 25,000)`, and else the length is that close to a whole number of new pixels.
- A slope `s` that is sure has `s - 1/2 <= angle < s + 1/2`, and no other number has. Without `sure` the angle is less than 10⁻⁹ of a degree from the upper end, on either side. So a slope that is clear of the half steps has to be sure.
- One number only fits for each row, column, number of rows or columns, and slope, also when it is not sure.
- The limits of the classes in whole numbers are those with powers of 2 of the rule.

## One answer

For each file there is one answer only: `only_one` in [maps_unique.ml](maps_unique.ml), [classes_unique.ml](classes_unique.ml) and [slope_unique.ml](slope_unique.ml).

- **A**: two answers that are `right` for a file have the same bytes of OUT and the same page. The distances, the threshold and `sure` are shown to be the same from the laws alone, so these laws leave no freedom. The rows and columns with metres too. With degrees the theorem takes as arguments that one row and one column fit, which are `row_one` and `column_one` in Lean.
- **B**: one number only meets `result_told` for a pixel, when the top is given. The top and the number of pixels are the same in two answers by the definition.
- **C**: one list of bytes only meets the laws of OUT. The theorem takes as an argument that one slope fits, which is `slope_one` in Lean.
- **Refusals**: a reason with a fault of its kind, and none of a lower rank, is the one that is said (`only_reason`, in all three).

That an argument of these theorems is the theorem of Lean with the same name is seen by reading. No tool passes a theorem from Lean to Vox.

## The step between Vox and Lean

`lean/check.py` writes [bounds_spec.ml](bounds_spec.ml), the file that Vox compiles, in Lean with `../ground/lean/translate.py`. It makes four changes to a copy of that script, for `||`, `not` and definitions that use other true or false ones. The laws with degrees and the law of the slope end in definitions of that file, and the theorems of Lean begin with them. So a middle that is off, another size of a new pixel or an end that gives the last row, put into the definition, the code and the laws alike, ends the build of Vox or of Lean.

| Law in Vox | Definition in both | Theorem in Lean |
|---|---|---|
| `grid_in_degrees` | `rows_lie`, `columns_lie`, `rows_are`, `columns_are` | `rows_count`, `columns_count`; the first two are the assumptions of all |
| `row_in_degrees` | `row_is` | `row_near`, `row_right`, `row_doubt` |
| `column_in_degrees` | `column_is` | `column_near`, `column_right`, `column_doubt`, `column_floor` |
| `doubt_told` | `row_sure`, `column_sure`, `rows_sure`, `columns_sure` | the same theorems |
| `slope_told` | `slope_fits`, `slope_is`, `slope_sure` | `slope_right`, `slope_only` |

Two steps are still seen by reading only: that `n` / `d` of a slope is the sum of two squares that `two_gradients` speaks of, and that `Scale.holds` of the classes has the whole numbers of `class_limits`. [step_test.py](step_test.py) and [examples.py](examples.py) look for mistakes there too.

## What is trusted

- Vox with its solver, the OCaml compiler, the system of OCaml, Lean with the three usual axioms, and Mathlib.
- `../ground/lean/translate.py`, and that whole numbers of Vox and of Lean are the same.
- The declarations of Vox for arrays, strings and large numbers. `build.sh` compares the array library and `library/fill.ml` with a sum.
- `Map_spec.code` of `land_cover_years`: the code of a character is from 0 to 255. `../trusted.py` finds no other in the files that `build.sh` compiles, and `build.sh` ends if it does, or if it does not finish. It searches the text for the known ways to trust something, so it does not prove that there is none.
- The compiler, the script that calls it and z3 are those with the checksums in `build.sh`, which prints them and ends at others. It takes no library, option or setting of Python from the caller, and no file from an earlier build. [totals.py](totals.py) ends it when a function is not total, except `Fill.blank`, when a file of laws does anything but define, or when a file holds a module with the name of another file.

## What is only tested

- [run.ml](run.ml): 891 runs of [runner_test.py](runner_test.py). It reads, writes, and makes the two arrays of program A, by a call of `Fill.blank` of the library for each. That function is not total. The lengths it is given are proved. Programs B and C need no such step. The tests compare all bytes, with one file as IN and OUT, pipes, a full disk, no standard error, a stack that is too small, no memory, and maps of up to 1.6 million new pixels and 1.2 million risks with a stack of 100,000 words. For the distances of the large maps the third year alone has an edge. Of the largest new map, 4,096 by 4,096, only the page and the exit code are looked at. The largest slope has 4.2 million pixels. A runner that does something else only above that, or reads only the first 100 MB of IN, would not be seen.
- [examples.py](examples.py): 131 cases, with those of the rule, those that its section 11 asks for, and a centre, a side, an end and three slopes that are not sure.
- [step_test.py](step_test.py): 72 checks, with lines half a mm on either side of a centre and of the end of a new pixel, from five latitudes and also at row and column 4,000, and four lines that the bounds do not decide.
- [compare.py](compare.py): made-up small maps against a slow plain version in Python. The same author wrote both, so this finds slips and no wrong reading. 4,000 cases of each program with seed 2, and 400 with each build.
- [effects.py](effects.py): 281 numbers of the input, each changed alone.

## Not said

- How much stack, memory and time is needed. When the stack is full the program ends with 3. When there is no memory the system of OCaml aborts it (signal 6), and no code can be given.
- That the bounds are as narrow as they could be. They could be wider and still meet the lengths above, and then more would be not sure.
- What is in OUT when writing fails midway. The program ends with 3 without a page, and OUT keeps what was written.
- That a file exists for each case of a law. The examples show it for each reason and each kind of answer.
- That the rule is what the team wants.

## Inputs without effect

Each is read and checked. The rule wants all of these.

- `x0` and `y0` with metres: not checked either. The new grid starts at the corner of the source.
- `x0` with degrees changes no result. It can only be refused. All columns are equally wide.
- `H`, `W`, the sizes of each map, and the lengths of lists: when one is changed alone the file is refused, as the bytes do not fit.
- `kind` alone, for a file with degrees whose `dx` or `dy` is above 1,000,000, as for all real maps: it is refused. With smaller ones it has an effect.
- The values of a source pixel that holds no centre of a new one: only whether they are in their range counts.
- A risk where `use` is 0: only whether it is in its range counts.

With other values more can be without effect, for example `regrown` when no pixel becomes forest again.

## Large numbers

- Lengths, bounds, sides of the new grid before the limit is checked, powers in the classes, and all of the slope but the heights are `Bigint` and cannot overflow.
- Pixels, places, squares of distances and counts are machine numbers of 63 bits, each with a proved limit. The largest is 625 times a sum of two squares, below 2^59. A sum or product that does not fit is not silent in Vox: it needs a proof that it fits, or is said to wrap.
- A number of 8 bytes that does not fit in 63 bits is taken as the largest or the smallest one that does. All numbers that are checked are refused there. `x0` and `y0` with metres are not checked and have no effect.

## Files

All numbers have the lowest byte first and a sign. Maps are row after row from the north, and in a row from the west.

**A, IN**: 21 numbers of 8 bytes, and then the maps `inside`, `division`, `s1`, `s2`, `s3` with 4 bytes for a pixel.

| Number | What |
|---|---|
| 0 | `kind`: 1 degrees, 2 metres |
| 1 to 6 | `H`, `W`, `x0`, `y0`, `dx`, `dy` |
| 7 to 10 | `regrown`, `border`, `blank`, `share` |
| 11 to 20 | rows and columns of each of the five maps |

**A, OUT**: the source row of each new row and the source column of each new column, 4 bytes each, -1 for none. Then 41 bytes for each new pixel:

| Bytes | What |
|---|---|
| 1, 4, 1, 1, 1 | `inside`, `division`, `s1`, `s2`, `s3` |
| 1, 1, 1 | the states that count in years 1, 2, 3 |
| 9 times 1 | change, loss, gain of years 1 to 2, 2 to 3, 1 to 3, by the states of the maps |
| 9 times 1 | the same by the states that count |
| 4, 4, 4 | the distances of years 1, 2, 3 |

A change is 1 for loss, -1 for gain, 0 for none and 2 for not known. **Page**: `made ROWS COLUMNS`, `sure true` or `sure false`, and `threshold N`, `no loss` or `no edge`, a line each.

**B, IN**: the number of risks, the number of uses, `n` and `top` with 8 bytes, then the risks and then the uses with 4. **OUT**: one byte for each pixel. **Page**: `made PIXELS V`.

**C, IN**: `H`, `W`, the lengths of `east` and of `south`, and the rows and columns of the map with 8 bytes, then `east` and `south` with 8, then the heights with 4. **OUT**: for each pixel the slope with 4 bytes and 1 or 0 for `sure`. **Page**: `made ROWS COLUMNS`.

A refusal gives the page `refused REASON` and leaves OUT as it was. In this order:

- **A**: `length` (under 168 bytes), `kind`, `rows`, `columns`, `width`, `height`, `sides`, `regrown`, `border`, `blank`, `share`, `size` and a map, `length` (the maps do not fit), `value` and a map, `pixels`.
- **B**: `length` (under 32 bytes), `pixels`, `lengths`, `classes`, `top`, `length`, `risk`, `use`, `above` (a risk in use above `top`), `zero` (all are 0).
- **C**: `length` (under 48 bytes), `rows`, `columns`, `easts`, `souths` (the length of a list), `length` (it ends before the lists do), `east`, `south`, `size`, `length`, `height`.

The program ends with 0, with 2 for a refusal, with 1 for other words, and with 3 when a file cannot be read or written or the stack is full. Without memory it is aborted with signal 6. The code is the same when standard error is closed.

## Beside a second program

`against_reference.py` compares every number of OUT, the page and the reason of each refusal with [reference/additionality](../../reference/additionality), which another author wrote from the rule alone: 18,009 cases with three seeds, among them a strip of one degree pixels around the earth and one from 60 degrees north to 60 south. No difference, and no case in which one side was not sure. Of fourteen mistakes planted in the second program, twelve show as differences, one stops it, and one, a limit of the slope that is half a step off, shows only as cases that are not sure. So more than one of these in a thousand cases is a failure.

## Checklist

| Kind | Here |
|---|---|
| Refuses everything | a refused file has a fault of the kind that is said; the examples have accepted files for each program |
| Same mistake twice | the laws, the 67 mistakes of BOTH and the 8 of JOINT |
| Order of refusals | proved with ranks, and mistakes that exchange two reasons |
| Missing becomes zero | -1 and 2 stay apart from 0 in states, changes, distances, classes and slopes; the one 0 for "no source" is that of the rule |
| Limits and ties | a centre on a line, a risk on a limit and "at least" are in the laws and in the examples |
| Unused input | `effects.py`, and the list above |
| The runner is not proved | `runner_test.py`, and 36 mistakes in `run.ml` |

## Where the rule was open

- The rule has no files, so `length` is ours. It is looked at as soon as numbers are needed that may not be there. Any other reason of the rule keeps its place.
- `dx` and `dy` with degrees have no upper limit of their own: a large one fails at `sides`.
- With `sure` false, all results follow from the smaller numbers. Our bounds are narrower than the rule asks for, so another program can be unsure where this one is sure.
- In program B, `V` is 0 when no pixel in use has a known risk, as section 11 says. The page then says 0 also when IN gives a `top`, and not that `top`.

## Speed

One run each on a Mac mini (M4 Pro), with other work beside it. The maps are made up.

| Map | Time | Memory |
|---|---|---|
| A, metres, 4,096 by 4,096: many edges, few, none | 20, 20 and 14 s | 2.4 to 2.6 GB |
| A, metres, 1,000,000 by 16, and 16 by 1,000,000 | 17 and 18 s | 1.6 and 1.8 GB |
| A, degrees, 3,400 by 3,400, to 4,559 by 3,537 | 17 s | 1.5 GB |
| B, 16,777,216 pixels | 0.9 s | 0.1 GB |
| C, 4,096 by 4,096 | 41 s | 0.1 GB |

The memory is what macOS counts as resident, and can be less than what is used.

## Reuse

The search for the nearest pixel is that of [suitability](../suitability/README.md): `products.ml`, `near_laws.ml` and `near.ml` are copied when it is built, with 4, 5 and 3 lines changed for a larger grid, and `build.sh` ends if the originals change. `near_all.ml` adds a search of all rows. Also used: `library`, the digits, words and bytes of `land_cover_years`, `walk_spec` of `zones`, `product` of `hazards`, `made` of `trees`, and the ellipsoid and arctangent of `ground` with its Lean proofs.

Lines without blanks and comments, by `experiments/reuse/count.py`. Lines are long here, most of them below 250 characters.

| Definition | Law | Code | Not proved | Tests and scripts |
|---|---|---|---|---|
| 856 | 1,172 in Vox, 729 in Lean | 909 | 38 | 793 |

The statements that `build.sh` writes out are 230 lines more, and are not counted here.

## Mistakes that are rejected

`breaks.py` plants 215 mistakes, and runs the 67 of BOTH a second time.

| Kind | Number | Rejected by |
|---|---|---|
| BOTH, in the definition and in the code | 67 | Vox, in a file of laws |
| CODE, in the code alone | 36 | Vox |
| JOINT, in the definition, the code and the laws | 8 | Vox, in a later law or in a statement of `build.sh` |
| LEAN, in the bounds or their proofs | 33 | Lean, or `lean/check.py` for a step on trust, an axiom, a missing result or another module |
| SAID, a statement that hides a notation, has a name of its own in the place of a real one, or says less, with a proof that fits | 3 | `lean/check.py`, as Lean reads something else than `lean/Said.txt` |
| RUNNER, in `run.ml` | 36 | `runner_test.py` |
| TESTS, in proved code: the stack and the time | 5 | `runner_test.py` |
| BUILD, a step on trust in each folder used, `trusted.py` that fails, sources, theorems, compiler, solver, library or calls that are not as they should be | 27 | `build.sh` |

SEEN runs the 67 of BOTH again without the laws, to see that the tests can fail: each is seen, 66 by `examples.py`, 8 by `step_test.py`, 47 by `compare.py` and 18 by `effects.py`.

A proof that fails does not show that its law is false. It could be too weak for a law that still holds.
