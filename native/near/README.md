# What a water body or a point lies near

The [rule](../../experiments/coverage/zones/rule_2.md) in Vox, sections 3 to 9 with all arguments: whether a drainage line meets a water body, whether it belongs to a river or a canal, the largest stream order and catchment in it, its best year, the corner farthest from its centre, the nearest water pixel to a point, and the watersheds around a point. These are entries 138, 139, 30, 150, 151, 153 and 154 of the catalogue.

```
native/near/build.sh               # proves everything in Vox, links the runner and tests it, about 50 s
native/near/build.sh lean          # also the numbers of number_spec.ml in Lean, for which 3 GB are unpacked and removed again
python3 native/near/breaks.py      # deliberate mistakes; "breaks.py lean" plants those that Lean has to find
```

## Input and output

`native/build/near/near IN OUT` writes one line for each line of IN. A line is one question. All numbers are whole, decimal and of any size, with blanks, tabs or returns between them.

**Positions** are whole numbers over a unit `u`, at least 1, which is given first: with `u` = 10^8 the number 7800025000 is 78.00025 degrees. So a decimal number of a file is exact. A binary number is exact with a power of two as unit. `x` stands before `y`.

**Lists** are their count and then their items. A *run* is a list of corners `x y`. A *line* is a list of runs. An *outline* is a list of parts, each a list of rings, each a run, the outer ring first. The first corner need not come again at the end.

| Section | Line |
|---|---|
| 3 | `1 u`, lines, bodies |
| 4 | `2 u D partial pick unnamed`, rivers, canals, bodies. `partial`: 0 plain, 1 unknown. `pick`: 0 nearest, 1 first. `unnamed`: 0 accept, 1 skip. The count -1 is an absent list. A feature is `shape f1 f2 f3` and then a line (`shape` 0) or an outline (1) |
| 5 | `3 u pick x0 y0 dx dy`, map of orders, map of catchments, bodies. `pick`: 0 fine, 1 coarse, for both maps. The four numbers are the grid of the small pixels. A map is `rows cols x0 y0 dx dy`, then `0` or `1 nodata`, then its numbers row after row. A body is `0` and a list of `row column`, or `1` and an outline |
| 6 | `4 score layer`, bodies. `score`: 0 lead, 1 sum. `layer`: 0 top, 1 votes. A body is the lists `k`, `kr`, `krz` |
| 7 | `5 u parts`, bodies. `parts`: 0 all, 1 first |
| 8 | `6 u x y D need x0 y0 dx dy`, maps. A map is `rows cols` and its codes |
| 9 | `7 u x y D`, watersheds |

`f1 f2 f3` are name, number and code of a river, or name, code and project of a canal, as numbers that the asker gives to them. -1 is a missing field, a missing share, order, catchment or code.

A line of OUT begins with 0, or it is one number that says why the question is refused. After the 0:

| Section | Numbers |
|---|---|
| 3 | for each body `why touch` |
| 4 | `rivers canals`, 1 when the list was there; for each body `why type index f1 f2 f3 g1 g2 g3 distance sure`. `type`: 0 unknown, 1 river, 2 canal, 3 individual. `f` are the fields of a river, `g` of a canal. `index` counts from 0 |
| 5 | for each body `why order catchment fits` |
| 6 | the year of the layer; for each body `year score`. Years count from 0, the oldest |
| 7 | for each body `why part corner x y distance sure`. Both numbers count from 0, and `x y` are over `u` |
| 8 | `how reaches sure distance row column x y`. `how`: 1 here, 2 near, 0 none. `x y` are over 2 `u` |
| 9 | `sure`; for each watershed that is near or refused `index why distance` |

Distances are in millimetres. -1 is none. `why` is 0, or the body is refused and all its other numbers are -1.

| Why | |
|---|---|
| 1, 2 | a word that is no whole number; numbers in none of these formats, also an empty line |
| 3 to 9 | `u` below 1; `D`; the point; `dx` or `dy`; no map; maps of different size; `need` |
| 10, 11 | lists of shares of different length; a share |
| 12 to 16 | body: no part or a part without a ring; fewer than 3 corners; a corner, or the centre, out of range; more than 2 degrees; no area |
| 17 | `fine` for a body that is an outline |
| 18, 19 | line without a part or a part without a corner; a corner of a line, river or canal out of range |
| 20, 21 | river or canal as an outline: no part or a part without a ring; fewer than 3 corners |

The first reason that holds is given: for a body its own from 12 on, then those of lines, or of rivers and then canals, each in the order of the list.

The program prints `done` and ends with 0, also when questions were refused. It ends with 3 when a file cannot be read or written, or when the stack is full, and OUT can then be there in part, cut after a whole line or within one. It ends with 1 for other words. When standard error is closed the message is lost and the code is the same. A 2 is none of its own codes: the system of OCaml ends a program with 2 when it cannot go on, for example without memory, and OUT may then be there in part too.

## Files

| | |
|---|---|
| [number_spec.ml](number_spec.ml), [shape_spec.ml](shape_spec.ml), [rule_spec.ml](rule_spec.ml), [question_spec.ml](question_spec.ml), [text_spec.ml](text_spec.ml) | the definition, and the code too where nothing faster is needed |
| [scan.ml](scan.ml), [quick.ml](quick.ml), [program.ml](program.ml) | reading a line, looking up numbers of maps, and the whole program |
| [plain_shapes.ml](plain_shapes.ml), [plain_bodies.ml](plain_bodies.ml), [plain_rules.ml](plain_rules.ml), [plain_answers.ml](plain_answers.ml), [plain_places.ml](plain_places.ml) | the second statement. `plain_places.ml` says which number of a line is what |
| the `_laws` files, [told.ml](told.ml) | that both say the same. `text_laws.ml` and `whole_laws.ml` begin with a second statement of their own |
| [lean](lean) | what the numbers of `number_spec.ml` are in the plane and on the ellipsoid |
| [edges.ml](edges.ml), [second.py](second.py), [made.py](made.py), [effects.py](effects.py), [runner_test.py](runner_test.py), [breaks.py](breaks.py), [against_reference.py](against_reference.py) | tests |
| [said.txt](said.txt) | what the compiler reads in the statements |
| [run.ml](run.ml) | opens files and writes, not proved |

## Proved

**The program gives the definition.** `Program.first` and `Program.next` hand out the output line by line: what was to come is this line and what is to come after it, there is less of it each time, and the end comes when nothing is left. All together is `Text_spec.output` of the characters of the input. All proved code is total: it ends, and raises nothing, as long as there is memory and stack.

**The whole output in other words** (`output_told` in [whole_laws.ml](whole_laws.ml)), for every input. The input is cut into lines, and nothing is lost. The output has as many lines. Line i of the output is right for line i of the input, by `line_says`: it is `1` and some word is no number; or `2` and the line is no question by its places; or one reason that holds while no earlier one does; or `0`, no reason holds, and `says` in `plain_answers.ml` holds of the numbers after it. The numbers of an answer are read back from its characters, with one blank between two.

**Which number of the line is what** ([plain_places.ml](plain_places.ml), proved in [place_laws.ml](place_laws.ml)). The numbers of a line are counted from 0, and each place is worked out from the counts of the line that stand before it, without the functions that read a line. `is_question` says which lines are a question: no count is below 0, each choice and kind is one of its numbers, and the last thing ends where the line does. `stands` says of every number of the question at which place it stands: number 5 of a line of section 5 is the width of a small pixel, number 6 its height, and corner j of a run that begins at place i has its x at i + 1 + 2 j. An item is there exactly for the numbers from 0 to below its count. The proof is that `read` takes a line exactly when `is_question` holds, and that then `stands` holds of what it read. So `2` is given for no other line.

| Section | What `says` says |
|---|---|
| all | which number of a line is what; the numbers of body n stand after those of the n bodies before it, and nothing after the last |
| refused | which part, ring, corner or two corners show the reason, and that no places show an earlier one |
| 3 | a corner or a side of the body and of the line, by their numbers, that have a point in common; or no two have |
| 4 | the match is near and counts, and any other that is near and counts comes later, or is farther away. The distance, also that of any other, is that of two sides, and no two sides are nearer, or 0 and a corner of one is in the other. When each type is given |
| 5 | some pixel of the map at a named place has the number, is not missing, and is under the body by inequalities; no such pixel has a larger one. `fits` with a power of 2. One small pixel counts as 0.09 ha, as the rule has it for pixels of 30 m, whatever `dx` and `dy` are |
| 6 | the year has the largest number, no earlier year has as large a one; for the layer by body or by votes |
| 7 | the corner is that of an outer ring; none is farther, and none that is earlier is as far |
| 8 | here: the point is in the pixel and it is water. Near: the pixel is water within D; no other is nearer, and none in an earlier row or column as near. None: no pixel is water within D. `reaches` by the four sides |
| 9 | each entry is a watershed that is refused or near, in the order of the list; each watershed has an entry or is neither |
| 4, 7 | the centre from triangles in place of sides, and rounded: an inequality with a half going up |
| 4, 7, 8, 9 | the scales are those of `number_spec.ml` for the latitude, and `sure` is given out as it is |

**Touching is distance 0** ([touching_laws.ml](touching_laws.ml)), section 2 of the rule. These are laws in Vox about the words `touches` and `distance` of `shape_spec.ml`, for any scales `k` of the flat map that are both above 0. The theorem about the whole output does not use them.

| Law | For every such `k` |
|---|---|
| `touch_scaled` | two sides touch on the flat map exactly when they touch as they stand |
| `shapes_scaled` | the same for a body and a line or an outline, when each corner is put on the map. So touching does not depend on `kx` and `ky` |
| `touch_is_zero` | a body and a line or an outline touch exactly when there is a distance and its square is 0. Nothing is asked of the shapes: they may have holes, parts of one corner, faults, or no corner at all. Without a side on one of the two there is no distance, and they do not touch |
| `touch_given` | shapes that touch have a distance, and it is 0 in millimetres, for a unit above 0 |
| `match_given` | section 4: when the river or canal of the answer touches the body, its distance is given as 0, for a unit above 0 |
| `watershed_given` | section 9: a watershed that is not refused and touches the point has an entry, with the distance 0, whatever the limit is, for a unit above 0 |

- **What they do not say.** That `touches` is "having a point in common", and that `distance` is the smallest distance between a point of the one and a point of the other, is proved in Lean for two sides, and not for whole shapes. Both words ask `overlap` first, whether a corner of the one is in the other. So `touch_is_zero` cannot see a mistake in `overlap`, and that it is enough to look at corners and sides is the rule's own argument and not a theorem here.
- **The last three do not hold the other way round.** A distance is given in whole millimetres, so shapes that are less than half a millimetre apart are given 0 too. Example 3 of the rule is one: the line is 0.11 mm north of the body, section 3 says that they do not touch, and section 4 gives the distance 0. `edges.ml` has both.
- **That the scales of the program are above 0 is proved in Lean** (`scales_pos`), for each latitude from -60 to 60 degrees, both included, and for the rounded whole numbers that `scales` gives. The step from there to these laws is made by reading: no tool checks it. The program uses scales only at the centre of a body that is not refused or at a point in range, and both lie within these latitudes.
- With a scale of 0 `touch_scaled`, `shapes_scaled` and `touch_is_zero` are false, as the flat map then folds shapes onto each other. The last three would hold with any scales, since what touches still touches when it is folded. That is an argument and not proved: they ask for scales above 0 because their proofs use `touch_is_zero`.

**What the statements are read as.** [said.txt](said.txt) is what the compiler reads in all laws of `touching_laws.ml` and `whole_laws.ml` and in the types of `program.ml`, each whole, with every name in full and with `total` where it holds. It goes on to the 58 types and 421 words that they reach. No word has an equation of its own, as some other folders have, so the text has their definitions. [said.py](../said.py) makes it anew in each build and compares it, sign by sign, with the text that is kept here. So the build stops when a law is gone, stands in a comment or says less, or when a word or a type that the text shows means something else.

The text does not show everything, as the compiler prints two things alike that have one name. So `build.sh` also refuses

- another list of files than the one that it holds, or another order;
- a file that gives a sign such as `&&`, or a word that stands as a sign such as `mod`, a meaning of its own;
- in a shared file, a module with the name of a file or of a module of the library; in a file of this folder, every module, functor and `include`, but for the short names `View` and `Big` for two modules of the library;
- another text than the one that was read of `run.ml`, the tests, `areas/voxc`, `trusted.py`, `said.py`, `lean/check.py`, and `look.py` and `Look.lean` in [native/lean](../lean), by their checksums. The Vox compiler, Z3 and the array library have checksums too.

The list and the checksums are compared first. The signs, the modules and the text are looked at after the files are compiled and before a program of this folder runs, since a program could write the files that are looked at. All this is there against a change that goes unnoticed. It is none against somebody who rewrites `build.sh` or renews the kept text together with the change: those have to be read like the rules themselves.

What is left to a reader is that these definitions say what the rule says. They were read once beside [rule_2.md](../../experiments/coverage/zones/rule_2.md), and no difference was found.

**In Lean**, about `number_spec.ml` as written by `translate.py` of [native/zones](../zones), used unchanged. [Results.lean](lean/Results.lean) has the statements. [Said.txt](lean/Said.txt) has what the theorems and the translated definitions say as Lean has read them, without notations and with the full names. It was read beside the files that it comes from, and `lean/check.py` refuses any other text.

- For each latitude from -60 to 60 degrees: the bounds for `kx` and `ky` are 2 · 10^-9 mm apart and hold the real value. `sure` is 1 exactly when both bounds have the same nearest whole number, for `kx` and for `ky`, and then the scale is the nearest whole number to the real value. Without `sure` it is within 1/2 + 10^-9.
- The fraction for a point and a side is the square of the smallest distance, and it is reached. Two sides that cross have a point in common; of two others no points are nearer than one of the ends is. Two sides touch exactly when they have a point in common. That this does not depend on the scales is proved in Vox alone, by `touch_scaled`. Touching is the word `touch` of `number_spec.ml`, which `shape_spec.ml` uses and `translate.py` writes.
- A point on a side, the ray to the east, comparing two squares, a limit in metres, and the nearest whole number to a root are what the rule says of real numbers.

Lean and Vox are joined by the text of `number_spec.ml` alone: no tool checks that a law in Vox uses a theorem of Lean in the right place.

**Numbers.** All numbers of a question and of the answer are Bigint, without a bound. Machine numbers are only the places of characters in the input and the codes of characters.

**What the second statement shares with the definition.** It uses the types; the functions of `number_spec.ml`, for which Lean is the second statement; `best_years`, which is said to be right body by body; `part_sides`, `outline_sides` and `shape_sides`, for which `place_in` and `number_of` say that they have each side from corner j to the next, and nothing else; `cut` and `append`, of which `is_cut` says that nothing is lost at the blanks. The places of the numbers are said twice, in `question_spec.ml` and in `plain_places.ml`, and no place is said only once. That the tables above say the same as these two is not proved: they are for people.

**One answer for every reader.** A reader of the last theorem names a line of the input, a body or entry, a watershed, and a river or canal (`numbers`). For these he is shown one question and one set of places, sides, distances and scales. He may then try any other places against them: any number of the line, any place of a fault, and any corner, side, part, pixel or year (`line_others`). What he is shown cannot depend on what he tries: these arguments are `@ ghost`, and the compiler refuses a result that is worked out from them. Without this a wrong program would pass, by showing each reader another question that agrees with the line at the one place he asks for; `breaks.py` plants two such programs, one that says "touches" of a line far away and one that refuses a line in range.

We looked for the same order of "for all" and "there is" in each part of `line_says`, `run_refused` and `says`. What may depend on the numbers named first is this:

- the question: it is also what `Question_spec.read` makes of the line, so it is the same for every body;
- the places that show a reason, a touch, a largest number, a best year or a farthest corner: each stands against everything that is tried, so any of them will do;
- the river and the canal that match, which may depend on the other feature that is named: the one given out has its index, fields and distance in the output, and that there is none is said for every other feature;
- the entry of a watershed, or what shows that it has none.

That two outputs for one input that both meet the statement are equal is not proved. By reading we found no number of the output that the statement leaves open, apart from what `number_spec.ml` settles.

## Tested only

- `run.ml`: `runner_test.py` compares OUT byte for byte for an empty file, 6,000,000 empty lines, lines of 1,000,000 corners and of 300,000 bodies, maps of 1000 by 1000, 1 by 1,000,001 and 1001 by 1000, a longer old output, one file for IN and OUT, a pipe as IN or OUT, a link as OUT (it stays one, and no other file is left beside it), lines that begin with `#` or hold only blanks, and a line without an end. It checks exit codes with no room (also when only closing the file fails), a full stack, a closed standard error, a missing file, a folder as a file and other words. What happens without memory is not tested, nor a file above some 10 MB: a runner that cut its input at 100 MB would not be noticed.
- The number of each byte: all 256, in three places of a line.
- 127 examples: all 38 of section 11 of the rule and values on both sides of the limits.
- 40,000 made-up questions with few small numbers, so that ties and corners on sides are common, against `second.py`, the rule once more in Python with fractions. The same author wrote it.
- One latitude at which `ky` is so near a half that `sure` is 0, and one 7.5 · 10^-7 mm away from a half, where it is 1.
- `effects.py` changes each number of 20 questions alone. Each gives another answer, but for those below; a refusal does not count as one. Counts and kinds of things have only to change the line, since another value makes a line that is no question. Each of the seven choices of the rule gives another answer in a question made for it.
- `against_reference.py` compares every number of the answers with [reference/near](../../reference/near), a second program that another author wrote from the rule alone: 44,734 made-up questions with three seeds, no difference (versions 1 and 2). At first 4 answers of 14,942 differed, all of section 5: the rule did not say whether a body of pixels beyond 180 degrees east is refused with `fine`. The rule says it since then. Of ten mistakes planted in the second program, nine show as differences, and one stops it.
- `breaks.py` plants mistakes and says which tool rejects each: 166 in the definition, and in the code too where that is apart, 2 with laws that suit each reader, and 24 in the code or the definition alone, are rejected by Vox; 20 of the 166 are in how a line is read. One of the 166, an end of the second side that is not asked for, is a mistake in the word `touch` and changes no answer: such an end is a corner of the line or outline on the border of the body, so it is in the body. 2 in the definition and the second statement alike, which make touching and distance 0 differ, one in each direction, are rejected by Vox in `touching_laws.ml`. So are 14 laws there that say more than is true, each in the proof of that very law; 6 of them ask for less of the scales, 2 for `touch_scaled`, 1 for `shapes_scaled` and 3 for `touch_is_zero`. 39 changes in which all proofs hold are refused by the comparison with `said.txt` or by the look at signs and modules: after most of them the laws of touching, the last theorem or `program.ml` say less, one of them by a module with the name of `plain_bodies.ml`, with which each reason to refuse a line holds; the others only have a module or a sign that is not allowed. 28 in `number_spec.ml` are rejected by Lean; 4 statements that hide a notation, have a name of their own in the place of a real one, speak of touching as typed by hand, or say less, with proofs that fit, are refused by the comparison with `lean/Said.txt`; 27 in `run.ml` by `runner_test.py`; 34 by `build.sh`: steps on trust, changes of the array library, a file more or less or in another place, another text of `run.ml`, of a test or of what looks at the proofs, laws that are not marked total, old compiled files, and other tools. Four changes that are no mistake are accepted, and so are the files of Lean without a change. A proof that fails does not show that the law is false.
- Real data of Chintamani against `second.py`, once, by a script that is not kept here: best years of 2,676 water bodies with seven and nine years, their farthest corners with `all` and `first`, and the 114 watersheds around 60 points. No line differs. For sections 3 and 4 the borders of 12 watersheds stood in for lines and rivers, with 25 and 12 bodies: no line differs. Sections 5 and 8 have seen no real map

### Numbers that do not change the answer

| Number | Why the rule wants that |
|---|---|
| fields of a feature that is not the match | only those of the match are copied. With `skip`, the first two decide whether it counts |
| third field of a feature, with `skip` | a name or a number is enough |
| number of a large pixel that is not under the body | it is not asked for |
| corner and size of the small pixels, for an outline | the outline has its own positions. `dx` and `dy` are still refused when below 1 |
| size of a large pixel, while it holds the same middle | only the pixel that holds it is asked for |
| shares in range in the lists after the one that decides, with `lead` | the first list with a share above 0 decides alone |
| a share in the deciding list, while it stays below the best | only the best is given |
| unit of a question of section 5 | it decides only what is out of range or too wide |
| `D` without a line, river or canal | no distance is compared with it |
| unit, point, `need` and grid with maps without water, while `reaches` and `sure` stay | there is nothing to be near |
| code of a pixel in one map, while the number of maps with water stays on the same side of `need` | only `need` decides |

A test with 20 questions does not show that a number matters in every question where it should. The second statement does.

## How the rule was read

1. `pick` of section 5 is "for each map alone". Here one `pick` holds for both maps of a question; two questions give the other cases.
2. `kx` and `ky` in section 4 and 7 are taken at the centre after it is rounded to 10^-9 degrees.
3. All bodies of a question in section 6 have their own number of years, and year i is the same year for all: counted from the oldest.
4. A body without a pixel has no part, reason 12.
5. Without a best year the score is -1. The rule gives none.
6. A faulty river refuses a body also with `unnamed` = `skip`, when it would not count.
7. `reaches` and `sure` are given also when the point is in water or nothing is near.

## Not said

- That the time is short. For each pair of a side of a body and a side of a line, touching takes about 0.6 µs and a distance 1.7 µs, so 10 million pairs take 6 s and 17 s. There is no index: for a whole tehsil the caller should leave out features that are farther away than D can reach, which changes `index` and may hide a faulty one, and cut maps to a window. Nine maps of 1000 by 1000 take 2 s and 0.8 GB. A single number of n digits takes time that grows with n².
- That memory and stack are enough. The stack may take 1 GB, which was enough for a line of 10,000,000 corners (32 s, 3 GB of memory). `OCAMLRUNPARAM=l=N` gives it N words.
- That the rule is what the team wants or what CoRE Stack does, and that the flat map is near enough to the ground: the rule states both.
- That the positions, fields and maps in a question are those of a file. Whoever writes the questions has to see to it.

## Trusted

Vox and Z3, whose paths and checksums `build.sh` prints: it ends when they are not the known ones, unless `OTHER_TOOLS=1` is set; Lean and Mathlib; `translate.py`; the array library of Vox with its view of a string, whose ten files `build.sh` compares with a checksum. One step on trust is compiled here, `code_of` in `native/zones/maps_spec.ml`: a character has a number, always the same. `build.sh` ends with an error when [trusted.py](../trusted.py) does not finish or finds another step in this folder or in the shared files of `order.txt`, and the compiler makes an error of a trusted primitive in this folder. A law that need not end says nothing: `trusted.py` lists each function in a file of laws that is not marked total. Of `first`, `next` and the laws in `touching_laws.ml` and `whole_laws.ml`, `said.txt` has whether the compiler has found them total.
