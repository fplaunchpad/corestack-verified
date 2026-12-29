# Shapes of water bodies, and what is joined to them

The [rule](../../experiments/coverage/shapes/rule_1.md) in Vox, sections 2 to 7 with section 1, with all choices as arguments: the points and areas of a repaired shape, the shapes that remain, stream order and catchment at a water body, its identifier and villages, its census record, and bodies merged with ponds.

All six sections are **one program and one proof**. They share the outline, the edges, the texts and the way in and out, so a cut would have proved these twice.

```
native/shapes/build.sh     # proves everything, links the runner and tests it, about 4 min
native/shapes/breaks.py    # deliberate mistakes, two at a time, about 80 min
```

Run `build.sh` by its name, not as an argument of a shell: its first line keeps functions of the shell and `BASH_ENV` out.

## Input and output

`native/build/shapes/shapes IN OUT` writes one line for each line of IN. A line is one question. Its words are whole numbers, decimal and of any size, with blanks, tabs or returns between them. The first is the section of the rule.

A *list* is its length and then its members. A *maybe* is `0`, or `1` and a number. A *text* is its length and the numbers of its characters in Unicode, and `-1` when it is missing. An *outline* is a list of parts, a part a list of rings, a ring a list of corners, and a corner is `x y`.

| Line | Asks |
|---|---|
| `2 fill kx ky` outline, list of points | section 2. `fill`: 0 `odd`, 1 `round`, 2 `side` |
| `3 source least`, list of `drawn stored`, two maybes each | section 3. `source`: 0 `column`, 1 `each`, 2 `drawn` |
| `4 take kx ky area grow small` outline, map, map | section 4. `take`: 0 `centre`, 1 `touched`. A map is `x0 y0 dx dy` and a list of rows, each a list of maybes |
| `5 meet`, list of bodies, list of watersheds, villages | section 5. `meet`: 0 `touch`, 1 `area`. A watershed and a village are a text and an outline. Absent villages are `-1` |
| `6 noarea keep reach`, columns of the bodies, columns of the census, bodies, points | section 6. `noarea`: 0 `zero`, 1 `only`. `keep`: 0 `closest`, 1 `first`. The columns are two lists of texts. A body is `size`, a list of texts, an outline; a point is `x y kx ky`, a maybe for its size, a list of texts |
| `7 meet join`, list of bodies, list of ponds | section 7. `join`: 0 `groups`, 1 `each` |

An answer begins with 0. Any other line is one number, which says why there is no answer.

| Asked | Behind the 0 |
|---|---|
| 2 | area, lost, added, `same` as 1 or 0, and 1 or 0 for each point |
| 3 | the list of the numbers that remain; for each shape its reason and a maybe for its area |
| 4 | for each map a maybe for the figure, the pixels taken, those with a value |
| 5 | for each body the identifier, the number of watersheds, and `0` when the villages are absent, or `1`, villages met, those without a name, different names, the text, the list |
| 6 | the list of bodies chosen, the list of points kept, the list of columns, and the texts of each body |
| 7 | the number of lines; for each its list of bodies, its list of ponds and its outline; then the list of ponds in more than one line |

| Number | Reason |
|---|---|
| 1, 2 | a word is no whole number; the numbers are no question |
| 20 to 23 | *Long*, *Scale*, *Corner*, *Point* |
| 30 to 32 | *Long*, *Least*, *Area* |
| 40 to 47 | *Long*, *Scale*, *Area*, *Corner*, *Margin*, *Grid*, *Map*, *Value* |
| 50 to 52 | *Long*, *Corner*, *Number* |
| 60 to 67 | *Long*, *Reach*, *Scale*, *Corner*, *Point*, *Area*, *Names*, *Fields* |
| 70, 71 | *Long*, *Corner* |

The program ends with 0 when OUT is written, also when lines are refused; with 1 for wrong words behind its name; and with 3 when a file cannot be read or written, a reader goes away, the stack is full or anything else that it is told of fails.

## Proved

For every input, from its characters to those that are given out. The statements are written out in `build.sh`, the *contract*, and in [words.ml](words.ml) and [letters.ml](letters.ml), which have an equation with full names for each of 625 words that 33 files define: all of the definition and of the second statement, and those of the laws. `build.sh` holds both to a checksum. [marks.py](marks.py) compares each equation with its definition, sign by sign, and ends the build when a word has none. A script wrote the equations down from the sources, so they show that a word is not changed later; that they are right was read, not proved.

1. **The definition.** The pieces that [program.ml](program.ml) gives, one after the other until there is none, are the text of the definition.
2. **The second statement.** Each line is also right by [plain.ml](plain.ml), [plain_maps.ml](plain_maps.ml) and [plain_lists.ml](plain_lists.ml).
3. **One answer only.** Two lists of lines that are both right by the second statement for one input are equal, character by character, also for refusals and lines that are no question. The input can be cut into lines, and a line into words, in one way only.

| Figure | Definition | Second statement |
|---|---|---|
| in an outline | odd or even, edge by edge | the numbers of edges that go up and down past the point, added up and taken mod 2 |
| `round`, `side` | turns by the cross product | ups less downs, by an inequality that is multiplied out |
| direction of a ring | from the list of its edges | from its corners, beginning with the last |
| a pixel | the numbers of its centre | its square, and the centre as the sum of its sides |
| the largest value | kept while going through the map | a value of the list that no other one is above |
| the best key | from the end of the list | the first that no key of the whole list comes before |
| identifier, text, list | by cases on what follows | each text with `_` behind it; signs by a table |
| a line of `groups` | at the lowest body of its group | no lower body is in the group |
| refusals | what is inside each range, one `if` after the other | what is outside; the first of the numbered reasons that holds |

### Areas

`area`, `lost`, `added`, `same` and *meet with an area* are worked out from **cells**: the plane is cut at the height of each corner and each crossing, and between two heights by the sides. The contract says what these cells are, for points (x / n, y / n) with whole numbers x, y and n above 0:

- `one_cell`: a point off the lines of `lines_of` is in at most one cell, and `all_of_cell`, `no_cell`: the points of a cell are all in the shape or all out, as the cell says, and a point in no cell is out;
- `true_lines`: each of these lines is a true line, and not the whole plane;
- `areas_up`: no cell has an area below 0;
- `same_ways`, `other_ways`: when `same` is 1 the three ways agree at each point off the lines, and when it is 0 a cell with an area above 0 is given in which two of them differ;
- `common_area`, `no_common_area`: the same for two outlines that meet with `area`;
- `nearest_cm2`: the sum of the areas is rounded to the nearest, a half up, and `division`, `one_quotient`: what `/` and `mod` of Bigint give, for every number.

- `areas_add`: when the piece between two sides is cut at a height, its two areas add up to the whole; `as_rectangles`: it is not below a rectangle that is as narrow as its narrower end, and not above one that is as wide as its wider end. `cells_have_form`: the area of each cell of the program is that of such a piece, between the two sides that the cell names.

So a cell can be cut into thin slices, and its area lies between two sums of rectangles that come as near to one another as one likes. That only the area of the plane does this, and that finitely many lines have no area, is **not proved in Vox**, which has no areas of the plane.

### Edges

The contract says what the short tests with cross products mean, in points of the edges and with fractions: `on_edge_if` and `on_edge_then`; `share_if` and `share_then` for a point that two edges share; `enters_if` and `enters_then` for a point strictly within a pixel; `near_if` and `near_then` for the distance to an edge. Each goes both ways, and `first_end` and `middle_within` show that inputs of every place meet the premises.

The rule says that two outlines touch exactly when two edges share a point or a corner of one belongs to the other. Definition and second statement take this sentence. `point_in_common` proves one half of what touching means: whenever they touch, a point is given that belongs to both. Of the other half `touch_by_edge` and `touch_by_corner` have a part: when any edge of the one shares a point with any edge of the other, or the start of any edge of the one belongs to the other, they touch, in whatever part or ring these edges are. So a common point on an edge of both is found. That a common point *inside* one of them always comes with such an edge or corner is **not proved**; it is the sentence of the rule.

### Groups, reasons and types

`tied_is` and `tied_only`: what is tied to a body has it, is not left by any pair, and is in every list for which this holds. `refused_for` and `taken_when`: the reason that is given holds, none before it does, and without one none holds. `earlier` is an order without gaps (`one_before`, `before_all`), and `in_order_is` says that the names are all the known ones. The laws `any_...` make a thing of each type from any parts, so no type leaves something out. `is_asked` and `only_asked` say that a line is a question exactly when it is what `asked` writes for one.

Every function is total, `marks.py` asks the compiler for each one, and `native/total.py` lists no theorem. So the program has an answer for every input if there is room for it.

**To read**, if one wants to know what is stated: the contract in `build.sh`, between `cat > $out/contract.ml` and `END`, and `words.ml` with `letters.ml`. The same words with explanations are in the three `plain` files, [asked_spec.ml](asked_spec.ml), [text_laws.ml](text_laws.ml) and at the end of [whole_laws.ml](whole_laws.ml).

| Word without an equation | Why, and what says what it is |
|---|---|
| types | a type has no equation; the laws `any_...` |
| `Program.next`, `first` | how `run.ml` asks. They are functions with a law and no words; `contract` asks in the same way, and says what the pieces are together |
| `Vox_iarray.at`, `Vox_string_view.contents`, `Maps_spec.code_of`, `Bigint`, `Iarray.length` | trusted |

**Shared by both statements**, so a mistake in one of these would be in both:

| Shared | What fixes it |
|---|---|
| the cells, `area_sum`, `in_cm2`, `all_alike`, `share_area` | the laws of areas above, but for the area of a trapezium |
| the edges of a ring as a list, `all_edges` | equations; that `in_outline` by these edges is the same as by the corners |
| `on_edge`, `share_point`, `enters`, `is_near` | the laws of edges above |
| `outline_times`, the outline taken twice, for centres | `any_n`: a point is in it as in the outline, for any n |
| `tied`, `pairs` | `tied_is`, `tied_only`, `is_pair` |
| `earlier`, `in_order`, `decimal`, `hex` | `one_before`, `before_all`, `three_texts`, `in_order_is`, `digits_of`; for `hex` its equation |
| `asked`, which number of a line is which | its equation, and the table above, by reading. `effects.py` |
| `least`, `most`, `append`, `cut` and other small ones | equations |

By reading only: that both statements say what the rule says. **A mistake made alike in both, in the laws and in `words.ml` can pass every proof.** Against that there are the examples; `ALIKE` below checks how much they are worth. A mistake that shows only for numbers or shapes that no example has would pass.

## What reviews found

The first review, by a reader who had not written it, planted 60 changes. None was accepted, and no wrong answer was found, also not on water bodies and villages of a real area, nor on an answer of 526,000,000 bytes. It did find that a file of settings in the library of the compiler let a false law through, that a module could hide behind a comment, and that four words had neither an equation nor a line here. It wrote the laws `point_in_common`, `areas_add` and `as_rectangles`. All this is taken over, the first two are planted in `breaks.py`, and `build.sh` holds the tests to checksums. That one round found some does not mean that there are no others.

The second review, of version 2, found no wrong answer either, and agreed with exact fractions on 36,000 pairs of outlines. It planted 60 other changes. One, made alike in every file and in `words.ml` with its checksum, passed the whole build: only the first corner of an outline was asked whether it belongs to the other. `touch_by_edge` and `touch_by_corner` are its laws, and the change is planted in `breaks.py`. Eight changes passed all examples. Seven have examples from then on; the eighth is at 100,000,000 things. It also found that a test waited for ever when `run.ml` took a pipe away, and that nothing said so when `breaks.py` or `against_reference.py` was emptied. Every run of a test has a limit of two minutes, and both files have a checksum in `build.sh`, which does not run them.

## How the rule was read

The rule left room in these places. None changes an example.

1. *Characters of Unicode*: 0 to 1,114,111 without 55,296 to 57,343. A text with another number makes the line no question.
2. *Census column `uid`*: it is left out, also when the bodies have a column `uid`, which then keeps its own values and never takes one of the census.
3. *Long* in section 2 counts the points of the list with the outline. In section 4, pixels of both maps are added. In section 6 only the outlines, the points and the columns have a limit: the rule names none for the length of a text there, and none for the number of bodies.
4. *A text that is too long* in section 5 is looked at for watersheds and villages.
5. The margin counts only when it is above 0, also for a centre that lies on an edge. With `grow` 0 a centre on the east side is not taken.
6. *Two outlines touch* is read by the sentence with edges and corners, see above.
7. *`same`*: "no area" is meant for the points on which two ways differ. Shapes whose sides lie on one another differ on lines only, and are the same.
8. *A half* goes up for `area`, `lost` and `added`, each rounded by itself, so `area` with `odd` may differ by 1 from the sum of the others.
9. One question of section 4 is for one body. For many bodies the caller has to cut the maps to a window, with `x0` and `y0` to fit.
10. With `only`, a point without a size chooses when one body is near, and its difference plays no part.

No contradiction was found in the rule.

## Tested only

- [run.ml](run.ml), which opens, reads and writes: held to a checksum by `build.sh`: `runner_test.py`, 392 checks, byte for byte. Among them are a full disk, pipes and a reader that goes away, one file for both, names such as `a.csv` and `-`, settings of the caller, a byte order mark, 270,000,000 bytes to read and as many given out, a full stack and standard error closed.
- Time, stack and memory, of which the proofs say nothing.
- `examples.py`: 4,114 lines, with all examples of the rule, neighbours in the order of the refusals in one question, borders, corners and margins. About 3,800 are at the ends of the ranges and along the lists. Their answers come from a short line of Python that says the words of the rule, and `model.py` agrees with each. For each number with a range: the least, the next, the one before the largest and the largest, and each power of ten between them with its neighbours, in a question whose answer depends on it. The numbers just outside are refused. For lists: which one of 1, 2, 3 or 10 is out of range, which row has another length, 0 to 1,000 columns, texts of 0 to 10,001 characters, 1 to 11 watersheds and villages, 1 to 5 times round, and as many parts, bodies or ponds at one place.
- **Not reached by any run**: the limits of 100,000,000 things and 1,000,000,000 pixels, see below. The limits of 1,000,000 shapes and points are asked for on both sides in `runner_test.py`.
- [against_reference.py](against_reference.py) asks a [second program](../../reference/shapes/README.md), which another author wrote from the rule alone, the same made-up questions, and compares every number, text, outline and reason: 36,000 questions, no difference. It sees all of 34 mistakes planted in a copy of the second program. Lists that are too long are not compared.
- `model.py`, the rule once more in Python by another way for areas: 10,000 made-up questions in each run of `runner_test.py`. The same author wrote it, so it finds slips and no wrong reading.
- `effects.py` changes each of 588 numbers of 11 questions alone. Those that never lead to another answer are listed there with the reason.
- `breaks.py` plants mistakes:

| Kind | | Rejected by |
|---|---|---|
| `BOTH`, in the definition, with the proofs of the code passed over | 94 | a law, in Vox |
| `SHARED`, in what both statements use | 37 | a law, `words.ml` or `letters.ml`, in Vox |
| `CODE`, in the code alone | 39 | the code's own proofs, in Vox |
| `LOOSE`, in the second statement, which then says less or something else | 36 | a law, the contract, `words.ml` or `letters.ml`, in Vox |
| `ALIKE`, those of `BOTH` and `SHARED` but four with the definition itself run, as if every statement had the same mistake | 127 | `examples.py` |
| `LIMITS`, each number in the refusals but two one higher and one lower | 54 | `examples.py` or `runner_test.py` |
| `RUN`, in `run.ml` | 17 | `runner_test.py` |
| `TESTS`, in a program built without proofs | 10 | the test that is named |
| `BUILD`: steps on trust, weaker or missing laws, an emptied second statement, modules, other tools and files | 63 | `build.sh` |

Three changes that are no mistake are accepted, and the definition without a mistake passes the examples. Four mistakes are not in `ALIKE`, as no answer can show them; `breaks.py` says why. When `ALIKE` and `LIMITS` first ran, eleven mistakes and four limits passed the examples of that time, among them edges whose boxes overlap, a side that ends on the border of a pixel, and a second hole. Examples for each were added. Others may pass these. The mistakes are those that the author thought of.

The limits of 100,000,000 things and 1,000,000,000 pixels are too large for a test. A question of 10,000,000 parts without a ring takes 2.5 GB, and twice as many take twice as much, so one of 100,000,000 would need about 25 GB. So a wrong limit alike in all places, such as 200,000,000 things, or *Long* of section 7 that counts the bodies and not the ponds, is held by the equations of `words.ml` alone. The equations of `cell_area` and `hex` are held by `examples.py` too.

Times on a Mac mini (M-series), with other work running:

| Question | Time | Memory |
|---|---|---|
| repair a ring of 10,000 corners; one that goes round twice | 2.3 s; 3.8 s | 0.5 GB |
| 1,000,000 pixels, a body of 10,000 corners: `centre`; `touched`; with a margin | 1.9 s; 6.0 s; 11 s | 0.4 GB |
| two outlines of 10,000 corners: `touch`; `area` | 0.6 s; 3.3 s | |
| 1,000 bodies of 40 corners, 25 watersheds of 10,000 corners side by side: `touch`; `area` | 6.9 s; 6.7 s | |
| 1,000 bodies, 20 watersheds of 10,000 corners that all overlap: `touch`; `area` | 81 s; 59 s | |
| census: 2,700 bodies and 2,700 points; 3,000 and 6,000 | 2.1 s; 5.0 s | |
| 2,700 bodies and 2,700 ponds: `touch`; `area` | 23 s; 12 s | |
| a chain of 600 bodies and 599 ponds in no order; of 1,000 and 999 | 1.9 s; 11.6 s | 0.26 GB |
| one body and 10,000 ponds; 20,000; 100,001 | 5 s; 18 s; 420 s | |
| 1,000,000 areas; 1,000,000 points of the census with one body | 3.4 s; 3.4 s | |

**Where it is slow.** A pixel looks at all edges that pass its row, so a comb with thousands of upright teeth and as many columns took more than 100 s. Bodies are compared with watersheds one by one. The time for ponds that no body meets grows with the square of their number. A chain in no order takes the third power of its length. A single ring of 100,000 corners did not finish within 200 s and took more than 7 GB, so this program is for outlines of some 10,000 corners, not for the 100,000,000 that the rule allows. Of real outlines it has seen the water bodies, watersheds and villages of one tehsil, in the first review.

## What was taken from other folders

| From | |
|---|---|
| the array library of Vox, and `real_spec`, `walk_spec`, `maps_spec` of [zones](../zones/README.md) | as they are, each file with a checksum |
| [drought_layers](../drought_layers/README.md): `point_laws`, `distance_laws`, `parity_laws`, `text_spec`, `text_laws`, `scan` | copied, with few lines changed or none: 74, 54, 113, 29, 115 and 41 of the 74, 54, 115, 30, 118 and 48 longer lines are the same |
| the same folder: `program`, `whole_laws`, `same_laws`, and the edges of `geometry_spec` | adapted |
| [overlaps](../overlaps/README.md) | only the idea of `cell_spec`: to sort the sides between two heights |
| [village_records](../village_records/README.md): one way to cut, the head of `build.sh` | the first adapted, the other as it is |
| [village_texts](../village_texts/README.md): `marks.py`, and the examples at the ends of the ranges | `marks.py` with one thing more: a step `ghost_ (...);` in a definition is left out, as the compiler does; the examples only as an idea |
| [farm_crops](../farm_crops/README.md): `breaks.py` | its frame |

What did not fit, and the smallest change that would have made it fit:

- `outline`: only odd and even, for the centres of the pixels of a grid. It would have to give the turns of each ring, not only whether the number of edges is odd. So `round` and `side` could use it, and points that are no centres would need a grid of their own.
- `overlaps`: sorts the sides between two heights, as the cells here do. It adds areas on the ellipsoid and keeps only which parts are odd. To fit, each place between two sides would have to keep the turns of each ring too, and the area would have to be an argument.
- `near`: has the same edges and the distance from a point to an edge, but as the smallest distance of a whole shape. The test for one edge and one distance could be shared if it stood in a file of its own.
- `library`: `best.ml` has the best place by a score and a key with ties to the first, in machine numbers. Sizes and differences here fit in these, so it would do for section 6 if it took a list; with functions of a place each look at a list walks from its beginning.
- `villages`: steps 2 and 3 of section 6 are inside a larger calculation on tables, and cannot be asked for alone.

## Not said

- That outlines, names, maps or records are right or belong together, or that `area` in section 4 is that of the outline.
- Which new edges a library finds for a repaired shape. The program answers for points and areas.
- The area of a merged line. Ask section 2 with its outline.
- How coordinates are made whole numbers of 10^-15 degree.
- That the rule is what the team wants, or what CoRE Stack does.

## Trusted

- Vox and Z3, the OCaml compiler and its system. `build.sh` holds the compiler, `native/areas/voxc` and Z3 to checksums, and the library and runtime of the compiler too, and refuses a file of settings there, but not the assembler and linker of the system.
- The array library of Vox, ten files with a checksum each, and `code_of` in `native/zones/maps_spec.ml`: that a character has the number of its byte is tested.
- `build.sh`, `trusted.py` and `marks.py`, which are not checked themselves, and the tools that they call from `/opt/homebrew/bin`, `/usr/bin` and `/bin`, `/opt/homebrew/bin/python3` among them.
