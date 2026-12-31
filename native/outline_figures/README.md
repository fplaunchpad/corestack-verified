# On which side of a region a town lies, how compact a watershed is, and which waters, forests and places are named, each in one question

The [rule](../../experiments/coverage/chains/rule_3.md) in Vox: sections 2, 3 and 4, with sections 1, 7 and 8. The steps were proved before, and a caller carried the numbers from one to the next. Here one question takes the stored outlines and gives the final figures.

- **Section 2**: the sums of an outline and its centre are those of [native/zones](../zones/README.md), and the nine sides those of [native/watershed_texts](../watershed_texts/README.md).
- **Section 3**: the centre and the scales are those of [native/shape_chains_2](../shape_chains_2/README.md) and native/zones, and the drawn area is that of [native/overlaps](../overlaps/README.md) with the quicker code of [native/shape_chains](../shape_chains/README.md). The length of an edge is that of [native/recharge](../recharge/README.md), as native/sites, which the rule names, has none in Vox.
- **Section 4**: the outline with its margin is new, in [wide_spec.ml](wide_spec.ml), and Lean proves that it is the set of points of the rule. The area of a strip of latitude is that of native/overlaps.

```
native/outline_figures/build.sh                     # proves everything, links the program and tests it, about 8 min, and 25 min on an x86_64 server with other work
python3 -I native/outline_figures/lean/check.py     # the bounds of pi in Lean, with 3 GB of disk for Mathlib, about 2 min
python3 -I native/outline_figures/lean/wide/check.py   # the outline with its margin in Lean, the same disk, about 4 min
python3 -I native/outline_figures/breaks.py         # deliberate mistakes, two at a time
```

| No. | Section | | Another figure than in the CoRE Stack code |
|---|---|---|---|
| 295, the side of a region on which a town lies | 2 | in full. Inputs: the outlines of the watersheds, the places, `axis` | the centre is that of the whole region without a margin, and each place has a side, also one outside |
| 309, compactness of a watershed | 3 | in full. Inputs: the outline, the stored area or `M`, `area` | lengths are taken with the scales of the ellipsoid at the centre, and not in EPSG:3857, where they are too large ([#411](https://github.com/fplaunchpad/core-stack-backend/issues/411)). The area can be that of the outline |
| 296, the waters, forests, lines and places that are named | 4 | in full. Inputs: the outline, the polygons, the lines, the places, `margin`, `round`, `order`, `least`, `top`, `unit` | areas are on the ellipsoid and not in EPSG:3857, where a lake at 13.5 degrees is 6% larger, so another one can reach 1 ha. A lake or a ridge that lies in several pieces of the region is one, with the sum, where the code has one for each piece, each with its own 1 ha and its own place among the five. A region in several pieces keeps its holes. The arcs of the margin have fixed corners. The code names the towns and hills of the tehsil with its margin in the text on one watershed too ([#415](https://github.com/fplaunchpad/core-stack-backend/issues/415)), and here a question names those of its own outline. Without a margin a line along the east or the north side is out, and what lies exactly `margin` away to one of the four sides is in |

Section 6 of the rule, the repaired outline, can come into this folder: it is a kind of question more in [asked_form.ml](asked_form.ml) and [rule_plain.ml](rule_plain.ml).

## Input and output

`native/build/outline_figures/outline_figures IN OUT`. Each line of IN is one question: whole numbers with blanks between them, and `M` for a missing one. OUT has one line for each. Positions are in 10^-15 degree, longitude first. A list has its length in front.

| | |
|---|---|
| question | `2 axis`, the list of the watersheds, each an outline, the list of the places, each `x y` or `M` |
| question | `3 area`, the outline, the stored area in cm² or `M` |
| question | `4 margin round order least top unit`, the outline, the list of the polygons, each an outline, the list of the lines, each a list of parts of corners `x y`, the list of the places, each `x y` or `M` |
| an outline | a list of parts, each a list of rings, the first the outer one, each a list of corners `x y`. The last corner is joined to the first |

| Answer | |
|---|---|
| `0`, section 2 | for each place its side and a reason; then the centre in 10^-9 degree, or `M M` |
| `0`, section 3 | the compactness in hundredths and a reason; the perimeter in mm; the area that was used, in cm² or `M`; the centre in 10^-9 degree, `kx` and `ky` in mm |
| `0`, section 4 | the number of large polygons; `cut`; the number of chosen ones; for each of these its place in the list from 1, its area in cm² and in `unit`; the area of each polygon in cm²; for each line 1 or 0; for each place 1 or 0 and a reason |
| else | alone: `2` no question, `11` *Argument*, `12` *Size*, `13` *Range*, `14` *Centre* |

A side is 0 centre, 1 north, 2 north east, 3 east, 4 south east, 5 south, 6 south west, 7 west, 8 north west. A reason is 0 known, 4 blank, 5 no answer; beside 4 and 5 stands `M`.

| Argument | | In the CoRE Stack code | We recommend |
|---|---|---|---|
| `axis` | 0 `centre`: a place at the very longitude or latitude of the centre is at the centre. 1 `single`: it is north, east, south or west | 0 | 1 |
| `area` | 0 `stored`: the area that is handed over. 1 `drawn`: that of the outline | 0 | 1 |
| `margin` | how far around the outline counts too, 0 to 10^13 units of 10^-15 degree | 5 · 10^12 for the tehsil, 0 for the polygons and lines of a watershed | 0 where the text says "within" |
| `round` | the corners in a quarter of the circle, 1 to 64 | 16 | 16 |
| `order` | 0 `area`: the largest first, and of equal ones the earlier in the list. 1 `list`: in the order of the list | 0 for waters in the report on a watershed, also in what it says about the tehsil. 1 in the report on the tehsil, and for forests in both | 0 |
| `least`, `top`, `unit` | the least area of a large polygon, 1 to 10^17 cm²; how many are chosen, 0 to 1,000,000; the unit of the second area, 1 to 10^9 cm² | 1 ha; 5 in the report on a watershed and all in that on the tehsil, and one forest; a tenth of a hectare, and a whole one for the forest of a watershed | |

**What a caller has to know.**

- The program puts the parts of all watersheds together. Two that overlap count twice in the centre. The CoRE Stack code makes the region 0.005 degree wider first. When it is in several pieces, the code takes the centre of the first piece alone, with its holes filled.
- **Each place has a side, also one outside the region.** The CoRE Stack code names a side only for places inside, in any of the pieces. Which places are inside is entry 296, section 4 of the rule, and a question of its own.
- A region has one watershed at least, else it is refused with *Size*. An outline can be empty. When all are, there is no centre, and each place has `M 5`.
- In section 2 a centre can lie anywhere, also where no position is, and nothing is refused for it. In section 3 it has to be a position, and the outline at most 2 degrees wide and high, else the answer is *Centre*.
- For the compactness the CoRE Stack code takes the first of several lines with one `uid`, and when the stored area is missing or 0 it gives no perimeter either. Here the caller chooses the outline, and the perimeter is given in any case.
- The edges of holes count in the perimeter, and a side that two parts share counts twice.
- With `drawn` the stored area is not used, but one out of its range is refused. A drawn area has no limit; a stored one goes to 10^14 cm².
- **What lies on the border.** An outline has its west and its south side and not the other two. The margin has its whole border: what lies exactly `margin` away to the east, north, west or south is in. In other directions the margin is a shape with 4 · `round` corners at most and ends a little earlier.
- The margin lies around every edge, those of holes too, so a hole becomes smaller or is filled. A polygon that lies in two pieces of the region is one, with the sum.
- A line is in when a piece of it with a length is, so a line that only touches is not. One on the border of the margin is in. A line of one corner is not in.
- `least` is compared with the exact area. A polygon can show 100,000,000 cm² and not be large with a `least` of 100,000,000.
- The lengths of rivers within an outline are entry 294.
- A compactness of 0 is a figure: the area is large for the perimeter.

Example 2.1 of the rule with three of its places, and example 3.1:

```
2 1 2 1 1 4 0 0 10000000000000000 0 10000000000000000 10000000000000000 0 10000000000000000 1 1 4 10000000000000000 0 20000000000000000 0 20000000000000000 10000000000000000 10000000000000000 10000000000000000 3 12000000000000000 7000000000000000 10000000000000000 9000000000000000 M
0 2 0 1 0 M 4 10000000000 5000000000
3 1 1 1 4 78000000000000000 13495000000000000 78010000000000000 13495000000000000 78010000000000000 13505000000000000 78000000000000000 13505000000000000 M
0 113 0 4377966 11977709245 78005000000 13500000000 108263475 110634813
```

The program prints `done` and ends with 0, also when questions are refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, the stack is full or anything else fails. OUT is opened when all answers are there.

## Proved

**The program** (`contract` in [build.sh](build.sh)). For every input it gives the text of the definition, and that is right by a second statement, from the numbers of the question to its figures. Two right answers are equal (`no_other`, `no_other_for_it`). The code of the proof ends and raises nothing, as long as there is memory and stack.

| Hand-over | Definition | Second statement |
|---|---|---|
| watersheds to a region | the parts are joined to one outline | nothing is joined: the sums of each watershed are added up |
| outline to centre | the sums of native/zones | the sums over the sides, written as in native/shape_chains |
| centre to side | the exact centre, not divided, and the questions of native/watershed_texts in their order | a side has north in its name exactly when the place is north of the centre, and so for each of the four directions |
| outline to scales | the code of native/zones | the numbers nearest to the two formulas. Both take the cosine and the formulas of `real_spec.ml` |
| edges to a perimeter | ring by ring, from corner to corner | each corner is paired with the one that follows it. Both take the length of one edge from native/recharge |
| area to figure | the sum of native/overlaps, rounded | the number nearest to that sum |
| outline to the outline with a margin | [wide_spec.ml](wide_spec.ml): for each edge the smallest convex shape around the margin at its two ends | none in Vox: Lean proves that a place, a line and an area are judged by the points of the rule |
| areas to the chosen polygons | the large ones are put in order, and the first `top` are taken | nothing is put in order: a polygon has the number j when it is large and j - 1 large ones are in front of it |
| perimeter and area to compactness | a search by halves with one bound of pi | the number fits with the larger bound, and the next one does not with the smaller |

**For a reader** (`readers.ml` in build.sh). These laws are about the values that the program gives for the line of a question, for lists of any length. The first three rows, and `features_are_given_when`, say when a question is refused, and the others something about one that is not.

| Law | |
|---|---|
| `sides_are_given_when`, `compactness_is_given_when` | a question is answered exactly when the limits named there hold, in both directions: the choice, the numbers of watersheds and places, the 100,000,000 parts, rings and corners, the range of each corner and place, the stored area, and that the outline has scales. In section 3 the words for these are those of other folders, which build.sh holds by their checksums |
| `watersheds_counted`, `places_counted`, `things_counted`, `region_is_far_when` | the four words of this folder in the limits of section 2, by the same words of the other folders: how many there are in a list, and for each watershed its parts, rings and corners and whether a corner is out of range |
| `far_place`, `a_far_place_is_seen` | a place is out of range by its two numbers alone. With these six section 2 has no other limit than those that are named |
| `side_of_a_place` | the side of place i by comparisons, for each of the nine, and both choices of `axis` |
| `side_of_a_rectangle` | the same for a region that is one rectangle, with nothing but its four sides: a place is east when twice its longitude is above the sum of west and east |
| `farther_is_farther` | of two places the one that is as far to the east, or farther, is east when the other is, and so for each direction |
| `blank_has_no_side`, `middle_behind_the_places` | what is given for `M`, and the centre, to the nearest 10^-9 degree, a half up |
| `each_place_alone` | the two values of a place do not depend on the other places, on their number or on their order |
| `what_axis_changes` | `centre` and `single` differ only where `centre` gives 0 and `single` 1, 3, 5 or 7 |
| `parts_shared_out` | how the parts are shared out among the watersheds, and their order, changes nothing in the whole answer, also not in a refusal |
| `what_is_compact` | the compactness, its reason and the perimeter by comparisons |
| `area_that_is_drawn` | with `drawn` the area is the number nearest to the sum of native/overlaps for the whole outline as it was asked, a half up |
| `area_without_a_sum` | with a sum below 0 or without a number above 0 below the line, the area would be 0. The proofs of native/overlaps exclude such a sum |
| `centre_and_scales` | the centre is that of the whole outline, to the nearest 10^-9 degree, and `kx` and `ky` are the numbers nearest to the formulas at its latitude |
| `length_of_an_edge` | the nearest whole thousandth of a mm to the root, said without a root |
| `larger_area_is_no_less_round` | a larger stored area never has a larger compactness |
| `drawn_asks_for_no_stored`, `drawn_as_the_stored_one` | with `drawn` the stored area changes nothing. With the drawn area as the stored one, `stored` has the same answer |
| `root_is`, `written_is_read`, `read_is_written` | the root in the second statement is the largest whole number whose square is not above the number. A question is read from a line exactly when the line is the one that is written for it |
| `met_towns`, `met_basins`, `met_round`, `met_shared` | there are questions that are not refused for each `axis`, each number of watersheds and of places that the rule allows, and for each `area` and each stored area; and a compactness for each perimeter and area |

Of section 4, where `Wide_spec.region_of` is the whole outline with its margin:

| Law | |
|---|---|
| `words_of_a_named_question` | which number of the line is which argument, and what stands behind them. The other laws speak of the arguments by name, so without this one `least` and `unit` could change places in the format and in its reader |
| `features_are_given_when` | a question is answered exactly when the six arguments, the lengths of the three lists, the 100,000,000 parts, rings and corners and the range of each corner and place are as named there. A corner of the outline has to be in range by the margin on each side |
| `which_refusal` | which refusal is given, and that it is given alone: 11 when an argument is outside its range, else 12 when there is too much of something, else 13 when something is out of range, and a 0 at the front exactly when none of these holds |
| `ridges_counted`, `things_of_a_part`, `outline_near_the_border`, `ridge_is_far_when` | the words for these limits, down to comparisons of numbers. Those for the polygons and the places are the ones of section 2 |
| `area_in_the_wide_outline`, `area_of_each_polygon` | the area of polygon i is the number nearest to the one that wide_spec.ml finds for the whole polygon in the whole outline with its margin, a half up |
| `each_named_one` | the number j of the chosen ones is a polygon of `least` or more, with j - 1 such ones in front of it, and its two areas are the nearest numbers to the exact one |
| `none_is_skipped` | a polygon of `least` or more with r - 1 such ones in front of it is chosen as number r when r is at most `top`, wherever it stands in a list of any length |
| `ground_in_full`, `large_ones_counted`, `those_in_front`, `equal_ones_behind`, `found_by_number`, `value_by_number` | the words that these laws and the next one name, each taken apart for a list with one thing more: the exact area, what is large, what is in front with each `order`, which equal ones are behind, and what the number of a thing is. So no cap and no polygon that is skipped can hide in a word |
| `the_numbers_in_front` | the number of large ones, how many are chosen, and `cut` |
| `each_ridge`, `each_place` | 1 when it is in the outline with its margin, by `line_in` and `place_in` of wide_spec.ml, else 0. `M` is blank |
| `each_polygon_alone` | the area of a polygon does not depend on the other polygons, on its place in the list or on what else is asked. For a line and a place this follows from `each_ridge` and `each_place` |
| `a_polygon_more` | one polygon more, at any place of the list, adds itself to the number of large ones when it is large |
| `nothing_behind` | how many values an answer has: 4, three for each chosen one, one for each polygon and each line, and two for each place |
| `lean_may_be_used` | what the results of Lean below take for granted holds for each question that is not refused: `round` is above 0, and no corner of a polygon is beyond 6000 hundredths of a degree of 10^13 units |
| `round_without_a_margin` | without a margin `round` changes nothing |

**The margin, in Lean** ([lean/wide/Asked.lean](lean/wide/Asked.lean)), over the real numbers and for the text of wide_spec.ml: a place is in exactly when it is one of the points of the rule (`place_right`); a line exactly when a piece of one of its edges with a length above 0 is (`line_right`); the area is that of the points that are in both (`area_right`), where each strip of 0.01 degree has the ground of native/overlaps. A larger margin takes no point away and makes no area smaller, and no area is above that of the whole polygon (`larger_margin`, `larger_margin_area`). What is the whole margin away to one of the four sides is in (`whole_margin`). Without a margin the points are those of the outline, and the area is the one of native/overlaps (`no_margin`, `no_margin_area`). The theorems ask for `round` above 0, units above 0 and latitudes up to 60 degrees; the law `lean_may_be_used` has this for each question that is not refused. build.sh does not run Lean: it holds the checksums of the files for which `lean/wide/check.py` has passed.

The next laws are about words of the second statement and not about an answer. They reach it through `side_of_a_place`, which has the three totals of the region, and through `what_is_compact`, which has the length of the outline.

| Law | |
|---|---|
| `one_ring_counts_in_full` | the totals of a region that is one ring are those of the whole ring, however many corners it has. A region without a watershed, a part or a ring has none |
| `a_part_more`, `a_hole_more` | a part, at any place in any watershed, adds its own totals to those of the region. A hole, in any part, takes its own away |
| `one_ring_has_its_length` | the length of a part of one ring is that of the whole ring |
| `length_of_a_part_more`, `length_of_a_hole_more` | the length grows by the edges of the rings that come |
| `length_of_a_corner_more` | between a and b a corner c takes the edge a to b away and adds a to c and c to b. A corner that is given twice adds nothing |
| `nothing_has_no_length`, `length_not_below_0` | no part, no ring, an empty ring and a ring of one corner have the length 0, and no outline has one below 0, as `Asked.round_right` of lean/ takes for granted |
| `longer_way_is_no_rounder` | a longer length with the same area never has a smaller compactness |

**Pi.** The compactness never stays open. `round_laws.ml` proves in Vox that no perimeter which an outline can have lies between the two bounds of pi with 85 places, for every area from 1 on. The proof uses the size of the perimeter only, at most 4 · 10^19 thousandths of a mm, so it holds for a drawn area of any size. [lean/Asked.lean](lean/Asked.lean) says over the real numbers what [pi_spec.ml](pi_spec.ml) means, and Lean proves it: pi lies between the two bounds, and the number is the largest that the rule allows with the true pi. It is also the perimeter over that of the circle with the same area, in hundredths and rounded. `word_of_lean` in readers.ml joins the two. build.sh does not run Lean: it holds the checksums of the files for which `lean/check.py` has passed.

**What the words mean.** `words.ml`, `older.ml` and `letters.ml` have an equation for each word of the format and of the second statement, 352 in all, and `marks.py` holds each against the text of its definition, sign by sign.

## Kinds of holes

| Kind of hole | What is done | What is left |
|---|---|---|
| the definition is wrong | the second statement refuses it | both wrong alike |
| both are wrong alike | the equations of `words.ml`; the laws for a reader; answers by hand; a second program by another author | the rule is wrong, or all of us read it alike |
| the reader is wrong | the format is proved in both directions | a file that says something else than its author meant |
| a step on trust | `trusted.py`, and warning 228 as an error | what `trusted.py` allows for native/zones and native/outline; the array library of Vox and its real numbers |
| the compiler, the solver or Lean is wrong | their checksums | a fault in them |
| `run.ml` | `runner_test.py` | it is not proved: reading and writing files is tested only |

**Not said**

- That the drawn area is the area of the points in the outline. Both statements share the sum of native/overlaps, and the proofs about that sum are there, in Lean. `area_that_is_drawn` says which sum it is, and that nothing of the outline is left out before it. For a sum below 0 or without a denominator, which the proofs there exclude, `area_without_a_sum` says only that the area would be 0. build.sh holds the checksum of the definition of that sum, and does not know whether `lean/` of native/overlaps has passed for this text. So the contract here says neither that the areas of parts that lie apart add up, nor that a hole takes its area away. Answers by hand have both, also for a hole in a later part.
- For section 4 the geometry is proved in Lean and the rest in Vox. The two meet in the text of wide_spec.ml: Lean has the translation of [lean/wide/translate.py](lean/wide/translate.py), which is read and not proved. It writes names of its own, such as `decide` for a comparison and `Int` for the numbers. A definition or a type of wide_spec.ml with such a name would mean one thing in Vox and take the place of the translator's word in Lean. So translate.py has a list of these names, stops when the text of Vox has one of them, and stops when it has written a name that is neither in the text nor on the list. `check.py` lets no file of the proofs define one. It also stops when the compiler has written an expression so deep that the translator would lose what stands behind it.
- That the statements in Asked.lean mean what they seem to mean. A notation, or a new `Asked.Shapes.val`, could give their words another meaning. So a program that knows no file of the proofs has Lean print what it has read, with each name in full and without a notation, and `check.py` compares this with a text that is kept: [lean/Asked.txt](lean/Asked.txt) and [lean/wide/Asked.txt](lean/wide/Asked.txt). Whoever doubts Asked.lean can read these. They leave out some types and arguments, and `check.py` has the checksum of the text with all of them.
- That the scales have to do with the true cosine and with pi. native/zones has that.
- That the centre is the middle of the area in the sense of geometry. `side_of_a_rectangle` says it for a rectangle, and answers by hand for regions of many.
- What a part or a hole more does to the compactness. It moves the centre and with it the scales, so the laws are about the totals and about the perimeter with given scales.
- Anything about time and memory.
- That the rule is right, or that an outline or a position is what it was on the ground.

## Readings

- *A region without a watershed* is *Size*, and a watershed with an empty outline is taken.
- *A word that is no number*, and not `M`, makes the line no question (2), also in the place of `axis` and `area`. Another number there is *Argument*.
- *A centre beyond the ranges* is asked of the rounded centre in section 3. So is the latitude of the scales. The sides of section 2 are those of the exact centre.
- *An area of 0* is no answer, also when a drawn one is 0 only after its rounding. Then the rest of the answer is given.

- *A ring of one corner* has an edge from there to there, so in section 4 the margin lies around it.
- *Range* of the outline in section 4 is asked of each corner with the margin added and taken away.
- *A line* counts in the 100,000,000 by its parts and corners, and not itself. The pieces of the margin do not count.

The first of these was asked and settled in the rule, and so were `cut` with `top` 0 and the pieces of the margin.

## Large inputs

On an arm64 Mac with 24 GB, one question in a file:

| | Time | Memory |
|---|---|---|
| 1,000,000 places | 3 s | 0.5 GB |
| 1,000,000 watersheds, all but one without a part | 0.5 s | 0.2 GB |
| 100,000 watersheds with a square each | 1 s | 0.2 GB |
| a region with a ring of 1,000,000 corners | 2 s | 0.4 GB |
| the compactness with 400,000 edges, the area stored | 25 s | 0.2 GB |
| the compactness with the area drawn: a staircase of 8,000 corners | 0.5 s | 17 MB |
| the same with a ragged outline of 1,000 corners | 4 s | 48 MB |
| 100,000 polygons, all of them chosen and put in order | 13 s | 0.2 GB |
| 1,000,000 lines | 8 s | 1 GB |
| 1,000,000 places, with a margin around four edges | 72 s | 0.5 GB |
| one polygon beside a ring of 1,000, 4,000 and 16,000 corners, with a margin | 0.1 s, 1.3 s and 42 s | 15 to 170 MB |
| the 2,676 waters of Chintamani in its 125 parts, `margin` 0 | 1.3 s | |
| the same with 5 · 10^12 and `round` 16 | 13 s | |
| these and 1,500 roads of the district with 67,000 corners, and 2,676 places | 48 s | 0.14 GB |
| 60 lines of 1,500 corners each, made by chance, and 150 places, the same margin | 46 s | |
| 1,500 such lines and 2,676 places | 23 min | |

**A drawn area can be slow.** When many edges reach over the same latitudes, the time grows with a high power of their number: a zigzag of 1,000 corners, all of whose edges cross the same strip, was stopped after 100 s. The borders of watersheds, which are staircases, are quick.

**A margin costs more** when very many of its pieces lie near one polygon: the time grows a little faster than with the square of their number. A polygon beside a ring of 100,000 corners was stopped after some minutes.

**A long line costs more** with a margin. Each edge of a line is compared with the box around each edge of the outline, until a piece of it is found inside. Chintamani has 57,000 edges, and that is about 0.6 ms for each edge of a line that is not in. So the time grows with the number of corners of the lines and not with the number of lines. A place is compared once, and 2,676 places take less than 1 s.

**Section 2 with one long ring.** On x86_64 Linux, on a machine with other work:

| Corners in the ring | Time |
|---|---|
| 1,000,000 | 6 s |
| 2,000,000 | 15 s |
| 4,000,000 | 40 s |
| 20,000,000 | 559 s |

The time grows faster than the length. The limit of 100,000,000 parts, rings and corners was not reached and is out of practical reach: only the proof speaks of it.

## Tested

- `examples.py`: 1,668 questions with answers worked out by hand, among them each example of sections 2, 3 and 4 and 7.1 to 7.7, and 4,800 made by chance with the answers of `model.py`. No answer by hand is taken from `model.py`. For each list that repeats, watersheds, parts, holes, corners and places, there is one with many, in which the first, a middle one or the last decides. Places one unit beside the exact centre show where it is. Two outlines are 2 by 2 degrees, with drawn areas of about 4.9 · 10^14 cm². Lists of 60 to 200 parts, holes, watersheds and places and rings of 5,000 corners are asked with a drawn area too, and centres and sides at 180 degrees east. For section 4 there are lists of 101 polygons, 60 lines and 400 places, outlines, polygons and lines of 101 parts or holes, a margin around each of 101 parts and in each of 101 holes, and places and lines at the very border of the margin and one unit beyond, for four values of `round`. Places and lines are asked at edges that go neither along a parallel nor along a meridian, and lines that end just before the outline. Refusals are asked two at a time.
- [every_change.py](../every_change.py) makes each small change of `model.py`, 1,594. 137 are found by no answer by hand, and of 11 more nothing is known, as they needed more than ten times the time of `model.py`, or 2 GB. 40 of the 137 are in the three lines with the limits of lengths: `long_lines.py` has the last number of places that is allowed and the first that is not, and the same for the watersheds; nothing reaches the limit of 100,000,000. The others were read, not proved harmless. Most change no answer: they add a place to cut where none is needed, compare with a box that is too large, keep a corner in the middle of a straight side, or change digits of pi and of the ellipsoid that no figure shows.
- `effects.py`: each number of 40 questions is changed alone. Each has an effect on an answer but the counts and those that the file names.
- `against_reference.py`: questions of [reference/outline_figures](../../reference/outline_figures), which another author wrote from the words of the rule alone. 5,000 of each kind were asked, with the seeds 11 and 21, and none differs. For section 4 the questions are those of [reference/named_features](../../reference/named_features), by yet another program: 5,000 with each of the seeds 31 and 47, no question in common, and none differs. None of them is refused with *Size*. The build asks 500 of each kind. build.sh has the checksums of the files of these programs, and when one is missing its last line says that nothing was compared.
- `runner_test.py` and `long_lines.py`: files, exit codes, bytes, and long lists. Each wait has a limit.
- `breaks.py`: 427 deliberate mistakes. 82 are in the definition alone, 6 in the quicker code, 37 make the second statement weaker, 80 are made in both statements alike, many of them a condition that the rule does not have, such as a cap or a least number; 8 more are made alike in the proofs too, so that nothing but a law for a reader refuses them; 10 are made in both statements inside a word that the laws of section 4 name; 80 are in `model.py`, 6 in `run.ml`, 75 in what build.sh relies on, and 43 in what Lean checks. Each is refused, and the reason is said.
- **A proof that fails is not enough**, as a step may only lack a hint. So `breaks.py` makes the statements of the contract into a program, that the answer is right by the second statement and all laws of section 4 for a reader, and asks it for the questions that are worked out by hand, short ones first. A mistake in the definition counts only when a statement is false for one of them. One in the second statement counts only when it lets a second answer pass, and one in the quicker code only when an answer by hand finds it. Without a mistake all statements hold for all 1,585 of these questions with at most 40,000 characters, and at the limits. That a second answer passes was looked for with changes of one or two values, and of a whole polygon that is named, for the questions of at most 2,000 characters. The limits of 1,000,000 and 100,000,000 are asked with lists whose outlines are one and the same in memory, and there only the first value of the answer is compared. A search for the compactness that begins with half the first step goes wrong from 2^56 on. That takes a length of 2.55 · 10^13 m around a stored area of 1 cm², so an outline at the equator with 81,400,000 corners or more, which the limits allow. It is asked with the length of one with 82,320,000 corners, worked out from that of its parts, which are all alike. For the mistakes made alike in sections 2 and 3 the test is that an equation in `words.ml` fails and an answer by hand finds them, and for the 8 that a law for a reader fails. The mistakes in wide_spec.ml are asked twice: no law of Vox refuses them, as both statements use its words, but Lean does, and an answer by hand finds each.
- Also in `breaks.py`: the three with another compiler, solver or interpreter need the known ones, so they are not run with `OTHER_VOX`. 6 harmless changes are accepted. Vox refuses three more changes that change no answer, and they are not counted as mistakes. For these all statements and all answers by hand hold:
  - *A bound of pi that is 1 too low in its last digit.* An answer could change only if the square of a perimeter over a whole number lay between the lower bounds and the upper ones. The simplest fraction there has a numerator above 2.5 · 10^43, and the square of a perimeter is at most 1.6 · 10^39.
  - *The quicker area of the outline taken twice.* Twice the same parts cover the same points. The code has to be equal to the definition for every outline, and this proof fails.
  - *A blank value for an outline without a centre.* Such a question is refused before.
- For one mistake, an edge of 1 km at most, the solver gives no answer about a law for a reader; an equation and an answer by hand refuse it. One more mistake is not in the list, as the solver gives no answer about it: a compactness k that need not fit, but only nearly.

## Reused

No finished folder was changed. 86 files of others are used as they are, with a checksum for each.
