# On which side of a region a town lies, and how compact a watershed is, each in one question

The [rule](../../experiments/coverage/chains/rule_3.md) in Vox: sections 2 and 3, with sections 1, 7 and 8. The steps were proved before, and a caller carried the numbers from one to the next. Here one question takes the stored outlines and gives the final figures.

- **Section 2**: the sums of an outline and its centre are those of [native/zones](../zones/README.md), and the nine sides those of [native/watershed_texts](../watershed_texts/README.md).
- **Section 3**: the centre and the scales are those of [native/shape_chains_2](../shape_chains_2/README.md) and native/zones, and the drawn area is that of [native/overlaps](../overlaps/README.md) with the quicker code of [native/shape_chains](../shape_chains/README.md). The length of an edge is that of [native/recharge](../recharge/README.md), as native/sites, which the rule names, has none in Vox.

```
native/outline_figures/build.sh                     # proves everything, links the program and tests it, about 4 min
python3 -I native/outline_figures/lean/check.py     # the bounds of pi in Lean, with 3 GB of disk for Mathlib, about 2 min
python3 -I native/outline_figures/breaks.py         # deliberate mistakes, two at a time
```

| No. | Section | | Another figure than in the CoRE Stack code |
|---|---|---|---|
| 295, the side of a region on which a town lies | 2 | in full. Inputs: the outlines of the watersheds, the places, `axis` | the centre is that of the whole region without a margin, and each place has a side, also one outside |
| 309, compactness of a watershed | 3 | in full. Inputs: the outline, the stored area or `M`, `area` | lengths are taken with the scales of the ellipsoid at the centre, and not in EPSG:3857, where they are too large ([#411](https://github.com/fplaunchpad/core-stack-backend/issues/411)). The area can be that of the outline |

Sections 4 and 6 of the rule, the wider outline with the named waters and the repaired outline, can come into this folder: each is a kind of question more in [asked_form.ml](asked_form.ml) and [rule_plain.ml](rule_plain.ml).

## Input and output

`native/build/outline_figures/outline_figures IN OUT`. Each line of IN is one question: whole numbers with blanks between them, and `M` for a missing one. OUT has one line for each. Positions are in 10^-15 degree, longitude first. A list has its length in front.

| | |
|---|---|
| question | `2 axis`, the list of the watersheds, each an outline, the list of the places, each `x y` or `M` |
| question | `3 area`, the outline, the stored area in cm² or `M` |
| an outline | a list of parts, each a list of rings, the first the outer one, each a list of corners `x y`. The last corner is joined to the first |

| Answer | |
|---|---|
| `0`, section 2 | for each place its side and a reason; then the centre in 10^-9 degree, or `M M` |
| `0`, section 3 | the compactness in hundredths and a reason; the perimeter in mm; the area that was used, in cm² or `M`; the centre in 10^-9 degree, `kx` and `ky` in mm |
| else | alone: `2` no question, `11` *Argument*, `12` *Size*, `13` *Range*, `14` *Centre* |

A side is 0 centre, 1 north, 2 north east, 3 east, 4 south east, 5 south, 6 south west, 7 west, 8 north west. A reason is 0 known, 4 blank, 5 no answer; beside 4 and 5 stands `M`.

| Argument | | In the CoRE Stack code | We recommend |
|---|---|---|---|
| `axis` | 0 `centre`: a place at the very longitude or latitude of the centre is at the centre. 1 `single`: it is north, east, south or west | 0 | 1 |
| `area` | 0 `stored`: the area that is handed over. 1 `drawn`: that of the outline | 0 | 1 |

**What a caller has to know.**

- The program puts the parts of all watersheds together. Two that overlap count twice in the centre. The CoRE Stack code makes the region 0.005 degree wider first. When it is in several pieces, the code takes the centre of the first piece alone, with its holes filled.
- **Each place has a side, also one outside the region.** The CoRE Stack code names a side only for places inside, in any of the pieces. Which places are inside is entry 296, section 4 of the rule, and a question of its own.
- A region has one watershed at least, else it is refused with *Size*. An outline can be empty. When all are, there is no centre, and each place has `M 5`.
- In section 2 a centre can lie anywhere, also where no position is, and nothing is refused for it. In section 3 it has to be a position, and the outline at most 2 degrees wide and high, else the answer is *Centre*.
- For the compactness the CoRE Stack code takes the first of several lines with one `uid`, and when the stored area is missing or 0 it gives no perimeter either. Here the caller chooses the outline, and the perimeter is given in any case.
- The edges of holes count in the perimeter, and a side that two parts share counts twice.
- With `drawn` the stored area is not used, but one out of its range is refused. A drawn area has no limit; a stored one goes to 10^14 cm².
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
| perimeter and area to compactness | a search by halves with one bound of pi | the number fits with the larger bound, and the next one does not with the smaller |

**For a reader** (`readers.ml` in build.sh). These laws are about the values that the program gives for the line of a question, for lists of any length. The first three rows say when a question is refused, and the others something about one that is not.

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

**What the words mean.** `words.ml`, `older.ml` and `letters.ml` have an equation for each word of the format and of the second statement, 238 in all, and `marks.py` holds each against the text of its definition, sign by sign.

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

The first of these was asked and settled in the rule.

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

**A drawn area can be slow.** When many edges reach over the same latitudes, the time grows with a high power of their number: a zigzag of 1,000 corners, all of whose edges cross the same strip, was stopped after 100 s. The borders of watersheds, which are staircases, are quick.

**Section 2 with one long ring.** On x86_64 Linux, on a machine with other work:

| Corners in the ring | Time |
|---|---|
| 1,000,000 | 6 s |
| 2,000,000 | 15 s |
| 4,000,000 | 40 s |
| 20,000,000 | 559 s |

The time grows faster than the length. The limit of 100,000,000 parts, rings and corners was not reached and is out of practical reach: only the proof speaks of it.

## Tested

- `examples.py`: 712 questions with answers worked out by hand, among them each example of sections 2 and 3 and 7.1 to 7.4, and 4,800 made by chance with the answers of `model.py`. No answer by hand is taken from `model.py`. For each list that repeats, watersheds, parts, holes, corners and places, there is one with many, in which the first, a middle one or the last decides. Places one unit beside the exact centre show where it is. Two outlines are 2 by 2 degrees, with drawn areas of about 4.9 · 10^14 cm². Lists of 60 to 200 parts, holes, watersheds and places and rings of 5,000 corners are asked with a drawn area too, and centres and sides at 180 degrees east. Refusals are asked two at a time.
- [every_change.py](../every_change.py) makes each small change of `model.py`, 1,075. 89 are found by no answer by hand, and of 21 more nothing is known, as they ran longer than ten times the time of `model.py`. 22 are in the two lines with the limits of lengths: `long_lines.py` has the last number of places that is allowed and the first that is not, and the same for the watersheds; nothing reaches the limit of 100,000,000. The others were read, not proved harmless. Most change no answer: they add a place to cut where none is needed, or change digits of pi and of the ellipsoid that no figure shows.
- `effects.py`: each number of 34 questions is changed alone. Each has an effect on an answer but the counts and those that the file names.
- `against_reference.py`: questions of [reference/outline_figures](../../reference/outline_figures), which another author wrote from the words of the rule alone. 5,000 of each kind were asked, with the seeds 11 and 21, and none differs. The build asks 500 of each kind. build.sh has the checksums of the files of that program, and when one is missing its last line says that nothing was compared.
- `runner_test.py` and `long_lines.py`: files, exit codes, bytes, and long lists. Each wait has a limit.
- `breaks.py`: 236 deliberate mistakes. 43 are in the definition alone, 5 in the quicker code, 24 make the second statement weaker, 41 are made in both statements alike, many of them a condition that the rule does not have, such as a cap or a least number; 7 more are made alike in the proofs too, so that nothing but a law for a reader refuses them; 46 are in `model.py`, 6 in `run.ml`, 56 in what build.sh relies on, and 8 in what Lean checks. Each is refused, and the reason is said. The three with another compiler, solver or interpreter need the known ones, so they are not run with `OTHER_VOX`. 4 harmless changes are accepted. One more mistake is not in the list, as the solver gives no answer about it: a compactness k that need not fit, but only nearly.

## Reused

No finished folder was changed. 86 files of others are used as they are, with a checksum for each.
