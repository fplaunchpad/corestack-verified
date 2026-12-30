# The valid polygons of an outline

The [rule](../../experiments/coverage/chains/rule_3.md) in Vox: section 6, with sections 1 and 8. An outline that crosses itself, or that has parts and holes one over the other, is given out as parts, each an outer ring with its holes, in which no two edges cross and no ring passes a corner twice. A corner can be where two sides cross, so each is a pair of fractions.

**A gap to know of first: reason 3.** How the parts are found is not proved. What is found is checked, and it is proved that what passes is right. An outline for which the check does not pass is left without polygons: it has an area, and it gets reason 3. **No such case is known**, in 59,942 made-up outlines with edges, of three generators by two authors, among them many with holes and squares that touch, but it is not proved that there is none. The build asks 1,440 outlines with corners at which four and more edges meet, holes that touch and all three `fill`, and none has reason 3.

```
native/repaired_outlines/build.sh                        # proves everything, links the program and tests it, about 7 min
python3 -I native/repaired_outlines/lean/check.py        # one list of edges only, in Lean, about 1 min
python3 -I native/repaired_outlines/breaks.py            # deliberate mistakes, two at a time; run both of the above first
python3 -I native/every_change.py repaired_outlines      # small changes of model.py that no answer by hand finds
```

| No. | Section | |
|---|---|---|
| 335, repair of outlines that are not valid | 6 | the parts with their rings, and which outlines remain. Inputs: the outlines, each there or `M`, and `fill` |

**What the answer is.** S is the set of points in the outline by section 2 of [the rule of the shapes](../../experiments/coverage/shapes/rule_1.md), for one of its three ways. The rule has nine conditions. The first four are on the edges between S and the rest, and each is proved for every outline, each `fill` and each point of the plane whose coordinates are fractions:

1. The edges that count for a point and go north, less those that go south, are 1 when it is in S and 0 when it is not.
2. At each corner as many edges begin as end.
3. Two edges have no point in common but an end of both, and no edge has length 0.
4. Where exactly one edge ends and one begins, they are not in one line.

**No other list of edges meets the four conditions.** That is proved in Lean, about the same words: see [One list only](#one-list-only).

The other five are on the parts. They are proved for every reply of the program, about the numbers that stand in it, for each outline with reason 0:

5. The edges of all rings of all parts are the edges of conditions 1 to 4, each once. So what Lean proves of the edges holds for the polygons that are given out.
6. No ring passes a corner twice.
7. An outer ring goes round each point once or not at all, a hole -1 times or not at all.
8. A point that a hole goes round is one that the outer ring of its part goes round, and no other hole of this part. No point is in two parts.
9. The rings of a part can be put in an order in which each has at most one corner in common with all those before it.

So a point is in S exactly when it is in one of the parts (`the_parts_are_the_outline`).

**Two things about the polygons are not proved.** That *the inside of each part hangs together* follows from condition 9 by an argument on paper: the inside of an outer ring that passes no corner twice is in one piece, and each hole, taken away in that order, touches what is there already in one corner at most, and it takes two to cut a piece in two. And that *no other parts meet the conditions*: for 907,423 small shapes, with those counted that are others turned or mirrored, all possible answers were searched, and each shape has exactly one. There is an argument on paper that it is always so, which nobody has reviewed.

The rule asks for the first condition only at points on no line and on no edge. Here it holds at the others too, because places section 2 says for these as well whether an edge counts: an edge has its southern end and not its northern one, and a point on it is not to its west. So nothing is left open for a point on a line. In which set such points are makes no difference to an area.

## Input and output

`native/build/repaired_outlines/repaired_outlines IN OUT`. Each line of IN is one question: whole numbers with blanks between them, and `M` for a missing one. OUT has one line for each. Positions are in 10^-15 degree, longitude first. A list has its length in front.

| | |
|---|---|
| question | `6 fill`, the list of the outlines, each an outline or `M` |
| an outline | a list of parts, each a list of rings, the first the outer one, each a list of corners `x y`. The last corner is joined to the first |

| Answer | |
|---|---|
| `0` | for each outline its reason, how many parts it has, and the parts |
| a part | how many rings it has, and the rings: the outer one, then the holes |
| a ring | how many corners it has, and the corners, each once. The last is joined to the first |
| a corner | the longitude and the latitude, each as a number above and a number below the line |
| else | alone: `2` no question, `11` *Argument*, `12` *Size*, `13` *Range* |

A reason is 0 for an outline that remains, 1 for `M`, 2 for one that has no edge and so no area, 3 for one with an area whose parts were not found. With 1, 2 and 3 the number of parts is 0.

| Argument | | In the CoRE Stack code | We recommend |
|---|---|---|---|
| `fill` | 0 `odd`, 1 `round`, 2 `side` | 2 where it uses `buffer(0)`. Four files use `make_valid`, which is none of the three | 0 |

**What a caller has to know.**

- An outer ring runs against the clock and a hole with it, so S lies to the left of each edge. A ring begins with its corner of lowest latitude, and among those of the lowest longitude. The holes of a part, and the parts by their outer rings, are in the order of their first edges: by the latitude and the longitude of the first corner, and then of the second.
- **Beside a library of shapes.** For 25,083 of these outlines, with 75,602 parts, shapely was given what this program gives, moved and scaled to whole numbers without loss. It calls each part valid, and the parts of an outline together too. 822 more had numbers too large for this. That was tested and not proved.
- Each fraction is in lowest terms, with a number above 0 below the line. A whole number has 1 there.
- Who stores the corners as 64-bit numbers moves those that are no such numbers. Two edges that nearly touch can then cross, and a part that is right with fractions can be one that a library calls not valid.
- `side` can lose land: of a figure of eight it keeps one half.
- **Beside the code.** The code repairs only an outline that is not valid. It leaves a valid one with its corners in the middle of a side, and here these go. `buffer(0)` has the points of `side`, but not always: of 25,835 made-up outlines that are not valid 5 had another area, and of 4 of these the library kept nothing. They have an outer ring without a size and a hole that runs the other way, or parts that lie on one another.
- An outline with reason 0 or 3 has a point inside that is on none of its sides (`point_inside`, in Lean). All points near it are inside too, as only a side parts the points that are in from the rest, so reason 0 or 3 means that there is area. That last step is by reading. An outline with reason 2 has none (`without_edges_nothing_is_inside`).
- A single ring of 10,000,000 corners is within the limits of the rule, and the program does not answer it with a stack of 1 GB: it ends with 3, as the stack is full. One corner 3,000,000 times is answered. No question is refused for this.
- One outline out of the range refuses the whole question.

Example 6.2 of the rule, a figure of eight with `side`, and a question with `M` and a line:

```
6 2 1 1 1 4 0 0 1 2 1 0 0 1
0 0 1 1 3 1 1 0 1 1 1 2 1 1 3 2 3
6 0 2 M 1 1 2 0 0 2 2
0 1 0 2 0
```

The program prints `done` and ends with 0, also when questions are refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, the stack is full or anything else fails. OUT is opened when all answers are there.

## Proved

**The program** (`contract` in [build.sh](build.sh)). For every input it gives the text of the definition, and that is right by a second statement. Two right answers are equal (`no_other`, `no_other_for_it`). The code of the proof ends and raises nothing, as long as there is memory and stack. A question is read from a line exactly when the line is the one that is written for it (`written_is_read`, `read_is_written`).

The second statement says by places where each number of the answer stands, and what is refused. **It takes the parts themselves from the definition**, by the name `parts_given`. So what the parts are is said by the laws below and not by the second statement.

**The parts, for a reader** (`readers.ml` and `whole.ml` in build.sh). The words of these laws are in [part_plain.ml](part_plain.ml) and [round_spec.ml](round_spec.ml). Each law speaks of the numbers that stand in a right reply, at the places that the format gives them, and not of how they were found.

| Law | |
|---|---|
| `edges_of_the_rings` | condition 5: an edge is in the rings of the reply as often as in the list of edges, and that is once or not at all |
| `no_corner_twice` | condition 6 |
| `round_once_or_not` | condition 7 |
| `in_one_hole_only`, `in_one_part_only` | condition 8 |
| `one_place_each`, `one_corner_in_common` | condition 9: each ring has a place of its own in an order, and two corners that a ring has in common with rings before it are one corner |
| `the_parts_are_the_outline` | a point is in the outline when it is in one of the parts, and only then |
| `there_is_a_part`, `nothing_is_empty`, `no_ring_is_empty` | with reason 0 there is a part, each part has an outer ring, and each ring an edge |
| `lowest_corner_first`, `holes_in_order`, `parts_in_order` | where a ring begins, and the order |
| `reason_of_an_outline` | 1 for `M`, 2 without an edge, 0 or 3 else, and 3 exactly when the check does not pass |
| `parts_are_there`, `no_other_parts`, `values_of_a_corner` | where the counts and the 4 numbers of each corner stand |

**The edges, for a reader.** The words of these laws are in [edge_plain.ml](edge_plain.ml). They speak of the numbers of the corners alone, not of the way in which the edges are found.

| Law | |
|---|---|
| `once_round_each_point_inside` | condition 1 |
| `as_many_begin_as_end` | condition 2, at each point, whether it is a corner or not |
| `two_meet_at_ends_only`, `each_has_a_length` | condition 3, for each two edges of the list |
| `no_corner_is_straight` | condition 4 |
| `in_lowest_terms_and_in_order` | how the corners are written, and the order |
| `another_goes_on` | where an edge ends another one begins |
| `without_edges_nothing_is_inside` | with no edge there is no point inside, so an outline with reason 2 has no area |
| `no_number_divides_both`, `neighbours_in_order` | the same without the words of the second statement: no whole number above 1 divides both numbers of a fraction, and each edge is not after the next one, by products of whole numbers |
| `nothing_is_lost`, `three_ways` | the shape that these laws speak of has every part, ring and corner of the outline in the question, in their order; and which number of `fill` is which way |
| `each_corner_begins_an_edge` | a ring has as many edges as corners |
| `parts_with_odd`, `parts_with_round`, `parts_with_side`, `one_ring_with_round` | with `odd` and `round` a point is in the outline when it is in one of its parts alone; with `side` it is in when the first part alone has it and the others together too, and out when neither has it; with `round` a ring without holes has all that it goes round, however often |
| `refused_when`, `which_is_off` | 11, 12 and 13 exactly when: 12 by a count of outlines, parts, rings and corners, and 13 by a corner out of the range, which is given with its place |
| `each_outline_alone` | the values of an outline do not depend on the others, on their number or on their order |
| `no_question_gets_2`, `refused_by_its_number_alone` | a line that is no question gets 2 and nothing else, and a refused question 11, 12 or 13 and nothing else |
| `numbered_from_1`, `one_behind_the_other`, `nothing_behind_the_last` | the outlines stand in their order, the first behind the 0, each with 2 values and those of its parts, and nothing stands behind the last |
| `a_line` | the words of a line, for a question with an outline of one part, one ring and two corners, and an `M` |
| `corner_by_corner`, `ring_by_ring`, `part_by_part` | the x of the shape is the longitude and the y the latitude, and the first ring of a part is its first |
| `which_ways`, `how_large`, `how_far` | the limits as numbers: 0, 1 and 2; 1,000,000 and 100,000,000; 180 and 60 degrees |
| `hole_with_odd`, `hole_with_round`, `hole_with_side` | what a hole does in each way, and which direction a ring without an area has |
| `met_questions`, `met_inside`, `met_edges`, `met_corner`, `met_neighbours`, `met_off` | what the laws ask for exists, for each `fill`: a question that is not refused, with each number of outlines that the rule allows; an outline with a point inside; two edges that meet; a point at which exactly one edge ends and one begins, as condition 4 has it; two neighbours; and a question with the answer 13 |

**How the parts are found.** Around each corner the edges are sorted by their direction. An edge that comes in is followed by the one that goes out next to it, with points of S between the two, and where a corner is met again the loop since then is a ring of its own ([part_walk.ml](part_walk.ml)). **Nothing is proved of this walk but that it ends.** [part_spec.ml](part_spec.ml) puts the check together, and the laws are about what passes it:

| | |
|---|---|
| [row_check.ml](row_check.ml), [sweep_check.ml](sweep_check.ml), [part_check.ml](part_check.ml) | a line goes through each row from the east to the west and keeps the rings around the point it has come to: conditions 7 and 8 |
| [ring_check.ml](ring_check.ml), [touch_check.ml](touch_check.ml), [touch_laws.ml](touch_laws.ml) | the rings are closed; the corners of a part are sorted, once with the ring and once those that come twice: conditions 6 and 9 |
| [part_laws.ml](part_laws.ml), [once_laws.ml](once_laws.ml), [given_laws.ml](given_laws.ml) | the edges are compared with the list of all edges: condition 5; and what passes, said of the corners that are given |
| [sum_laws.ml](sum_laws.ml), [first_laws.ml](first_laws.ml), [reply_laws.ml](reply_laws.ml) | the points of all parts together, the order, and all of it about the numbers of a reply |

**How the edges are found.** The outline is cut at each height at which a side begins, ends or crosses another ([border_spec.ml](border_spec.ml)). Between two of them no side crosses another, and the places where S begins or ends are walls. At a height the walls from below and from above meet: a wall goes on, or it ends or begins, with level edges between. All that is said of the edges is said by counts at one point ([count_laws.ml](count_laws.ml)): the turns, the ends less the beginnings, the edges that have the point, those that end there, and those of one direction. The laws about the shape and the refusals are in [kept_laws.ml](kept_laws.ml), [refused_laws.ml](refused_laws.ml) and [written_laws.ml](written_laws.ml), and [square_laws.ml](square_laws.ml) works out the edges of one square for `met_corner`. Each count is added up from height to height ([border_laws.ml](border_laws.ml)), and [arrow_laws.ml](arrow_laws.ml) shows that it is the count of the edges with their fractions.

## One list only

Two provers share the work, and each says a part:

| | Prover | |
|---|---|---|
| the rings that the program gives have the edges `repaired`, each once, and these meet the four conditions, in lowest terms and in order | Vox | the laws above |
| two lists of edges that meet the four conditions for one outline and one `fill` have the same edges | Lean | `one_set` |
| if both are in lowest terms and in order too, they are one list | Lean | `one_list` |
| when such a list has an edge, the outline has a point inside that is on none of its sides | Lean | `point_inside` |

**No single proof covers the step from "the edges of the rings meet the four conditions" to "these are the only edges".** Who takes it relies on what joins the two:

- [translate.py](lean/translate.py) writes the words of the conditions in Lean, from the syntax tree of the compiler: those of [edge_plain.ml](edge_plain.ml), the set S among them, and all on which they rest in four other files. It stops at what it does not know. That a definition and its translation mean the same is not proved.
- The outer form of the conditions, "for each point and each two edges", stands by hand in [Asked.lean](lean/Asked.lean), beside five laws of [edge_laws.ml](edge_laws.ml). `check.py` has a checksum of what those laws say, and stops when it is another one. That the two forms say the same is for a reader to see: `translate.py` carries over the words of the conditions only, and not the statements of the laws.

Lean asks less of a list than Vox proves: condition 1 only at the points on no edge of the outline and on no edge of the list, as the rule does. So the result holds for the rule as it stands.

**The conditions can be met, and none can be left out.** Lean has a square with a hole for each `fill`, a figure of eight with `odd`, a square and an outline with nothing in it, each with its edges. For each condition there is a list that meets all the others and is not the answer:

| Without | |
|---|---|
| 1 | no edge at all, for a square |
| 2 | the square without its level edges |
| 3, the points | for an outline with nothing in it an edge there and back, twice |
| 3, the length | for the same outline two edges of length 0 at one point |
| 4 | the square with a corner more in the middle of a side |

**How.** Just west and just east of a point the turns differ by the edges through it. So condition 1 says which edges leave each point in each direction that is not level ([Plane.lean](lean/Plane.lean)). Condition 2 adds the level ones ([Level.lean](lean/Level.lean)). With conditions 3 and 4 no end of an edge of one list is inside an edge of the other, so the edges are the same ([Once.lean](lean/Once.lean)). All is done with fractions.

`check.py` compiles the statements before the proofs, and `Look.lean` of [native/outline_figures](../outline_figures/README.md) reads the compiled files as data: each statement has its theorem, by the three usual axioms of Lean alone. It takes the parts of Mathlib that are built in `.tools/mathlib-local`. **The build does not run Lean.** It has the checksums of the files for which `check.py` passed, and says so at its end.

## Words and holes

**What the words mean.** `words.ml` and `letters.ml` have an equation for each word of the format, of the second statement, of the nine conditions and of the laws for a reader, 197 in all, and `marks.py` holds each against the text of its definition, sign by sign.

| Kind of hole | What is done | What is left |
|---|---|---|
| the walk finds wrong parts | the check, of which it is proved that what passes meets conditions 5 to 9 | the outline has reason 3 and no polygons |
| the definition of the edges is wrong | the laws of the four conditions refuse it, and Lean proves that they leave one list | a fault in what joins Vox and Lean |
| the words of the conditions are wrong | the equations of `words.ml`; answers by hand; a second program by another author | the rule is wrong, or all of us read it alike |
| the reader is wrong | the format is proved in both directions | a file that says something else than its author meant |
| a step on trust | `trusted.py`, and warning 228 as an error | what `trusted.py` allows for native/zones; the array library of Vox |
| the compiler, the solver or Lean is wrong | their checksums | a fault in them |
| `run.ml` | `runner_test.py` | it is not proved: reading and writing files is tested only |

**Not said**

- In one proof, that the program gives the only list that meets the four conditions: the two halves are above.
- That each corner of the answer is a corner of the outline or a crossing of two of its sides. The rule says that this follows from the conditions.
- Anything about points whose coordinates are no fractions.
- That the walk finds parts that pass the check for every outline, so that reason 3 never comes.
- That the inside of a part hangs together, and that no other parts meet the conditions: see above.
- That the 9 conditions are what a library calls valid. That was tested.
- Anything about the code of the CoRE Stack. It works with 64-bit numbers, and here all numbers are whole numbers or fractions of any size, so its corners can be others where sides cross.
- That the area of the parts is the area of S by [native/overlaps](../overlaps/README.md).
- Anything about time and memory, and that the rule is right.

## Readings

- *A part without a ring, a ring without a corner* and an outline without a part are taken. They have no edge, so the reason is 2.
- *An `M` in another place* than that of an outline makes the line no question.
- *The outlines that remain* are those with reason 0. No list of them is given.

## Large inputs

On an arm64 Mac with 24 GB, one question in a file:

| | Time | Memory |
|---|---|---|
| the watershed of Chintamani with the most corners, 1,222 | 0.2 s | |
| all its 114 watersheds, 56,876 corners | 7 s | |
| its 2,676 water bodies, 90,985 corners | 10 s | |
| its water body that is not valid, 97 corners | 0.01 s | |
| a ragged ring of 10,000 corners | 6.6 s | 0.2 GB |
| a staircase of 10,000 corners; of 40,002 | 1.5 s; 6.4 s | |
| a comb of 1,000 corners, all of whose edges cross the same strip | 2.6 s | |
| 5,000 parts; 20,002 | 4.8 s; 54 s | 0.2 GB for the second |
| 5,000 holes; 20,002 | 5.2 s; 52 s | 0.2 GB for the second |
| 1,000 squares, each inside the one before | 28 s | |
| a ring of 300 corners by chance | 21 s | |
| 1,000,000 outlines, most of them `M` | 1.3 s | 0.4 GB |
| 100,000 outlines, a square each | 10.7 s | 0.4 GB |

The time grows faster than the size: four times as many parts took eleven times as long. A star of 400 sides that all but go through one point was stopped after 100 s: each of its sides crosses most of the others. The limit of 100,000,000 parts, rings and corners was not reached: only the proof speaks of it.

## Tested

These show no more than what was asked. What is proved stands above.

- `examples.py`: 1,036 questions with answers worked out by hand from the words: the examples of the rule; shapes as they are and turned by a quarter, a half and three quarters; lists in which the first, a middle one and the last is another one; the ends of each range; an outer ring that is a line, a corner or empty; equal parts; rings gone round 1,001 times; crossings with more than 30 digits below the line; pieces that meet at one corner or at two, and shut places in between them; two faults in one question; lines that are no question. `model.py`, another program in Python written from the words, gives the same. It also answers 4,800 questions by chance, and 1,440 with 5,542 corners at which four or more edges meet, and none differs. `model.py` finds the rings by the same choice at a corner as the program, so the two are not independent there. The program of the other author is.
- [every_change.py](../every_change.py) makes each small change of `model.py`, 582, and 66 are found by no answer by hand. 16 are in the size of a question, and nothing reaches the limit of 100,000,000. 13 are in the choice of the next edge where one goes straight on. The others were read, not proved harmless: most add a place to cut an edge where none is needed, and the pieces are joined again.
- `effects.py`: each number of 24 questions is changed alone. Each has an effect on an answer but the first word and the counts.
- `against_reference.py` compares each reply with programs in [reference/repaired_outlines](../../reference/repaired_outlines) that were written from the words of the rule alone, by two other authors. The whole reply has to be that of `parts.py`, which finds the parts in another way, from the cells of S that hang together. Its parts also have to meet conditions 5 to 9 and the order by `check_parts.py`, and have the points of S. 10,000 outlines that are hard to part were asked, each with all three `fill` (seeds 11, 21, 31, 41 and 51), and for the seeds 11 and 21 also 1,000 questions of `made_up.py` and its 7 large ones. None differs. Those with more than 120 edges, 50, were not asked of `check_parts.py`. The build asks 400 outlines, each with all three `fill`, and 100 questions, and holds the other programs by their checksums.
- `runner_test.py` and `long_lines.py`: files, exit codes, bytes, and long lists, among them 20,002 parts, 20,002 holes and 40,002 corners in which the first is another one. Each wait has a limit.
- `breaks.py`: 412 deliberate mistakes. Each is refused, and the reason is said. The three with another compiler, solver or interpreter need the known ones, so they are not run with `OTHER_VOX`. 4 harmless changes are accepted.

| Kind | | |
|---|---|---|
| in the definition | 66 | among them the square without its level edges, straight corners that are left in, and a first corner that is given twice |
| in the check of the parts | 30 | each lets more through, such as an empty ring, and a proof has to fail |
| in the walk | 4 | all proofs hold, as nothing is proved of it, and the check has to refuse what it finds: with the farthest turn at a corner the examples 6.11 and 6.12 get reason 3 |
| in the quicker code | 2 | |
| a weaker second statement | 17 | |
| in the words of the four conditions | 21 | |
| in both statements alike | 51 | |
| in the words of the laws too, [everywhere.py](everywhere.py) | 35 | |
| in `model.py`; in `run.ml` | 43; 6 | an answer by hand has to find each, or `runner_test.py` |
| for the comparison with the other programs | 3 | one in our walk and two in `parts.py`, and `against_reference.py` has to find each |
| in what build.sh relies on | 84 | |
| in what Lean checks | 50 | |

- Of the 51 that are made alike, 22 are changes with which all proofs of the first version held. A reviewer found them, for example an answer from only the last 10,001 parts. With 3 more of that kind they have to fail in one of the laws for a reader, not in the equations alone. Four of the 25 need more things than any test asks, such as a limit of 10,000,000, and are refused by the proofs alone.
- 23 of the 35 of `everywhere.py` are of a second reviewer. The proofs of the files are changed with them and fit, and `contract.ml` takes each. `readers.ml` or `whole.ml` has to refuse each with a counterexample, in the law that is named there. 6 of the others make the law of one of the conditions 5 to 9 say less.
- `lean/mistakes.py`, which `breaks.py` runs too, has the 50 for Lean: 19 in the words of Vox, 12 in the statements, 10 ways around a proof, 2 that `Look.lean` has to find alone, and 7 that the translator has to stop at. **Many of the 19 are refused because a step of a proof stops fitting.** That does not show that the statement is false with them.

## Reused

No finished folder was changed. The three ways of reading an outline, its cells and the laws about them are those of [native/shapes](../shapes/README.md), the fractions those of [native/overlaps](../overlaps/README.md) with the quicker code of [native/shape_chains](../shape_chains/README.md), the lines of text those of [native/watershed_texts](../watershed_texts/README.md), `Look.lean` that of [native/outline_figures](../outline_figures/README.md), and the reader of syntax trees `vox2lean.py` that of [native/lean](../lean). Each file of another folder has a checksum in build.sh.
