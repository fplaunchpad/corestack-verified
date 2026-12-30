# The edges of a repaired outline

The [rule](../../experiments/coverage/chains/rule_3.md) in Vox: section 6, with sections 1 and 8. An outline that crosses itself, or that has parts and holes one over the other, is given out as the edges between its points and the rest of the plane, and no two of these edges cross. A corner can be where two sides cross, so each is a pair of fractions.

```
native/repaired_outlines/build.sh                        # proves everything, links the program and tests it, about 5 min
python3 -I native/repaired_outlines/breaks.py            # deliberate mistakes, two at a time
python3 -I native/every_change.py repaired_outlines      # small changes of model.py that no answer by hand finds
```

| No. | Section | |
|---|---|---|
| 335, repair of outlines that are not valid | 6 | the edges and which outlines remain. Inputs: the outlines, each there or `M`, and `fill` |

**What the answer is.** S is the set of points in the outline by section 2 of [the rule of the shapes](../../experiments/coverage/shapes/rule_1.md), for one of its three ways. The rule has four conditions, and each is proved for every outline, each `fill` and each point of the plane whose coordinates are fractions:

1. The edges that count for a point and go north, less those that go south, are 1 when it is in S and 0 when it is not.
2. At each corner as many edges begin as end.
3. Two edges have no point in common but an end of both, and no edge has length 0.
4. Where exactly one edge ends and one begins, they are not in one line.

**That no other list of edges meets the four conditions is not proved here.** The program gives one answer, and it meets them. Whether they leave room for a second list is an argument on paper only.

The rule asks for the first condition only at points on no line and on no edge. Here it holds at the others too, because places section 2 says for these as well whether an edge counts: an edge has its southern end and not its northern one, and a point on it is not to its west. So nothing is left open for a point on a line. In which set such points are makes no difference to an area.

## Input and output

`native/build/repaired_outlines/repaired_outlines IN OUT`. Each line of IN is one question: whole numbers with blanks between them, and `M` for a missing one. OUT has one line for each. Positions are in 10^-15 degree, longitude first. A list has its length in front.

| | |
|---|---|
| question | `6 fill`, the list of the outlines, each an outline or `M` |
| an outline | a list of parts, each a list of rings, the first the outer one, each a list of corners `x y`. The last corner is joined to the first |

| Answer | |
|---|---|
| `0` | for each outline its reason, how many edges it has, and the edges, each with 8 numbers |
| an edge | the longitude and the latitude of its first corner, then of its second, each as a number above and a number below the line |
| else | alone: `2` no question, `11` *Argument*, `12` *Size*, `13` *Range* |

A reason is 0 for an outline that remains, 1 for `M`, 2 for one that has no edge and so no area.

| Argument | | In the CoRE Stack code | We recommend |
|---|---|---|---|
| `fill` | 0 `odd`, 1 `round`, 2 `side` | 2 | 0 |

**What a caller has to know.**

- S lies to the left of each edge, seen from its first corner. The edges are in the order of the latitude and then the longitude of the first corner, and then of the second. They are not joined to rings.
- Each fraction is in lowest terms, with a number above 0 below the line. A whole number has 1 there.
- Who stores the corners as 64-bit numbers moves those that are no such numbers, and two edges that nearly touch can then cross.
- `side` can lose land: of a figure of eight it keeps one half.
- One outline out of the range refuses the whole question.

Example 6.2 of the rule, a figure of eight with `side`, and a question with `M` and a line:

```
6 2 1 1 1 4 0 0 1 2 1 0 0 1
0 0 3 1 1 0 1 1 1 2 1 1 3 2 3 1 1 0 1 1 1 2 1 1 3 2 3
6 0 2 M 1 1 2 0 0 2 2
0 1 0 2 0
```

The program prints `done` and ends with 0, also when questions are refused. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, the stack is full or anything else fails. OUT is opened when all answers are there.

## Proved

**The program** (`contract` in [build.sh](build.sh)). For every input it gives the text of the definition, and that is right by a second statement. Two right answers are equal (`no_other`, `no_other_for_it`). The code of the proof ends and raises nothing, as long as there is memory and stack. A question is read from a line exactly when the line is the one that is written for it (`written_is_read`, `read_is_written`).

The second statement says by places where each number of the answer stands, and what is refused. **It takes the edges themselves from the definition**, by the name `repaired`. So what the edges are is said by the laws below and not by the second statement.

**The edges, for a reader** (`readers.ml` in build.sh). The words of these laws are in [edge_plain.ml](edge_plain.ml). They speak of the numbers of the corners alone, not of the way in which the edges are found.

| Law | |
|---|---|
| `once_round_each_point_inside` | condition 1 |
| `as_many_begin_as_end` | condition 2, at each point, whether it is a corner or not |
| `two_meet_at_ends_only`, `each_has_a_length` | condition 3, for each two edges of the answer |
| `no_corner_is_straight` | condition 4 |
| `in_lowest_terms_and_in_order` | how the corners are written, and the order |
| `another_goes_on` | where an edge ends another one begins |
| `without_edges_nothing_is_inside` | with no edge there is no point inside, so an outline with reason 2 has no area |
| `values_of_an_outline`, `values_of_an_edge` | where the reason, the number of edges and the 8 numbers of each edge stand in the answer |
| `each_outline_alone` | the values of an outline do not depend on the others, on their number or on their order |
| `met_questions`, `met_inside`, `met_edges` | there are questions that are not refused for each `fill` and each number of outlines that the rule allows; an outline with a point inside, and with two edges that meet, for each `fill` |

**How.** The outline is cut at each height at which a side begins, ends or crosses another ([border_spec.ml](border_spec.ml)). Between two of them no side crosses another, and the places where S begins or ends are walls. At a height the walls from below and from above meet: a wall goes on, or it ends or begins, with level edges between. All that is said of the edges is said by counts at one point ([count_laws.ml](count_laws.ml)): the turns, the ends less the beginnings, the edges that have the point, those that end there, and those of one direction. Each count is added up from height to height ([border_laws.ml](border_laws.ml)), and [arrow_laws.ml](arrow_laws.ml) shows that it is the count of the edges with their fractions.

**What the words mean.** `words.ml` and `letters.ml` have an equation for each word of the format, of the second statement and of the four conditions, 137 in all, and `marks.py` holds each against the text of its definition, sign by sign.

## Kinds of holes

| Kind of hole | What is done | What is left |
|---|---|---|
| the definition of the edges is wrong | the laws of the four conditions refuse it | a second list of edges that meets all four, if there is one |
| the words of the conditions are wrong | the equations of `words.ml`; answers by hand; a second program by another author | the rule is wrong, or all of us read it alike |
| the reader is wrong | the format is proved in both directions | a file that says something else than its author meant |
| a step on trust | `trusted.py`, and warning 228 as an error | what `trusted.py` allows for native/zones; the array library of Vox |
| the compiler or the solver is wrong | their checksums | a fault in them |
| `run.ml` | `runner_test.py` | it is not proved: reading and writing files is tested only |

**Not said**

- That the four conditions leave one list only.
- That each corner of the answer is a corner of the outline or a crossing of two of its sides. The rule says that this follows from the conditions.
- Anything about points whose coordinates are no fractions.
- That the edges can be joined to rings. `another_goes_on` and condition 2 are what this needs.
- That the area inside the edges is the area of S by [native/overlaps](../overlaps/README.md).
- Anything about time and memory, and that the rule is right.

## Readings

- *A part without a ring, a ring without a corner* and an outline without a part are taken. They have no edge, so the reason is 2.
- *An `M` in another place* than that of an outline makes the line no question.
- *The outlines that remain* are those with reason 0. No list of them is given.

## Large inputs

On an arm64 Mac with 24 GB, one question in a file:

| | Time | Memory |
|---|---|---|
| the watershed of Chintamani with the most corners, 1,222 | 0.1 s | |
| its water body that is not valid, 98 corners | 0.01 s | |
| a ragged ring of 10,000 corners; of 20,000 | 4.4 s; 21 s | 0.2 GB; 0.7 GB |
| a staircase of 10,000 corners; of 100,000 | 0.6 s; 7.5 s | 42 MB; 0.3 GB |
| a comb of 1,000 corners, all of whose edges cross the same strip; of 2,000 | 2.6 s; 20 s | 17 MB; 28 MB |
| 60 corners by chance, 886 edges | 0.4 s | |
| 1,000,000 outlines, all but two `M` | 1.3 s | 0.4 GB |
| 100,000 outlines, a square each | 3.3 s | 0.6 GB |

The time grows faster than the size: twice as many corners took five times as long for the ring, and eight times for the comb. The limit of 100,000,000 parts, rings and corners was not reached: only the proof speaks of it.

## Tested

These show no more than what was asked. What is proved stands above.

- `examples.py`: 720 questions with answers worked out by hand from the words: the examples of the rule; shapes as they are and turned by a quarter, a half and three quarters; lists in which the first, a middle one and the last is another one; the ends of each range; two faults in one question; lines that are no question. `model.py`, another program in Python written from the words, gives the same. It also answers 4,800 questions by chance, and none differs.
- [every_change.py](../every_change.py) makes each small change of `model.py`, 434, and 41 are found by no answer by hand. 16 are in the size of a question, and nothing reaches the limit of 100,000,000. The others were read, not proved harmless. Most add a place to cut an edge where none is needed, and the pieces are joined again.
- `effects.py`: each number of 24 questions is changed alone. Each has an effect on an answer but the first word and the counts.
- `against_reference.py`: questions of [reference/repaired_outlines](../../reference/repaired_outlines), which another author wrote from the words of the rule alone. 6,000 by chance were asked, with the seeds 11 and 21, and 7 large ones, and none differs. The build asks 300.
- `runner_test.py` and `long_lines.py`: files, exit codes, bytes, and long lists. Each wait has a limit.
- `breaks.py`: 217 deliberate mistakes. 59 are in the definition, among them the square without its level edges, corners that are not balanced, straight corners that are left in, and edges that cross; 5 are in the quicker code alone, 13 make the second statement weaker, 21 change the words of the four conditions, 25 are made in both statements alike, 34 are in `model.py`, 6 in `run.ml` and 54 in what build.sh relies on. Each is refused, and the reason is said. The three with another compiler, solver or interpreter need the known ones, so they are not run with `OTHER_VOX`. 4 harmless changes are accepted.

## Reused

No finished folder was changed. The three ways of reading an outline, its cells and the laws about them are those of [native/shapes](../shapes/README.md), the fractions those of [native/overlaps](../overlaps/README.md) with the quicker code of [native/shape_chains](../shape_chains/README.md), and the lines of text those of [native/watershed_texts](../watershed_texts/README.md). Each file of another folder has a checksum in build.sh.
