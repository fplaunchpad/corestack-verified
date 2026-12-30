# A plain program for repaired outlines

It follows the words of `experiments/coverage/chains/rule_3.md`, sections 1, 6 and 8, and of shapes section 2 and places section 2 (entry 335). It is a test for other programs: it is not verification and proves nothing. Only the standard library of Python is used.

## The form of a question and of an answer

A line is a list of two objects, the question and its answer. All numbers are whole and without an exponent; many are above 2^64. `M` is `null`. The order of the members says nothing. The corners of the question are `[x, y]` in units of 10^-15 degree, longitude first. An **outline** is a list of parts, a part a list of rings, the first the outer one, a ring a list of corners.

| Question | |
|---|---|
| `question` | `repaired` |
| `fill` | `odd`, `round` or `side` |
| `outlines` | outlines or `null` |

| Answer | |
|---|---|
| `outlines` | `[reason, edges]` for each. An edge is `[from, to]`, a corner `[[numerator, denominator], [numerator, denominator]]` for x and y in units, in lowest terms and with a denominator above 0. A whole number has the denominator 1 |
| `remain` | the places in the list, from 1, of the outlines with reason 0 |

The answer is `{"answer": {...}}`, or `{"refused": NAME}` and nothing else, with NAME `Argument`, `Size` or `Range`.

```
[{"question":"repaired","fill":"odd","outlines":[[[[[0,0],[1,2],[1,0],[0,1]]]],null]},{"answer":{"outlines":[[0,[[[[0,1],[0,1]],[[1,3],[2,3]]],[[[1,1],[0,1]],[[1,1],[2,1]]],[[[1,3],[2,3]],[[1,1],[0,1]]],[[[1,3],[2,3]],[[0,1],[1,1]]],[[[0,1],[1,1]],[[0,1],[0,1]]],[[[1,1],[2,1]],[[1,3],[2,3]]]]],[1,[]]],"remain":[1]}}]
```

## Where the words can be read in two ways

Nothing in section 6 needs a decision. *Read from the context, with little doubt:* a straight way through a corner where four or more edges meet is cut there, as condition 4 speaks only of a corner where one edge ends and one begins. A line that crosses or touches an edge and is no border does not cut it.

## The files

Run in this folder with `../../.tools/venv/bin/python`. All need the folder `../shape_chains` beside this one.

- `repaired_outlines.py`: the rule. `answer(question)` takes any question.
- `examples.py`: every worked example of section 6, and 7.12 and 7.13. 13 checks, all agree.
- `made_up.py [SEED [COUNT]] [--write]`: made-up questions, and in how many each case occurs. It ends with an error when a case is too seldom, when an answer is not the one it works out itself, or when a condition does not hold. With `--write` one line of JSON for each question. 2,000 questions take five to twenty minutes, most of it for rings of many corners.
- `made_up.py SEED 1 large`: 7 questions: the largest list, the first that are refused, and rings of 60 corners by chance and of 200 corners.
- `planted.py [SEED [COUNT]]`: planted faults, and how many questions find each. The variable `POOL` is the number of processes. With one it takes an hour or more.

The parts have programs of their own, see [The parts](#the-parts).

`made_up.made(seed, count)` gives `(question, cases, answer)`, and `made_up.large(seed)` gives `(name, question, answer)`, both without the program. `made_up.broken(outline, fill, edges)` gives those of the four conditions that a list of edges does not meet, for the edges of any program.

## The parts

These five files are of another author than the ones above. They follow the words of section 6 on conditions 5 to 9 and the order. **The edges are not worked out again:** they come from `repaired_outlines.py`, so a fault there would be in the parts too.

- `parts.py`: the parts of an outline. `parts_of(edges)` takes its edges, `answer(question)` a whole question in the form above, and `numbers(answers)` writes the answer as one flat list of whole numbers: for each outline its reason and the number of its parts, for each part the number of its rings, for each ring the number of its corners, and for each corner x and y, each as a numerator and a denominator. The plane is cut into cells, and cells of S that share a stretch of a line hang together: each such piece is one part. It never gives reason 3.
- `check_parts.py`: asks any answer for conditions 5 to 9 and the order, each by its own words. `check_parts(edges, parts)` says what fails, and `check_points(outline, fill, parts)` whether the points of the parts are those of S. It takes nothing from `parts.py`.
- `made_up_parts.py [SEED [COUNT]]`: made-up outlines of nine kinds whose parts are hard to find: tiles that meet at corners, holes that touch, chains of holes, islands, fans, stars, combs, corners by chance and bars that cross. It asks `parts.py` and `check_parts.py`, and spoils each answer in up to 13 ways, each of which has to be refused at the condition that it breaks. 500 outlines take 5 seconds.
- `examples_parts.py`: the examples of the rule with their parts, and wrong answers that have to be refused.
- `one_answer.py`: a search for a second answer. Nobody has to run it.

**Is there one answer only?** `one_answer.py` joined the edges of 907,423 small shapes in all ways and shared out the holes in all ways. That number has repeats in it, such as a shape that is another one turned or mirrored. Each shape has exactly one answer that meets 5 to 9, and it is that of `parts.py`. There is an argument on paper that it is always so, which nobody has reviewed. It is not proved.

## The four conditions

`broken` does not use how the edges were found. It cuts all given lines and all edges of the answer where they meet and takes a point on both sides of each piece, level ones too, 10^-250 of the length of the edge away. Each face that lines and edges make has such a point, so condition 1 is asked in every face. It also takes eight points around each corner. The other three conditions are asked of each corner and each two edges. The rule says that the four leave one list only, so a list that meets them is the answer.

For each answer with fewer than 20 edges the same is asked of eight lists that are spoilt on purpose, and each has to break the condition named here: the level edges left out, or one of them, or any edge (2); an edge cut in the middle (4); given twice, of length 0, or there and back (3); all edges the other way (1).

## Two ways

On the seeds 1 to 10, 2,000 questions each, both gave the same answers, and all met the four conditions.

| | `repaired_outlines.py` | `made_up.py` |
|---|---|---|
| Beside a piece | a comparison that counts a piece through the point or not | a point 10^-250 of the length away |
| Turns | edges that go up less those that go down | the quarters that a ring passes |
| Joining | along the edges, from corner to corner | along each line, from one end to the other |

Both programs have one author, so a wrong reading of the words would be in both.

## What is reached

Seed 1, 2,000 questions, of which 124 are refused. Every case comes at least 20 times on the seeds 1 to 10. "Seen as wrong" is a spoilt list.

`odd` 626; `round` 625; `side` 625; reason 0, `odd` 533; reason 0, `round` 547; reason 0, `side` 543; reason 2, `odd` 95; reason 2, `round` 90; reason 2, `side` 103; `odd` gives other edges than another way 400; `round` gives other edges than another way 387; `side` gives other edges than another way 405; `M` 301; no outline in the list 47; an outline without an edge of any length 163; edges, and none remains 129; a level edge 1,408; an upright edge 1,429; a slanting edge 1,090; a corner that is a fraction 735; a corner where two lines cross 1,019; four edges or more meet 641; six edges or more meet 29; three lines cross in one point 129; a corner in the middle of a side is gone 645; an edge of several pieces 771; a line that is no border 1,281; edges that lie on one another 1,099; a line on a straight way through where four edges meet 605; a hole 374; numbers of more than 64 bits in a corner 116; an outline of more than two parts 138; a hole in the second or a later part 230; a ring of more than 12 corners 278; a rectangle 39; a triangle 46; corners by chance 43; rings that nearly cancel 40; an L 46; a hole that shares a side 26; a hole beyond the side 40; a hole twice 51; an island in a hole 30; a figure of eight with uneven halves 39; two parts apart 36; two parts that overlap 45; two parts with a common side 39; a part twice 28; a ring that goes round twice 30; a track over its start 38; the first corner again at the end 49; an even eight beside a rectangle 47; a line beside a rectangle 35; a hole as large as its part 29; a figure of eight with even halves 44; a ring of one corner 41; a ring of two corners 37; a ring without a corner 46; a part without a ring 46; no part 30; seen as wrong: all level edges are left out 1,770; seen as wrong: one level edge is left out 1,770; seen as wrong: an edge is left out 2,249; seen as wrong: an edge is cut in the middle 2,249; seen as wrong: an edge is given twice 2,249; seen as wrong: an edge of length 0 2,249; seen as wrong: an edge there and back 2,249; seen as wrong: all edges run the other way 2,249; Argument: `fill` is another word 20; Range: a corner of an outline east of 180 degrees 20; Range: a corner of an outline north of 60 degrees 20; Range: a corner of an outline south of -60 degrees 20; Range: a corner of an outline west of -180 degrees 20; Argument beside Range 24.

## Planted faults

40 faults in copies of the program, seed 1, each with the number of 2,000 questions that find it. On the seeds 1 to 3 each is found by 20 or more.

level edges are left out 1,408; upright edges are left out 1,429; the shape lies to the right of the edges 1,623; level edges run the other way 1,408; every edge runs from its lower end 1,623; lines with the shape on both sides are edges 815; `round` is taken as `odd` 302; `side` is taken as `odd` 405; `side` is taken as `round` 288; `round` asks whether the turns of the outer ring are odd 114; `round` asks for turns above 0 437; `round` adds up the turns of the holes 36; `round` leaves the holes out 223; `side` leaves the direction out 418; `side` adds the holes 281; `side` looks at each part alone 72; `side` takes a sum that is not 0 382; `side` takes a sum of 1 only 222; `odd` counts all parts together 122; `odd` looks at the outer rings alone 253; the lines are not cut where they cross 1,024; the lines are not cut where a corner lies on them 244; the lines are not cut where others lie on them 27; lines on one another count for each 466; the corners are floating numbers 1,248; the corners are rounded to units 735; the fractions are not in lowest terms 735; pieces in one line are not joined 771; pieces of one line stay apart where another line only touches them 195; only two pieces are joined 276; the edges are in the order of the longitude 1,589; the edges are in the order of their first corners only 641; `M` has the reason 2 301; an outline without an edge has the reason 0 288; an outline without an edge remains 288; the outlines are counted from 0 1,623; those that remain are counted alone 215; `fill` is not looked at 44; the corners are not looked at 80; Range is asked before Argument 24.

## Not tested

- The largest number of things that is still taken: only that 100,000,101 are refused.
- Outlines across 180 degrees, numbers that are not whole and missing members.
