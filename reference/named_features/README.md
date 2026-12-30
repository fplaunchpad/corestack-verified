# A plain program for the waters, forests and places that are named

It follows the words of `experiments/coverage/chains/rule_3.md`, sections 1, 4 and 8, and of the sections that they name (entry 296). It is a test for other programs: it is not verification and proves nothing. Only the standard library of Python is used.

## The form of a question and of an answer

A line is a list of two objects, the question and its answer. All numbers are whole and without an exponent; many are above 2^53. `M` is `null`. The order of the members says nothing. Positions and corners are `[x, y]` in units of 10^-15 degree, longitude first. An **outline** is a list of parts, a part a list of rings, the first the outer one, a ring a list of corners.

| Member of the question | |
|---|---|
| `question` | `named` |
| `margin`, `round`, `order`, `least`, `top`, `unit` | the arguments. `order` is `area` or `list` |
| `outline` | the region |
| `polygons` | outlines |
| `lines` | each a list of parts, a part a list of corners |
| `places` | positions or `null` |

| Member of the answer | |
|---|---|
| `chosen` | `[place in the list from 1, area in cm², area in units]` for each |
| `large` | how many polygons are large |
| `cut` | 1 or 0 |
| `areas` | in cm², of every polygon |
| `lines` | 1 or 0 for each |
| `places` | 1, 0 or `null` for each |

The answer is `{"answer": {...}}`, or `{"refused": NAME}` and nothing else, with NAME `Argument`, `Size` or `Range`.

```
[{"question":"named","margin":5000000000000,"round":2,"order":"area","least":100000000,"top":5,"unit":10000000,"outline":[[[[78000000000000000,13500000000000000],[78010000000000000,13500000000000000],[78010000000000000,13510000000000000],[78000000000000000,13510000000000000]]]],"polygons":[[[[[78010000000000000,13510000000000000],[78020000000000000,13510000000000000],[78020000000000000,13520000000000000],[78010000000000000,13520000000000000]]]]],"lines":[[[[78015000000000000,13505000000000000],[78020000000000000,13505000000000000]]]],"places":[[78015000000000000,13505000000000000],null]},{"answer":{"chosen":[[1,2095970648,210]],"large":1,"cut":0,"areas":[2095970648],"lines":[0],"places":[1,null]}}]
```

## Where the words can be read in two ways

1. **The border of the margin is in**, for places and for lines, on all sides of each piece. It could be read otherwise and is settled in section 4. The outline itself keeps its east and north side out.
2. **A `top` of 0** gives `cut` 0, as no polygon is the last chosen one. T1 section 6 says so.
3. **The pieces of the margin** do not count among the 100,000,000 parts, rings and corners: they are no input.

## The files

Run in this folder with `../../.tools/venv/bin/python`. All need the folder `../shape_chains` beside this one.

- `named_features.py`: the rule. `answer(question)` takes any question. In an outline, the share of an edge and the area of common points are those of `../shape_chains/shape_chains.py`.
- `examples.py`: every worked example of section 4, and 7.5 to 7.7. 14 checks, all agree.
- `made_up.py [SEED [COUNT]] [--write]`: made-up questions, and in how many each case occurs. It ends with an error when a case is too seldom or when an answer is not the one it works out itself. With `--write` one line of JSON for each question. 2,000 questions take some minutes.
- `made_up.py SEED 1 large`: 9 questions of the largest sizes, and `round` 63 and 64.
- `planted.py [SEED [COUNT]]`: planted faults, and how many questions find each. The variable `POOL` is the number of processes. With one it takes an hour or more.

`made_up.made(seed, count)` gives `(question, cases, answer)`, and `made_up.large(seed)` gives `(name, question, answer)`, both without the program.

## Two ways

On the seeds 1 to 10, 2,000 questions each, both gave the same answers. The table of `../shape_chains/README.md` has the two ways for in, share and area. Four more:

| | `named_features.py` | `made_up.py` |
|---|---|---|
| D | the hull by two chains, from west to east and back | from the lowest corner to the next with nothing to its right |
| A piece of the margin | the hull of D at both ends of the edge | the steps of D and the edge there and back, put in order by their direction |
| A line in it | what the sides leave of the edge, by turns | the same by three numbers for each side |
| The chosen | sorted | the largest that is left, again and again |

Both programs have one author, so a wrong reading of the words would be in both.

## What is reached

Seed 1, 2,000 questions, of which 840 are refused. Every case comes at least 20 times on the seeds 1 to 10.

wide 776; margin 0 384; `area` 580; `list` 580; a margin of 0.01 degree 59; a margin of 1 to 5 units 134; `round` 1, wide 123; `round` 2, wide 238; `round` 3, wide 108; `round` 4, wide 106; `round` 5, wide 132; `round` 16, wide 69; a corner of D is another by its rounding 174; `top` 0, and large ones 34; fewer large ones than `top` 132; large ones are left out 196; `cut` is 1 43; equal areas at the end of a list, no `cut` 53; chosen in another order than the list 34; two chosen ones with equal areas 142; an area below `least` that is rounded to it 120; an area at least `least`, and only the exact one shows it 93; an area just at `least` 43; the area in units is another one when it is made from the rounded area 52; a chosen area of 0 units 85; two areas that differ and are equal when rounded 199; no polygon 119; no line 244; no place 224; an outline without a corner 105; an outline without area, wide 79; a polygon outside, wide 281; a polygon outside, margin 0 214; a polygon wholly inside, wide 353; a polygon wholly inside, margin 0 102; a polygon partly inside, wide 399; a polygon partly inside, margin 0 179; a polygon without area 90; a line inside, wide 407; a line inside, margin 0 132; a line outside, wide 235; a line outside, margin 0 209; a place inside, wide 491; a place inside, margin 0 122; a place outside, wide 451; a place outside, margin 0 290; a line inside only by the margin 298; a line that has only points in common with the wide outline 103; a line along the border of a piece of the margin 236; a line inside only along the border of a piece 110; a line along the border of a piece that is inside another piece 147; a line along the border of a piece, on its east or north side 149; a line along a side of the outline, in, margin 0 53; a place on the border of a piece and strictly within another 190; a place inside only by the border of a piece 207; a place on a side of the outline, in, margin 0 84; a line without an edge 543; an edge of length 0 152; a line of two parts or more 354; a line along a side of the outline, not in 68; a place that is `M` 332; a place inside only by the margin 457; a place on the border of a piece of the margin 296; a place one unit outside a piece of the margin 186; a place on a side of the outline, not in, margin 0 165; a rectangle 34; a triangle 102; corners by chance 34; rings that nearly cancel 35; an L 38; a hole 38; a hole that shares a side 30; a hole beyond the side 37; a hole twice 36; an island in a hole 39; a figure of eight with uneven halves 36; two parts apart 37; two parts that overlap 33; two parts with a common side 39; a part twice 37; a ring that goes round twice 34; a track over its start 36; the first corner again at the end 36; an even eight beside a rectangle 35; a line beside a rectangle 36; a hole as large as its part 32; a figure of eight with even halves 32; a ring of one corner 39; a ring of two corners 35; a ring without a corner 37; a part without a ring 36; no part 32; many parts 135; Argument: `least` is above its range 20; Argument: `least` is below its range 20; Argument: `margin` is above its range 20; Argument: `margin` is below its range 20; Argument: `order` is another word 20; Argument: `round` is above its range 20; Argument: `round` is below its range 20; Argument: `top` is above its range 20; Argument: `top` is below its range 20; Argument: `unit` is above its range 20; Argument: `unit` is below its range 20; Range: a corner of a line east of 180 degrees 20; Range: a corner of a line north of 60 degrees 20; Range: a corner of a line south of -60 degrees 20; Range: a corner of a line west of -180 degrees 20; Range: a corner of a polygon east of 180 degrees 20; Range: a corner of a polygon north of 60 degrees 20; Range: a corner of a polygon south of -60 degrees 20; Range: a corner of a polygon west of -180 degrees 20; Range: a corner of the outline east of 180 degrees 20; Range: a corner of the outline north of 60 degrees 20; Range: a corner of the outline south of -60 degrees 20; Range: a corner of the outline west of -180 degrees 20; Range: a place east of 180 degrees 20; Range: a place north of 60 degrees 20; Range: a place south of -60 degrees 20; Range: a place west of -180 degrees 20; Range: the wide outline alone is east of 180 degrees 20; Range: the wide outline alone is north of 60 degrees 20; Range: the wide outline alone is south of -60 degrees 20; Range: the wide outline alone is west of -180 degrees 20; Argument beside Range 220.

## Planted faults

74 faults in copies of the program, seed 1, each with the number of 2,000 questions that find it. On the seeds 1 to 3 each is found by 20 or more.

D is not rounded to whole units but down 117; D is not rounded 76; D has the corners of a regular shape 280; D has one corner in each quarter 342; D has 16 corners in a quarter always 276; D is a square 341; D is only the upper half 526; the margin is 0 707; the margin is twice as wide 488; only the corners have a margin 536; the last edge of a ring has no margin 246; holes have no margin 78; the later parts have no margin 168; rings of one or two corners have no margin 93; a ring of one corner has no margin 45; the wide outline has no inside but the margin 162; the wide outline is the hull of the whole 216; the holes of the wide outline are filled 97; polygons go without the margin 379; lines go without the margin 298; places go without the margin 457; the area is that of the polygon 754; the area is counted once for each piece of the margin 411; the areas are rounded first 198; the areas are rounded down first 450; `least` is not included 43; `least` is asked of the rounded area 120; all with an area are large 476; `area` is taken as `list` 69; `list` is taken as `area` 68; of equal areas the later is first 111; the smallest is first 118; the order is that of the rounded areas 25; one more is chosen 230; `top` 0 is all 34; the largest are chosen and given in the order of the list 34; the first of the list are chosen before the order 38; `cut` is 0 43; `cut` is asked with `list` too 53; `cut` is 1 when large ones are left out 47; `cut` compares the rounded areas 27; `cut` is 1 when two chosen ones are equal 111; the number of large ones is that of the chosen 230; the places in the list begin at 0 454; the places are those among the large ones 297; the area in units is made from the rounded one 52; the area in units is rounded down 233; the areas are given rounded down 433; the border of the margin is out 207; of the margin the east and north border are out 132; a line on the border of the margin is outside 110; of the margin the border on the east is out for a line 55; a line along an east or north side of the outline is inside 57; a line inside must have an end inside 222; a line with one point in common is inside 68; a line must be wholly inside 70; only the first part of a line counts 74; the parts of a line are closed 51; the parts of a line are joined 28; a missing place is outside 332; a missing place is left out 332; `margin` is not looked at 80; `round` is not looked at 80; `order` is not looked at 40; `least` of 0 is taken 40; `least` above 10^17 is taken 40; `top` is not looked at 80; `unit` is not looked at 80; the outline is not looked at 33; the polygons are not looked at 80; the lines are not looked at 80; the places are not looked at 80; the wide outline is not looked at 80; Range is asked before Argument 132.

## Not tested

- The largest number of things that is still taken: only that 100,000,100 and more are refused.
- `round` between 6 and 62 but for 16.
- Outlines across 180 degrees, numbers that are not whole and missing members.
