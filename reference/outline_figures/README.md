# A plain program for two figures of outlines

It follows the words of `experiments/coverage/chains/rule_3.md`, sections 1, 2, 3 and 8, and of the sections that they name: on which side of the middle a place lies (entry 295), and the compactness of a watershed (entry 309). It is a test for other programs: it is not verification and proves nothing. Only the standard library of Python is used.

## The form of a question and of an answer

A line is a list of two objects, the question and its answer. All numbers are whole and without an exponent; many are above 2^53. `M` is `null`. The order of the members says nothing. Positions and corners are `[x, y]` in units of 10^-15 degree, longitude first. An **outline** is a list of parts, a part a list of rings, the first the outer one, a ring a list of corners.

| `question` | Argument | Data | Members of the answer |
|---|---|---|---|
| `sides`, section 2 | `axis`: `centre` or `single` | `watersheds`: outlines. `places`: positions or `null` | `sides`: `[side or null, reason]` for each place. `centre` |
| `compactness`, section 3 | `area`: `stored` or `drawn` | `outline`. `stored`: cm² or `null` | `compactness`: `[k or null, reason]`. `perimeter` in mm, `area` in cm² or `null`, `centre`, `kx`, `ky` |

The answer is `{"answer": {...}}`, or `{"refused": NAME}` and nothing else, with NAME `Argument`, `Size`, `Range` or `Centre`. A centre is `[longitude, latitude]` in 10^-9 degree, or one `null` where the rule says `M` twice. A reason is 0 beside a figure, 4 for blank and 5 for no answer. The `area` of the answer is the one that is used, so it is `null` when a stored area is missing.

One line of each kind:

```
[{"question":"sides","axis":"single","watersheds":[[[[[0,0],[10000000000000000,0],[10000000000000000,10000000000000000],[0,10000000000000000]]]],[[[[10000000000000000,0],[20000000000000000,0],[20000000000000000,10000000000000000],[10000000000000000,10000000000000000]]]]],"places":[[12000000000000000,7000000000000000],[12000000000000000,5000000000000000],null]},{"answer":{"sides":[[2,0],[3,0],[null,4]],"centre":[10000000000,5000000000]}}]
[{"question":"compactness","area":"drawn","outline":[[[[78000000000000000,13495000000000000],[78010000000000000,13495000000000000],[78010000000000000,13505000000000000],[78000000000000000,13505000000000000]]]],"stored":null},{"answer":{"compactness":[113,0],"perimeter":4377966,"area":11977709245,"centre":[78005000000,13500000000],"kx":108263475,"ky":110634813}}]
```

## Where the words can be read in two ways

1. **A region without a watershed** was open. It is settled in section 8: *Size*. A region of empty outlines only is taken and has no centre.
2. **A drawn area above 10^14** is no fault: only the stored area has a limit. An outline of nearly 2 by 2 degrees has up to about 4.9 · 10^14 cm².

*Read from the context, with little doubt:* the centre of section 2 is given out as it is, also where no position is. The perimeter of the answer is the sum in thousandths of a mm, rounded once.

## The files

Run in this folder with `../../.tools/venv/bin/python`. All but `examples.py` need the folder `../shape_chains` beside this one, and so does the program.

- `outline_figures.py`: the rule. `answer(question)` takes any question. The steps that both rules take from the same sections (centre, scales, length of an edge, drawn area) are those of `../shape_chains/shape_chains.py`.
- `examples.py`: every worked example of the sections 2 and 3, and 7.1 to 7.4. 25 checks, all agree.
- `made_up.py [SEED [COUNT [KIND]]] [--write]`: made-up questions, and in how many each case occurs. It ends with an error when a case is too seldom or when an answer is not the one it works out itself. With `--write` one line of JSON for each question.
- `made_up.py SEED 1 large`: 9 questions of the largest sizes. They hold one list many times and cannot be written as text.
- `planted.py [SEED [COUNT [KIND]]]`: planted faults, and how many questions find each.

`made_up.made(seed, count, kind)` gives `(question, cases, answer)`, and `made_up.large(seed)` gives `(name, question, answer)`, both without the program.

## Two ways

On the seeds 1 to 10, 2,000 questions of each kind, both gave the same answers. The table of `../shape_chains/README.md` has the two ways for centre, scales, length and drawn area. Two more:

| | `outline_figures.py` | `made_up.py` |
|---|---|---|
| The side | the signs of 3A · x - X and 3A · y - Y | the place beside the centre as a fraction |
| k | whole-number root, with pi between two numbers of 90 places | the quotient with 110 digits, pi by Machin |

Both programs have one author, so a wrong reading of the words would be in both.

## What is reached

Seed 1, 2,000 questions of each kind. Every case comes at least 20 times on the seeds 1 to 10.

**`sides`, section 2** (284 of them refused). an outline of more than two parts 978; a hole in the second or a later part 936; a ring of more than 12 corners 757; six parts 135; a ring of 25 to 200 corners 499; a ring of one corner 118; a ring of two corners 233; a ring without a corner 121; equal corners that follow each other 397; a ring of equal corners alone 128; side 0, `centre` 132; side 2, `centre` 390; side 4, `centre` 423; side 6, `centre` 415; side 8, `centre` 368; side 0, `single` 58; side 1, `single` 73; side 2, `single` 371; side 3, `single` 59; side 4, `single` 399; side 5, `single` 50; side 6, `single` 446; side 7, `single` 44; side 8, `single` 402; exactly on the latitude, `centre` 87; exactly on the latitude, `single` 83; exactly on the longitude, `centre` 88; exactly on the longitude, `single` 93; exactly on the centre, `centre` 67; exactly on the centre, `single` 58; one unit beside the latitude 155; one unit beside the longitude 171; less than one unit beside the latitude 810; less than one unit beside the longitude 783; the rounded centre would give another side 1,089; the centre of the first watershed would give another side 510; a centre of thirds 839; a centre of whole units 289; a centre is an exact half of 10^-9 degree 52; the centre is no position 32; a region of more than two degrees 36; land that counts twice in the centre 307; a region of two watersheds or more 1,178; a watershed with an empty outline, and a centre 253; only empty outlines 39; no centre, and a place 216; no centre, and a place that is `M` 113; a place that is `M`, and a centre 629; no place 248; a rectangle 81; a triangle 88; corners by chance 89; rings that nearly cancel 95; an L 83; a hole 94; a hole that shares a side 90; a hole beyond the side 89; a hole twice 81; an island in a hole 89; a figure of eight with uneven halves 82; two parts apart 86; two parts that overlap 87; two parts with a common side 77; a part twice 97; a ring that goes round twice 83; a track over its start 102; the first corner again at the end 83; an even eight beside a rectangle 72; a line beside a rectangle 82; a hole as large as its part 66; a figure of eight with even halves 94; a part without a ring 83; no part 84; Argument: `axis` is another word 20; Range: a corner of a watershed east of 180 degrees 20; Range: a corner of a watershed north of 60 degrees 20; Range: a corner of a watershed south of -60 degrees 20; Range: a corner of a watershed west of -180 degrees 20; Range: a place east of 180 degrees 20; Range: a place north of 60 degrees 20; Range: a place south of -60 degrees 20; Range: a place west of -180 degrees 20; Size: a region without a watershed 20; Argument beside Range 28; Argument beside Size 28; Size beside Range 28.

**`compactness`, section 3** (516 of them refused). an outline of more than two parts 240; a hole in the second or a later part 235; a ring of more than 12 corners 234; six parts 77; a ring of 25 to 200 corners 138; a ring of one corner 59; a ring of two corners 152; a ring without a corner 83; equal corners that follow each other 401; a ring of equal corners alone 142; `stored` 679; `drawn` 805; no answer, `stored` 41; no answer, `drawn` 146; blank 40; k is 0 87; k is 1 103; k is 1,000 or more 37; a limit nearly on a whole area 48; one cm² changes k, `stored` 473; one cm² changes k, `drawn` 104; one cm² changes k from 1 to 0 or back 50; a drawn area beside the limit between two k 144; a perimeter of 0 84; a perimeter of a half mm 56; a drawn area that is rounded to 0 99; a drawn area of 1 to 9 cm² 37; a drawn area above 10^14 59; nearly or exactly two degrees wide and high 121; stored and drawn area give another k 1,112; a stored area of 0, `stored` 41; a stored area of 0, `drawn` 48; a stored area of 1, `stored` 43; a stored area of 1, `drawn` 62; a stored area that is `M`, `stored` 40; a stored area that is `M`, `drawn` 48; a stored area of 10^14, `stored` 28; a stored area of 10^14, `drawn` 45; the scales are others at the exact centre 91; two degrees wide and high 40; a rectangle 41; a triangle 38; corners by chance 36; rings that nearly cancel 34; an L 43; a hole 43; a hole that shares a side 40; a hole beyond the side 43; a hole twice 41; an island in a hole 37; a figure of eight with uneven halves 38; two parts apart 42; two parts that overlap 52; two parts with a common side 32; a part twice 46; a ring that goes round twice 51; a track over its start 57; the first corner again at the end 39; an even eight beside a rectangle 39; a line beside a rectangle 43; Argument: `area` is another word 20; Centre: a figure of eight with even halves 20; Centre: a hole as large as its part 20; Centre: a part without a ring 20; Centre: a ring of one corner 20; Centre: a ring of two corners 20; Centre: a ring without a corner 20; Centre: more than two degrees high by one unit 20; Centre: more than two degrees wide by one unit 20; Centre: no part 20; Centre: no part, and the stored area is `M` 20; Centre: the centre is no position 20; Range: a corner of the outline east of 180 degrees 20; Range: a corner of the outline north of 60 degrees 20; Range: a corner of the outline south of -60 degrees 20; Range: a corner of the outline west of -180 degrees 20; Range: a stored area is -1 20; Range: a stored area is 100,000,000,000,001 20; Argument beside Centre 28; Argument beside Range 28; Range beside Centre 100.

## Planted faults

88 faults in copies of the program, seed 1, each with the number of 2,000 questions that find it. On the seeds 1 to 3 each is found by 20 or more.

**`sides`** (40). the centre is rounded to 10^-9 degree first 1,083; the centre is rounded to a unit first 754; the centre is rounded down to a unit first 843; the sides are found with floating numbers 880; `centre` is taken as `single` 125; `single` is taken as `centre` 126; `centre` only for a place on the centre and the latitude 88; `centre` only for a place on the centre and the longitude 87; on the longitude counts as east 107; on the longitude counts as west 107; on the latitude counts as north 95; on the latitude counts as south 95; east and west are exchanged 1,199; north and south are exchanged 1,194; the sides go round the other way 1,199; the centre is that of the first watershed 933; the centre is that of the first part 1,099; the centre is that of the last watershed 837; a part given twice counts once 66; the holes of later parts are left out 796; all watersheds are one part 1,187; the holes are added 1,023; the direction of a ring matters 1,253; no centre gives the side 0 221; a missing place is blank also without a centre 113; a missing place has no answer 629; a missing place is left out 629; a centre is rounded down 958; a centre at a half is rounded to the even 28; a centre that is no position is refused 32; a region wider or higher than two degrees is refused 36; a region without a centre is refused 253; an empty region is taken 48; a watershed with an empty outline is refused 335; `axis` is not looked at 76; the corners are not looked at 80; the places are not looked at 80; Range is asked before Argument 56; Size is asked before Argument 28; Range is asked before Size 28.

**`compactness`** (48). k is rounded down 632; k is rounded up 625; pi is 3.14159265 199; k is found with floating numbers 20; k is at least 1 87; k of 0 is no answer 87; k is at most 999 37; k is that of the perimeter in mm, nearest 326; the area is that of m² 379; k is that of the drawn area before it is rounded 46; the drawn area is rounded down 358; the drawn area is that of kx and ky 576; the drawn area is that of A, so land in two parts counts twice 166; `stored` is taken as `drawn` 671; `drawn` is taken as `stored` 786; a missing stored area is drawn 40; a stored area of 0 is drawn 33; a drawn area above 10^14 is refused 59; a drawn area above 10^14 is 10^14 59; a missing area has no answer 40; an area of 0 is blank 187; an area of 0 gives k 0 187; the holes have no part in the perimeter 461; the holes of later parts have no part in the perimeter 216; the perimeter is that of the first part 491; the last corner is not joined to the first 1,384; a ring of two corners counts once 90; short rings have no length 90; an edge that is given twice counts once 316; the edges are not rounded to thousandths of a mm 191; the edges are rounded to a mm 1,004; the perimeter is given rounded down 740; a perimeter at a half is rounded to the even 27; kx and ky are exchanged 1,484; the scales are taken at the exact centre 91; an outline of any size has scales 40; an outline of exactly 2 degrees has none 67; a centre that is no position has scales 20; the corners of holes and short rings do not count for the width 32; `area` is not looked at 76; the corners are not looked at 136; the stored area is not looked at 84; the stored area is looked at only with `stored` 44; a stored area of 10^14 is refused 86; a stored area of 0 is refused 103; a missing area is blank before Centre is asked 29; Range is asked before Argument 20; Centre is asked before Range 180.

Pi as a floating number, with the rest exact, is left out: an area up to 10^14 does not tell it from the true one but by great luck.

## Not tested

- The largest number of things that is still taken: only that 100,000,101 are refused.
- Outlines across 180 degrees: T1 section 5 says that the date line is not crossed.
- Numbers that are not whole and missing members: these are no input.
