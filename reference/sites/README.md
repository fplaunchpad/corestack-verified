# A plain program for ground water recharge, soils and sites

It follows the words of `experiments/coverage/sites/rule_1.md` and `rule_2.md` of 28 December 2026 and nothing else. The files that the words link to were not opened. It is a test for other programs: it is not verification and proves nothing. All numbers are `int` or `Fraction`. Only the standard library is used, and no code of other folders.

- `rule_1.py`: `streams` (section 2), `map_of_numbers` (3), `class_of_rock` (4), `potential` (5), `slope_squares` and `clart` (6), `yields` (7).
- `rule_2.py`: `directions` (section 2), `figures` and `most_frequent` (3), `soil` (4), `nutrients` (5), `site` (6), `profile` (7). *Nearest* and the way to refuse come from `rule_1.py`. A mistake there is in both.
- `examples.py`: 99 checks from the worked examples, 26 from other sentences of the words, and 105 worked out by hand. All agree.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs for 14 kinds of question, with counts of what they reach. The usual count is 1,500 of each kind and takes about 5 seconds. `FILE` gets each case with its answer as JSON, about 10 MB.
- `breaks.py [SEED] [COUNT]`: 33 mistakes planted in copies in memory, one at a time, and which test sees each. About 10 seconds.

Run with `.tools/venv/bin/python`. `Refused` is raised where the words refuse. Its text is the word of the list, and `place` the place where the words ask for one (*Text*, *Name*). An input that no reason covers raises `ValueError`.

## Where the words left room

The first eight can change an answer, or decide whether two programs can be compared.

1. **`listed` in the soil of a watershed** (rule 2, section 4). The most frequent class of section 3 needs `listed`, and section 4 does not say which value holds. It names `drains` as its only choice. Section 6 fixes `before` for a site, and the CHOICE in section 3 speaks of two programs that differ. Read: `soil` takes `listed` as an argument.
2. **`sure` of the aspect** (rule 2, section 2, step 6) depends on how close the bounds of a program are, not only on the input. Two right programs can differ in it, and then in the aspect too. Here the bounds are less than 10^-13 of a degree apart, and `sure` was true for all made-up pixels. A comparison should use the aspect only where both are sure. *The smaller one* is also open when the bounds give 359,999 and 360,000: after "360,000 is given as 0" the smaller is 0, before it 359,999. Read: before it.
3. **An aquifer that is out, or not allowed, and `open`** (rule 1, section 4). "Another aquifer has the same score" could mean any in the list. Read: only those that are allowed and have fit above 0, as the others have no score.
4. **Zero in the distances of a site** (rule 2, section 6). `zero` is given for the means and not for the smallest value. Read: 0 is a value, a site that touches a road.
5. **Two faults in different maps** (rule 2, sections 4 to 6). "Refusals are those of section 3" does not say whether the maps or the reasons come first. Read: *Size* for all maps, then *Weight* for all, then *Value* for all. So a wrong weight in the last map comes before a wrong value in the first.
6. **A blank** (rule 1, sections 4 and 7; rule 2, section 7). Read: only the space, U+0020. So a tab or a no-break space stays in a word of a rock, and makes a yield or a name unknown. Another program may take off every kind of white space, as Python's `strip()` does.
7. **The steepest slope** (rule 1, section 6, step 1). Read: a pixel in the region with `T` but without a potential counts for `Tm`. In the same way the own limits of section 5 also come from pixels without a rock or a lineament. The words say so, but no example does.
8. **Ranges that are not given.** The heights and the sizes for `T` in rule 1, section 6, have none here and no refusal. The file linked there may have them. The densities, `lo` and `hi` of section 5, the orders of section 2, the lengths of lists and texts, and `T` itself have none either. Read: any number is taken. A proof with numbers of a fixed size needs limits.

Smaller ones:

9. **What no reason covers.** A list of values and one of weights of different lengths, a pixel with rock 4, `lineament` 2 or a negative `T`, an order that is not whole, an unknown name of an argument. Read: an error of the caller. The sector of a site's pixel that is not 0 to 7 is read as *Value*. In rule 1, section 5, a rock of class 0 could also have been "missing".
10. **`may` with a number that no aquifer has** (rule 1, section 4). Read: it has no effect, and is not refused. The same for a number given twice.
11. **Rounding before the share** (rule 1, section 2). Read: the length of the whole edge is rounded, then multiplied by its share. So an edge of 1.2 thousandths of a mm, half inside, adds 0.5. The words say so, but no example does.
12. **`times` and the plain density.** Read: it plays no part, as in the formula.
13. **An edge between two equal corners** of a line (rule 1, section 2). Its share by the words is 1 or 0, its length 0. It adds nothing in any reading.
14. **A ring with one corner** (rule 1, section 1). Read: "the last to the first" gives an edge from the corner to itself. So with `touched` it takes the pixel that it is strictly within. A ring of two corners has two edges on one line.
15. **An outline without width** (rule 1, section 3). With `whole`, 0 rounded up is 0 columns. Read: *Small*, though `touched` could give it pixels.
16. **Outlines that set the map.** Read: the corners of holes, and of outlines without a value, count for `west` to `north`.
17. **The edge of a hole** (rule 1, section 3). Read: it is an edge of the outline, so with `touched` a pixel in a hole that its edge enters is taken.
18. **The order of *Small* and *Large***. The words list both, and they cannot hold together.
19. **`skip` and `once` with `age`** (rule 1, section 4). Read: they hold for all three texts of the rock.
20. **`part` and words that were cut.** Read: the whole text of the aquifer is searched, with its commas and blanks. A word of the rock has none of these characters, so it is never found across a cut.
21. **An aquifer's factor is missing and it is chosen**: class missing. Another with the same score and a class makes `open` true. With both missing `open` is false.
22. **The percent of a percentile** (rule 2, section 3). Read: a whole number, as in step (m - 1) · p = 100 q + r. So 2.5 is refused with *Percent*.
23. **Weights and values without effect.** Read: they are refused all the same: the weight of a missing pixel, weights for a percentile, and for the smallest distance.
24. **`n` = 0 and the known share.** Missing for no pixel, 0 when all are missing. Rule 2, section 5, says "the others are missing" and then "we also give the known share". Read: the share follows section 3.
25. **The most frequent class** has no count and no known share in section 3. Read: only the class is given.
26. **The code or the name.** Sections 4 and 6 of rule 2 give names, for water a number, for the direction a number. The names of the sectors in section 2 (*north-east*) are not those of section 7 (*Northeast*).
27. **`drains` for a variable that is not `drainage`** (rule 2, section 7). Read: it has no effect. A value that is not one of the three is an error of the caller also then.
28. **A missing text** in rule 2, section 7, is not foreseen. It is an error of the caller here. It could be *Empty*.
29. **The place of a name** is counted after the empty pieces are left out. In ", ,Fine,x" the x is name 2. The words say so, but no example does.
30. **Checked texts of rule 1, section 7.** One unknown text gives no figures at all, also for the texts before it.

## Where the words do not fit each other

No worked example disagrees with its rule. These sentences do:

1. **Rule 1, section 8, point 1**: the weighted density is "always below the plain one with `times` 1". When no stream of order 1 to 11 is inside, both are 0. When both are small, both can be rounded to the same number.
2. **Rule 2, section 3, CHOICE *a half***: "It differs only for exact halves: 1.00005 gives 1.0 there". Python's `round(1.00005, 4)` is 1.0001, as the 64-bit number for 1.00005 is a little above it. The mean of 1 and 1.0001, worked out with 64-bit numbers, does give 1.0. So which way a half goes in the code depends on how the number came about.
3. **Rule 1, section 1**: "Inputs are whole numbers, texts or marks", but `T` in section 6 is a fraction.
4. **Rule 1, section 8, point 3**: "A lineament outweighs everything". It does not outweigh a missing density or class, by section 5.

## What the made-up inputs reach

Each name in the lists of `made_up.py` is reached with the seeds 1, 2 and 3 at the usual count: branches, both sides of the limits and the limits themselves, ties, missing values, empty lists, each value of each argument, and each reason to refuse but one. For each argument that is a choice of two or three names there are cases in which another value gives another answer. About 1,000 of the 21,000 cases have two faults, so the order of the reasons is tried.

Not reached:

- ***Size* of rule 2, section 3**, which needs more than 10^9 pixels. `examples.py` tries it with a list that only says that it is so long.
- **Long inputs**: a map of 40,000 by 40,000 heights or of 10^9 pixels, outlines with thousands of corners, 10^9 values. `examples.py` has one row of 40,000 heights, and works out only the size of a map of 10^9 pixels.
- **All the largest numbers at once.** Single inputs have the largest scale, area, corners, side, values, weights, heights and `top`. The largest sums that fit in the ranges are not there. Programs with numbers of a fixed size need a test of their own.
- **An aspect that is not sure**: none was found.
- **Data like real data.** Texts of rocks are put together from 14 words. Slopes and densities are drawn near the limits. Rings have at most 6 corners.

## Can the checks fail?

`breaks.py` plants 33 mistakes: roundings, sides of an outline, ties, limits, orders of reasons, missing values. `examples.py` sees all, and so do the made-up inputs with 200 cases of each kind (seed 1). Seven of them are missed by the worked examples and other sentences of the words alone, and seen only by the checks worked out by hand:

- an odd number of parts for "at least one part";
- an edge that counts beyond its ends;
- a weighted density that adds rounded orders;
- the steepest slope only from pixels with a potential;
- 0 as a class of drainage for all `drains`, seen only with `after`;
- a distance that is rounded down;
- the place of a name counted with the empty pieces.

Two of the 33 were missed at first: the rounded orders by both files, the class 0 of drainage by `examples.py`. A check by hand was added for each, and more lines inside the outlines. Another change was taken off the list because it changed no answer: the cuts at the ends of a common side, as another edge of the outline cuts there too.

The share of an edge in an outline and the pixels that are touched were compared once with the library shapely, on 3,951 edges and 9,600 pixels, all with small whole corners. All agree. Edges along a side were left out there, as shapely has no side that is in. That run is not part of this folder.

## What a comparison with this program cannot show

That the rule is right, or that it says what CoRE Stack does. If the words are wrong, two programs that follow them agree. Where a doubt above was read the same way by both, the comparison is silent about it.
