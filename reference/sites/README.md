# A plain program for ground water recharge, soils and sites

It follows the words of `experiments/coverage/sites/rule_1.md` and `rule_2.md` of 28 December 2026 and nothing else, as they stand after the doubts of a first reading were settled in them. The files that the words link to were not opened. It is a test for other programs: it is not verification and proves nothing. All numbers are `int` or `Fraction`. Only the standard library is used, and no code of other folders.

- `rule_1.py`: `streams` (section 2), `map_of_numbers` (3), `class_of_rock` (4), `potential` (5), `slope_squares` and `clart` (6), `yields` (7).
- `rule_2.py`: `directions` (section 2), `figures` and `most_frequent` (3), `soil` (4), `nutrients` (5), `site` (6), `profile` (7). *Nearest* and the way to refuse come from `rule_1.py`. A mistake there is in both.
- `examples.py`: 129 checks from the worked examples, 31 from other sentences of the words, and 137 worked out by hand. All agree.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs for 14 kinds of question, with counts of what they reach. The usual count is 1,500 of each kind and takes about 8 seconds. `FILE` gets each case with its answer as JSON, about 70 MB, most of it a few lists of 1,000,000 entries.
- `breaks.py [SEED] [COUNT]`: 46 mistakes planted in copies in memory, one at a time, and which test sees each. About 45 seconds.

Run with `.tools/venv/bin/python`. `Refused` is raised where the words refuse. Its text is the word of the list, and `place` the place where the words ask for one (*Text*, *Name*).

## For a comparison

- **Lengths that are too large to make** are faked. `made_up.py` has a list `Claimed` that says it has so many entries and does not have them. It is only used for inputs that are refused with *Long* or *Size*. In the JSON it is `{"claimed length": n}`. A program that needs a real list has to leave these cases out, or take the length by itself.
- **`sure`.** The bounds here are less than 10^-13 of a degree apart, so this program says 1 for every made-up pixel. By the words another right program can say 0 when the angle is less than 10^-9 of a degree from a half step, and then gives the number below that half step. The made-up inputs have such pixels: (2, 229183) of example 6.
- **`open`** is `True` or `False`, `sure` 1 or 0, a flat pixel `'flat'`, and a missing value `None`.

## Where the words leave room

The 30 doubts of the first reading are settled in the words, and this program follows them. Left are:

1. **The denominator of `T`** (rule 1, section 6). The input says that it is at most 1.6 · 10^25, and *Slope* is "a `T` out of range". Read: a `T` with a larger denominator is *Slope* too. It could also be no input at all, as the range proper is "from 0 to 242,000,000". A `T` from heights never comes near: its denominator is at most 10^24. `made_up.py` has such cases.
2. **Whole numbers.** Only the percent is said to be refused when it is not whole. Read: the same for an order (*Order*), a density (*Density*) and every other number with a range. The made-up inputs have none of these.
3. **What is no input** raises `ValueError` here, before or after the reasons to refuse. The words say nothing about these, so a comparison cannot use them. The made-up inputs have none.

Two sentences to read with care, without an effect on an answer:

4. **Rule 1, section 8, point 1**: the weighted density is "at most 60/385 of the plain one". This holds for the exact numbers. Of the numbers that are given, a plain 3 can stand beside a weighted 1.
5. **Rule 1, section 2**: with *Long* the outline itself is not counted, only its parts, rings and corners. In section 3 each outline counts as one more. The words say both.

No worked example disagrees with its rule.

## What the made-up inputs reach

Each name in the lists of `made_up.py` is reached with the seeds 1, 2 and 3 at the usual count: branches, limits, ties, missing values, empty lists, each value of each argument, and each reason to refuse. For each argument that is a choice of two or three names there are cases in which another value gives another answer. About 2,400 of the 21,000 cases have two faults, so the order of the reasons is tried.

Both sides of the new limits are there: orders, numbers in `may`, `lo`, `hi`, densities, `T` and its denominator, heights and sizes, texts of 10,000 and 10,001 characters, 1,000,000 numbers in `may` and 1,000,000 texts of yields. Of the lengths 100,000,000 and 10^9, and of 1,000,000 aquifers, only the side that is refused is there. `examples.py` tries the other side, with a faked length for the first two.

Not reached:

- **Long inputs**: a map of 40,000 by 40,000 heights or of 10^9 pixels, outlines with thousands of corners, 10^9 values. `examples.py` has one row of 40,000 heights, and works out only the size of a map of 10^9 pixels.
- **All the largest numbers at once.** Single inputs have the largest scale, area, corners, side, values, weights, heights, densities, `T` and `top`. The largest sums that fit in the ranges are not there. Programs with numbers of a fixed size need a test of their own.
- **An aspect that is not sure.** `examples.py` tries it with bounds that are put in by hand.
- **Data like real data.** Texts of rocks are put together from 14 words. Slopes and densities are drawn near the limits. Rings have at most 6 corners.

## Can the checks fail?

`breaks.py` plants 46 mistakes: roundings, sides of an outline, ties, limits, ranges, orders of reasons, missing values. `examples.py` sees all, and so do the made-up inputs with 200 cases of each kind (seed 1). Three of them, ranges that are too narrow, stop `examples.py` with an unexpected refusal, which counts as seen. Eight are missed by the worked examples and other sentences of the words, and seen only by the checks worked out by hand:

- an odd number of parts for "at least one part";
- a weighted density that adds rounded orders;
- an edge that counts beyond its ends;
- corners that are not counted for *Long*;
- no limit for the denominator of `T`;
- *Value* before *Size* for the soil, and *Variable* before *Long* for a profile;
- 0 as a class of drainage for all `drains`, seen only with `after`.

Some mistakes in the order of the reasons and in the ranges were seen by the made-up inputs only after more inputs with two faults had been added. With another seed or fewer cases a few can be missed.

The share of an edge in an outline and the pixels that are touched were compared once with the library shapely, on 3,951 edges and 9,600 pixels, all with small whole corners. All agree. Edges along a side were left out there, as shapely has no side that is in. That run is not part of this folder.

## What a comparison with this program cannot show

That the rule is right, or that it says what CoRE Stack does. If the words are wrong, two programs that follow them agree. Where a sentence with two readings was read the same way by both, the comparison is silent about it.
