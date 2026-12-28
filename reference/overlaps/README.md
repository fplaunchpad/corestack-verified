# A plain program for the area that two shapes share

It follows the words of `experiments/coverage/overlaps/rule.md` and nothing else. It is a test for other programs: it is not verification and proves nothing. All numbers are exact fractions until a result is given out.

- `overlaps.py`: shapes and areas (sections 2 and 3), then one function for each section: `shares_of_layer` (5), `largest` and `listed` (6), `specific_yield` (7), `rocks` (8), `extraction_stage` (9), `zones_of_tehsil` and `zone_of_area` (10), `farm_mean` (11), `farm_intensity` (12), `villages_of` (13). `for_each` runs one of them over many shapes and turns refusals (14) into answers.
- `examples.py [--all-strips]`: the 47 worked examples and the table of `K_j`. All agree. `--all-strips` takes 25 seconds and shows that `K_j` is sure in all 12,000 strips.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach. 300 of each kind take 25 seconds. `FILE` gets one input with its answers in each line; `exact` holds the fractions before rounding.

Run with `.tools/venv/bin/python`. Only the standard library is used.

**How it finds an area.** The plane is cut level at each corner and each crossing. Between two cuts lie trapezoids, and the ray of section 2 is asked for one point of each. Strip borders cut the trapezoids that are in.

**How `K_j` is made sure.** The series for pi and the sine have a last term that bounds the error, and `artanh(e t) / e` is a series in `e²`, so no root is needed. The two bounds are less than 10^-30 cm² apart, and none is closer than 0.0002 cm² to a half.

**Shared code.** No code is imported from other folders. The counting of branches, the refusals as exceptions and the layout follow `../zones` and `../near`, and pi is also found by Machin's formula there.

## Where the words left room

In the order of how much they can change an answer:

1. **A rock class from a small share** (sections 6 and 8). Section 6 recommends a limit of 1/2 for a class that goes into a report, and section 8 has no such argument. Read: no limit, so 1% of alluvium gives `Alluvium`.
2. **One bad watershed in a tehsil** (sections 5, 10 and 14). The tehsil is one shape, but "the other shapes are not affected". Read: a corner out of range in one watershed refuses the whole tehsil. A watershed without area does nothing.
3. **Ties with `by` = `polygon`** (section 8). The lower position or the lower rock? Read: the lower position, as each polygon is a key by its position. `tie` is then true also for two polygons of the same rock.
4. **The largest is not `enough`** (section 9). Are its area and share still given? Read: no, as the words say that they are given in the other case, a polygon without a class. `tie` is given.
5. **A class that is only blanks** (section 9). Read: no class. The other attributes are given then.
6. **Areas with `degrees`** (section 3). "The same number" is not named. Read: areas in cm² and m² are not given, only shares. The fractions under `exact` are those for `K_j` = 1.
7. **A corner of `W` that is not a number** (section 14, which names it for a layer only). Read: refuses this shape, as a corner out of range.
8. **A value of a raster that is not a number, or a code that is not whole** (sections 11 and 12). Read: missing.
9. **Which refusal, when several hold.** Read: the run before the shape. In the run: arguments and limits, then the corners of the layer, keys and yields, or the grid. In a shape: a corner out of range, then no area.
10. **An argument with a name that the rule does not know, and `alluvium` not from 1 to 10^9.** Read: refuse the run.
11. **Rows of different length in one map.** Read: refused, as maps on different grids.
12. **A year without a map** (section 12). Read: the maps that are there are given, and each gets an answer. There is no argument for the year.
13. **Pairs of 0 m²** (section 13). Read: left out of the list in m² only. The list of section 5 keeps them.

Easy to misread: yields go in as ten-thousandths and come out as millionths (section 1). Only the examples show both side by side.

## What the made-up inputs reach

All branches and all refusals. Among them: rings that cross themselves or are run twice, parts that overlap, holes that stick out, shared borders, exact ties, lines on the borders of strips, limits met exactly and missed by 10^-9.

Not reached: outlines of real length with hundreds of corners, edges that cross at a very small angle, large layers and grids, shapes of more than some tens of strips, positions given as numbers of 64 or 32 bits, a `K_j` that is not sure (there is none).

## An outside check

With one `K` for all strips, 6,000 random pairs of valid shapes were compared with the library shapely, 348 of them with a hole and 487 with several parts. The largest difference of a share is 1.0 · 10^-14, and both say of the same 3,825 pairs that they meet. For 4,467 rings that cross themselves the area is within 5 · 10^-16 square degrees of that of `make_valid`. This was a single run, and it is not part of this folder. It does not check `K_j` or the strips.
