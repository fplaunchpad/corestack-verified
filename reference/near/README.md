# A plain program for what a water body or a point lies near

It follows the words of `experiments/coverage/zones/rule_2.md` and nothing else. It is a test for other programs and proves nothing. Positions are exact fractions, and every comparison of distances is exact.

- `near.py`: one function for each section: `on_drainage` (3), `river_or_canal` (4), `order_and_catchment` (5), `best_year` and `year_of_layer` (6), `farthest_corner` (7), `nearest_water` (8), `watersheds_near` (9).
- `examples.py`: the 38 worked examples and the scales of section 2. All agree.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach.

Run with `.tools/venv/bin/python`. Only the standard library is used.

**Shared code.** `kx`, `ky`, the sums of a ring and the rounding of a centre come from `../zones/zones.py`. A mistake there would be in both programs, and the examples are the only check of it here.

## Where the words left room

In the order of how much they can change an answer:

1. **A field that is there but blank** (section 4, `skip`). Is a river with the name `""` or a space without a name? Read: only a field that is not there is missing, so a blank name counts. With files that write blanks this changes the type and the match.
2. **`fine` for a body that is given as an outline** (section 5). It needs pixels, and nothing says which pixels an outline has. Read: `fine` is only for a set of pixels and is refused for an outline alone. `coarse` for a set of pixels takes the squares of the pixels as the outline.
3. **A river or canal that is an outline with a fault** (sections 4 and 10). Section 10 names bodies, watersheds and lines. Read: no part, a ring with fewer than 3 corners or a corner out of range is refused, but not a width above 2 degrees, as rivers are long.
4. **What a faulty line or river refuses** (section 10). Read: the answer for this body, also when the fault is in a feature that is far away. It could also be left out.
5. **The number -1 in a map of stream order or catchment** that is not marked as no data. Read: missing, as section 1 says -1 is missing. Other numbers below 0 are present. For -1 and -5 the largest is then -5.
6. **`partial` = `unknown` with `skip`**: "a body without a near river". Read: without a near river that counts.
7. **A ring with `A` = 0 but `X` or `Y` not 0**, beside other rings (section 2). By the words its direction changes the centre. Read as in rule_1.md, section 11: it adds nothing.
8. **A centre out of range**, when a figure of eight nearly cancels. Read as in rule_1.md: refused, as a corner out of range.
9. **A corner of a line out of range.** Section 10 names it only for bodies and watersheds. Read: refused.
10. **A first corner that is repeated at the end of a ring.** Read: it is a corner like others, so A, B, A has 3 corners and is not refused by section 10. It has no area. In rule_1.md it is refused.
11. **A part of an outline without a ring.** Read: refused.
12. **A map without rows or columns** (section 8). Read: accepted, with no water. A grid that leaves the range of positions is not refused.
13. **`sure`** is asked for `kx` and `ky` only. Read: it is in every answer that uses them. Sections 3, 5 and 6 do not.

The distance of the match in section 4 and of each watershed in section 9 is given too, though the rule does not ask for it. A distance can be 0 mm where the shapes do not touch, as in example 3.

## What the made-up inputs reach

All branches and all refusals of section 10. Among them: points on edges, corners and in holes, shapes that cross themselves, several parts, features and water exactly at the limit and 1 mm beyond, distances that end in a half, empty and absent lists. Not reached: `kx` or `ky` that are not sure, coordinates with many digits in every corner, long rivers, and shapes like those of real ponds.

For 1,637 pairs of valid shapes the distance is within 0.00000001 mm of that of the library shapely. That was a single run, and it is not part of this folder. Shapes that cross themselves were left out of it.
