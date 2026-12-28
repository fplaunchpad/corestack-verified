# A plain program for water bodies and their zones

It follows the words of `experiments/coverage/zones/rule_1.md` and nothing else. It is a test for other programs and proves nothing. Positions are exact fractions, and pi, sine, cosine, ln and exp are decimals of 100 digits.

- `zones.py`: one function for each step. The whole is `from_maps` (maps to zones), `from_outline` (a body of a layer), `watershed` and `window`.
- `examples.py`: the worked examples, and some numbers of the text.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach.

Run with `.tools/venv/bin/python`. Only the standard library is used. Each rounded real number has `margin`, its distance to the nearest half, and `sure`, true when that is above 10^-40.

## Where the examples do not agree

Section 6 says that with `second` the radius falls by up to 0.57 m. It falls by 0.5798 m, from 277,864 mm at 21,193,464 cm² to 277,285 mm at 21,218,993 cm². So it is 0.58. The range "to 0.578 ha" needs a threshold that is not given: the last fall that shows in whole millimetres, at steps of 0.1 m², is at 0.466 ha, and without a threshold the falls go on for all larger areas. All other examples agree.

## Where the words left room

Two careful readers could give different numbers or answers here:

1. **A ring with `A = 0` and `X` or `Y` not 0** (a figure of eight with equal sides) as one ring of several. The rule turns a ring round only if `A` is negative, so here the direction does matter. A unit square at (0, 0) and the part (1.5, 0), (2, 1), (2, 0), (1.5, 1) have their centre at x = 0.458333333, or at 0.541666667 with the second part turned round. Read as written. A rule could leave such a ring out.
2. **A centre outside the range of positions.** A figure of eight with nearly equal sides can have its centre far away, even beyond a pole, where `kx` has no sense. Read: refused, as section 1 gives a range for positions. Section 9 does not list it. A centre far away but in range is given.
3. **A body from maps that is more than 2 degrees across.** Section 2 refuses such shapes, section 9 names only outlines. Read: that body alone is refused, measured over the outer edges of its pixels, and it keeps its number.
4. **A body from maps with more than 10^15 cm².** Read: that body alone is refused, and it keeps its number.
5. **A stored area with an outline whose own area is out of range** (below 1 or above 10^15). Read: only the area that is used has to be in range. An outline without area is refused also when there is a stored area.
6. **A watershed with an area out of range.** Read: it has its centre, as only the centre is asked for.
7. **A stored area as text or as binary number.** Ties differ: `0.123456785` as text gives 12,345,679, and the 64-bit number, which is a little below the half, gives 12,345,678. Both follow "exact". See `stored_area`. Whoever reads the file has to say which it is.
8. **What is a decimal number.** Read: digits with at most one point, a sign, `e` or `E` with whole exponent. `.5`, `5.` and `+5` count; `1_000`, a tab around it, and other digits than 0 to 9 do not.
9. **A corner repeated at the end, and "fewer than 3 corners".** Read: one repeated corner is taken off first, then the corners are counted. So A, B, A has too few corners. By the other order it has no area. Refused in both, for another reason.
10. **A part without a ring.** Read: it adds nothing. An outline of such parts has no area.
11. **Which reason, when several hold.** Read: too few corners, then a corner out of range, then too wide, then no area.
12. **A grid without a row or column.** Read: accepted, with no body.
13. **A window with a date and a year for one end.** Read: the year is not looked at, even if it is nonsense. `Y2` = 9999 means 30 June 10000 and is refused. `Y2` = 0 means 30 June of year 1 and is accepted. A date before July of year 1 belongs to year 0, which is given out.
14. **The radius when `sure` is false** has no definition of which of two numbers it is. It was never needed.

## What the made-up inputs do not reach

A radius that is not sure; a body from maps above 10^15 cm² (it takes 500,000 pixels). They do not make shapes like those of real ponds.
