# A plain program for water bodies and their zones

It follows the words of `experiments/coverage/zones/rule_1.md` and nothing else. It is a test for other programs and proves nothing. Positions are exact fractions, and pi, sine, cosine, ln and exp are decimals of 100 digits.

- `zones.py`: one function for each step. The whole is `from_maps` (maps to zones), `from_outline` (a body of a layer), `watershed` and `window`.
- `examples.py`: the worked examples, and some numbers of the text.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach.

Run with `.tools/venv/bin/python`. Only the standard library is used. Each rounded real number has `margin`, its distance to the nearest half, and `sure`, true when that is above 10^-40.

All examples agree.

## Points that are still open

1. **40 characters of a stored area.** Read: the text as it stands, with the spaces around it. If only the number counts, a short number with many spaces is a number, and here it is not.
2. **A part without a ring.** Read: it adds nothing. An outline of such parts has no area.
3. **A watershed with an area above 10^15 cm² or below 1.** Read: it has its centre, as only the centre is asked for.
4. **Which reason, when several hold** for one outline. Read: too few corners, a corner out of range, too wide, no area, centre out of range. A repeated first corner is taken off before corners are counted, so A, B, A has too few. It is refused in any order.

## What the made-up inputs reach

All branches but a radius that is not sure. Each run has six large maps: a body of exactly 10^15 cm² and one of one pixel more, each with a small body after it, and maps of 50,000 and 50,001 rows and columns. A file of cases takes about 20 MB for these. The shapes are not like those of real ponds.
