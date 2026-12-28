# A plain program for water use and drought

It follows the words of `experiments/coverage/evapotranspiration/rule_2.md` and nothing else. It is a test for other programs and proves nothing. All numbers are exact fractions, but exp, which is a decimal of 70 digits.

- `water_use.py`: one function for each step, and `whole_rule` for all.
- `examples.py`: the worked examples. All agree.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach.

Run with `.tools/venv/bin/python`. Only the standard library is used.

**GPP.** Two right programs can differ by 2. So `detail` has for each month g, the real number G and its distance to the nearest half (`margin`). Compare the other program's g with G, then give its 14 values of each year to `whole_rule` as `given`, and compare the rest exactly.

## Points that are still open

None that changes a figure. A value out of range refuses the pixel with all its years, which is how "there are no figures" is read.

## What the made-up inputs reach

All branches, up to 100 years (101 are refused), and months where G is exactly a half, 155,641.5. The weather is random and not that of a place.
