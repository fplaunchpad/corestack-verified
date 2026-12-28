# A plain program for water use and drought

It follows the words of `experiments/coverage/evapotranspiration/rule_2.md` and nothing else. It is a test for other programs and proves nothing. All numbers are exact fractions, but exp, which is a decimal of 70 digits.

- `water_use.py`: one function for each step, and `whole_rule` for all.
- `examples.py`: the worked examples. All agree.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach.

Run with `.tools/venv/bin/python`. Only the standard library is used.

**GPP.** Two right programs can differ by 2. So `detail` has for each month g, the real number G and its distance to the nearest half (`margin`). Compare the other program's g with G, then give its 14 values of each year to `whole_rule` as `given`, and compare the rest exactly.

## Where the words left room

1. **GPP is not one number.** The rule allows |g - G| ≤ 1. Here g is the nearest whole number, a half up. A rule that asks for the nearest, with a flag when bounds do not decide, would let programs agree exactly, as in the rule of the zones. WUE multiplies the difference: at AET 1 it is 1,000 for each unit of g.
2. **"If any factor is 0, g is 0"** holds for the real factors. A program with bounds for es can find a tiny fV where the real one is 0. Here es is good to about 65 digits.
3. **The same month twice.** Places 13 and 14 of one crop year are the months June and July, and the next year has them as places 1 and 2. Nothing says that they have to be equal. Read: each year uses its own list, and no check is made.
4. **Fill at the ends of a year.** GPP, with 14 values, is filled in July and June from outside the year. MAI and WUE, with 12, are not. Read as written, also when the next year is in the input.
5. **WUE uses GPP after its second fill** with `again` = 1. Read from "g from step 3", which ends with the fill.
6. **What is refused with a value out of range.** Read: the whole pixel with all its years.
7. **`kind` 0, 11, 13, 15 and above** are "all others", also 0 and 255. Read as written.
8. **Order of reasons.** Not said, and here only a text for people.

Points 4 to 7 are sure enough from the words. Points 1 and 3 are for the rule.

## What the made-up inputs do not reach

All branches are reached. No G was exactly a half, which is possible where fV is 1 or es is exactly 611.2. There are at most 8 years, not 100. The weather is random and not that of a place.
