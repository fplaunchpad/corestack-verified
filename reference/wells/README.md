# A plain program from hourly rain to the change of wells

It follows the words of `experiments/coverage/evapotranspiration/rule_1.md` and nothing else. It is a test for other programs and proves nothing. All numbers are whole numbers of any size, and each rounding is exact.

- `wells.py`: one function for each step, `archive` for step 2, and `whole_rule` for steps 1 and 3 to 7.
- `examples.py`: the worked examples. All agree.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach. They are cases of the whole rule, of the archive, of ET over a period of days, and of steps 5 to 7 alone.

Run with `.tools/venv/bin/python`. Only the standard library is used.

## Points that are still open

1. **A day that is twice in `have` and `want` of an archive.** The rule refuses a day twice "where that is not allowed", and says nothing for these lists. Read: it is not refused, and two equal lists are equal.
2. **An archive that is out of range and also answers *days*.** Read: the ranges are checked first, so it is refused.

A consequence that is easy to miss: with `begin` above 0 the last day needs hours after the last day of the input, and with `begin` below 0 the first day needs hours before the first. If they are not given, with `need` 24 the first or last year is missing.

## What the made-up inputs reach

All branches, both sides of the limits of section 5, and one case of 40 years in each run. Half of the whole cases have little missing, so that they have a net change. Some have up to 12 watersheds and 8 rain cells. Not reached: lists of more than 1,000,000 cells, and `C`, `W` or a zone near the upper end of its range. Values are random and not those of a place.
