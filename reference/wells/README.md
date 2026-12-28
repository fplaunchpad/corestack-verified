# A plain program from hourly rain to the change of wells

It follows the words of `experiments/coverage/evapotranspiration/rule_1.md` and nothing else. It is a test for other programs and proves nothing. All numbers are whole numbers of any size, and each rounding is exact.

- `wells.py`: one function for each step, `archive` for step 2, and `whole_rule` for steps 1 and 3 to 7.
- `examples.py`: the worked examples. All agree.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach. They are cases of the whole rule, of the archive, of ET over a period of days, and of steps 5 to 7 alone.

Run with `.tools/venv/bin/python`. Only the standard library is used.

## Where the words left room

Two careful readers could give different numbers or answers here:

1. **A true depth that is equal to `M`.** A change of -1,000 µm with a yield of 1 billionth is a depth of -1,000,000,000,000, the mark for missing. The same holds for -1,000,000 and 1,000. By the words it is then missing, also in step 7. A program that keeps "missing" apart from the number adds it. Read as written. A sum of depths can also be equal to `M`. A least yield above 0, or a limit for the depth, would close this.
2. **P or Q above 100,000,000 while another of the three is missing.** "If one of the three is `M`" comes first, but the refusal is a sentence of its own. Read: the whole input is refused whenever a present P or Q is above the limit, in any watershed and year.
3. **ET grids for days or months outside the years of the input.** Hours may be any whole number, for grids nothing is said. Read: they are checked like the others and not used.
4. **How ET cells are counted, and how many a grid has.** There is no name for the number and no range. Read: cells count from 0, as in the examples, and all grids of one kind have the same number, which is an input here. Rain cells count from 1.
5. **The years of `day 0`.** No range. Read: any year of the calendar of the language, 1 to 9999.
6. **Values of a stored archive.** Step 2 gives no range for its rain, no rule for a day that is twice in `want`, and none for an area with west above east. Read: only the grid (each of the four at least 1) and the lengths of the lists are checked. Rain below 0 is present and not above 0.
7. **A dry day without any present value.** Read: it is *dry*, as no cell has present rain above 0.
8. **`share` with `weight` = 0** is not used. Read: it is checked all the same.
9. **`gaps` = 1 and a pixel beyond the rain.** Read: it counts as 0, as its value is `M`.
10. **A daily day on which the zone has no value.** Read: it stays a daily day, and the monthly grid does not stand in.

Points 7 to 10 are sure enough from the words. Points 1 to 6 are for the rule.

A consequence that is easy to miss: with `begin` above 0 the last day needs hours after the last day of the input, and with `begin` below 0 the first day hours before the first. If they are not given, with `need` 24 the first or last year is missing.

## What the made-up inputs do not reach

All branches are reached. Not reached: 40 years, more than 3 watersheds or rain cells in a whole case, and some refusals: more than 1,000,000 cells, a cell twice in `centre` or `touched`, several shares with a sum above 1,000,000, `C` out of range, a wrong length of `runoff`, of an ET grid or of a list by watershed, and a date that does not exist. The net change is a figure in few of the whole cases (about 1 in 6), and more often in the cases of steps 5 to 7. Values are random and not those of a place.
