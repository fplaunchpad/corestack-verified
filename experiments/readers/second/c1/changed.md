# Changed after computing

1. Section 4 header. explanation.md said the "lists for each cell (P + 1)" field was unclear. Computing settled it: a file is taken to fit only when its list count equals P + 1 and its length matches. Files 0, 11, 35 and 52 have a list count that is not P + 1 (0 and 11 have P = 121), so they are refused with reason 0 and not with reason 1 (Years). If reason 1 was meant for the P = 121 files, answers 0 and 11 would change.
2. Section 6 has an extra refusal I had not noted: a past year's day count must be 365, or 366 when its calendar year is a leap year. Years run from 1981 upward, so file 17 (1981 with 366 numbers) is refused with reason 3.
3. The worked examples in sections 5 and 6 (examples 1 to 7, and the section 6 cases with t = 155, 158, 161, day = on, bins = seven, and examples 4 and 5) are reproduced by the code in solve.py, so the code follows the text as written. Nothing in the rule text was changed by this.
