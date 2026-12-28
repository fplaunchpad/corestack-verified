# Changed my mind, and decisions made while computing

- Before computing I expected file code 4 with P = 121 (inputs 0 and 11) to be refused for reason 1 (years). The lists per cell in those files are 2 and 4, not P + 1 = 122, and input 35 (P = 5, 5 lists) has the same mismatch. So I now treat a lists-per-cell count other than P + 1 as a fit failure (reason 0), checked before the reasons. Inputs 0, 11, 35 and 52 are refused 0 on this reading. If "does not fit" means only a wrong count of numbers, inputs 0 and 11 would be refused 1 instead.
- Years in file code 6 are labelled 1981, 1982, ... in the order given, the season being the last. Leap status (reason 3) depends on this label. Input 17 has a 366-day first year (1981, not a leap year) and is refused 3 on that reading.
- The worked examples of sections 4, 5 and 6 (27 checks, including the 2/3 normal, the gap case, and the rise cases) all agree with the solver, so the reading of the rounding, the class limits and the rise rule is confirmed on those cases.
- Missing rain (-1) inside a section 6 year is refused 4, as the rule says.
