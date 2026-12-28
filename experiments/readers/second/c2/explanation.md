# Explanation (written from rule.md and files.md before any computation)

## 1. What the calculations are

**Calculation A (sections 4 and 5, file code 4): a rain-deficit class for an area.** Over a window of 28 days (four weeks), the season's rain is compared with a normal: the same window's rain summed in each past year (1981 up to the year before the season) and averaged. The result is a percentage departure q. The answer gives 100q rounded to a whole number (in hundredths of a percent; -1,000,000 means missing) and a class: 0 normal (q at least -19), 1 deficit, 2 scanty, or -1 when q is unknown. The input is several rain cells, each weighted by its pixel count. The options are `mean` (`totals`: add up the cells' four weeks, then take the ratio; `ratios`: take q per cell, then average by weight), `gaps` (`skip` ignores missing cells; `strict` makes any missing cell a missing answer), and `limits` (`manual` or `older`, which move the scanty boundary between -60 and -59).

**Calculation B (section 6, file code 6): the onset date of the rains for one tehsil.** The season's daily rain goes into 52 bins of seven days. The threshold is a percentile of the 52 bin totals taken over the past years. The onset bin is the first bin from number 18 whose total reaches the threshold (bin 18 if none does). In that bin, the first day on which the rain rises gives the day. The options are `percent`, `rank` (interpolated or order statistic), `bins` (whether bins share end days), `day` (day before or on the rise), and `own` (whether the season year counts in the totals).

**Guess at the purpose.** Drought monitoring and monsoon-onset advisories for Indian districts and tehsils.

## 2. Conventions

- Missing rain is -1 (refused in section 6).
- Missing deviation is -1,000,000 and the class is then -1.
- The answer is the nearest whole number to 100q; a half goes up. The class uses the exact q.
- Manual: 0 if q >= -19, 1 if -60 < q < -19, 2 if q <= -60. Older: 1 if -59 <= q < -19, 2 if q < -59.
- All means are exact; rounding happens only at output.
- A normal of 0 means q is missing.
- Section 4 refuses 1 to 120 past years, 1 to 100,000 cells, weights 1 to 1,000,000, rain -1 to 2,000,000.
- Section 6 refuses years outside 1 to 120, percent outside 0 to 100, years without 365 (or 366 in a leap year) numbers, values outside 0 to 10^12.
- Refusal reasons are checked in order.

## 3. What I do not understand or am unsure of

- Sections 2 and 3 are absent from rule.md, but section 7 depends on section 3 (the box and the grid part). I cannot tell how the rain cells of a file are chosen.
- The order in file code 4 is only implied: the weights come first, then per cell the season list and P past years.
- It is unclear whether each cell has P+1 lists of 28 numbers.
- "Standard week" is defined but no rule uses it.
- For file code 6, the rule says the rain is a zone total, but no zone index is given in the input.

## 4. What looks wrong, odd or arbitrary

- Bins sharing an end day (`eight`) count that day twice in the bin totals.
- Days 365 and 366 fall in no bin, so late-season rain never enters the threshold.
- When no bin reaches the threshold, the rise is still sought in bin 18, so the day can be anywhere from 127 to 132 without meaning.
- There is no class for too much rain; q = 150 is "normal".
- `ratios` with `strict` lets one zero-normal cell delete the whole answer, which the name does not suggest.
- The rise is judged on six days and the first rise, which is sensitive to noise.
- Sums are said to be as good as means in section 6 because only the order matters, but the set of years still changes the sums.

## 5. Passes and effort

- One full pass over rule.md and files.md, then a second pass over the worked examples to check my reading.
- The most effort went into decoding the run-length encoded question inputs and matching their headers to the file layout.
