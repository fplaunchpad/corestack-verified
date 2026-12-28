# Explanation (written from statement.txt before computing)

## 1. What each calculation works out

The input is one row of whole numbers. Its first number picks the calculation: 4 is the deviation calculation, 6 is the onset calculation.

**Deviation (4).** Compares rain in four 7-day weeks (28 days) of the current year with the same four weeks in the past years (the header gives the number of past years, 1 to 120). Rain is taken per cell (a place), and each cell has a weight. The output is two numbers from the first two of four: h, the deviation from normal in hundredths of a percent (rounded half up), and k, a class: 0 normal (at least 81% of normal), 1 deficient, 2 severe. The 1/2 boundary is 41% when the flag "older" is 1, and 40% when it is 0. The "ratio" flag chooses between weighted totals over all cells, and the weighted average of each cell's own deviation. The "strict" flag refuses to compute when any value in the window is missing. My guess: a drought or deficit index for a region over a rainy-season window.

**Onset (6).** Sums daily rain over up to 120 seasons into 52 weekly bins (days 1 to 364). It takes the p-th percentile (p from 0 to 100) of the 52 weekly totals as a threshold. It finds the first week from week 18 onwards whose total reaches the threshold. In that week, in the latest season, it finds the first of the first five days after which the next day has more rain, and reports that day (plus one if the "on day" flag is 1). Output: [week, day, found, rose]. My guess: a sowing or onset-of-rains rule ("sow when a week's rain reaches a percentile, and the rains have started").

## 2. Conventions found

- Numbers are 8-byte little-endian signed integers; out-of-range reads give -2^62.
- Rain value -1 means missing (deviation only; onset refuses any negative value).
- Deviation: a cell with any missing day in the window is dropped from that week; with "strict", any missing day refuses the file.
- Weights are 1 to 1,000,000; rain values are at most 2,000,000 (deviation) or 10^12 (onset).
- Rounding of h: half up.
- Percentile for onset: flag 1 = nearest rank, ceiling of 52p/100; flag 0 = linear interpolation over 51 gaps.
- Onset, "own" = 0: the latest season is left out of the totals and the threshold, but not out of the rise test.
- Onset, "seven" = 0: day 7i is counted in both bin i-1 and bin i.
- Onset days 365 and 366 are never used.
- Refusal codes: 0 layout/flags, then 1 to 4 as in the source.

## 3. What I am not sure of

- The definition of `answer` is missing. I take it from line_told: the answer is the unique line that satisfies the theorem.
- For unknown deviation files the answer is h = -1000000, k = -1; I am not sure what the "known" test means in ratio mode.
- The rate t/u is not needed for the output.
- What a file whose first number is neither 4 nor 6 should give: not tested.

## 4. What looks wrong or arbitrary as science

- The rise test uses the latest season even when "own" says to leave it out.
- The onset week 18 (day 127) is fixed, not a parameter.
- The "seven" flag double-counts boundary days when 0; that is a choice, not a rule.
- The deviation flag named "older" only changes the 40/41% class boundary.
- The 81% "normal" and 40/41% "severe" thresholds are hard-coded.
- Deviation allows missing data, but onset refuses it outright.
- The fixed 28-day window with days = 28 is hard-coded.
- "Rise" as an onset signal (next day has more rain) is ad hoc and easy to fool.

## 5. Passes and cost

One full read of the statement, one read of the input list, then a second pass on the bin and percentile definitions. The bin boundaries, the "seven" flag, and how "own" affects the rise test cost the most effort.
