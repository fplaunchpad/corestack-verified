# Explanation of definition.txt

## 1. What the two calculations do

The input is one list of whole numbers. Its first number (place 0) says which calculation applies: 4 for deviation, 6 for the onset calculation.

**Calculation 4 (deviation_spec.ml): rainfall departure over a 28-day window.** Each cell (an area) has a weight, its share of the region. For each cell the file gives rainfall for the current 28 days, in four 7-day weeks, and the same 28 days in each of the past years (1 to 120 of them). The calculation takes the area-weighted current total and compares it with the average past total. The answer is the percentage departure, 100 × (current − normal) / normal, written as a whole number (halves round up), followed by a class: 0 for departure of −19 or more, 1 for deficient, 2 for large deficiency. The options at the start: `ratios` chooses between averaging each cell's own departure (1) and taking the departure of the regional totals (0). `strict` chooses between giving no answer when any cell-week is missing (1) and skipping missing parts (0). `older` moves the middle class boundary from −60 to −59. It looks like a drought-classification report for a region.

**Calculation 6 (older_spec.ml): onset of the rainy season.** The file holds one list of daily values per year, each with a length prefix (365 or 366 days). Values are summed by 7-day week over all years (`own` decides whether the current year is included). The threshold is a percentile (`percent`) of those 52 weekly totals. The onset is the first week from week 18 onward whose total reaches the threshold. Within the current year, the calculation looks at the first five days of that week for a day that is followed by a larger value. It writes the week, the day, whether an onset week was found, and whether such a rise was seen. `rank_step` chooses a plain order statistic or an interpolated percentile. `seven` chooses 7-day bins or overlapping 8-day bins. `on_day` changes the day numbering. It looks like an early-warning date for the monsoon onset.

## 2. Conventions

- Each number is 8 bytes, little-endian. Missing or invalid data is −1 (any negative week makes that week missing).
- Calc 4 refusals: 0 layout or size wrong or a flag not 0/1; 1 past not in 1..120; 2 cells not in 1..100000 or a weight not in 1..1000000; 3 years ≠ past+1 or days ≠ 28; 4 a data value below −1 or above 2000000.
- Calc 6 refusals: 0 layout wrong; 1 years not in 1..120, or one year with own = 0; 2 percent not in 0..100; 3 list count ≠ years or a list length wrong; 4 a value outside 0..10^12.
- A normal total of zero or less gives a missing answer (−1000000, class −1).
- Ties: onset needs total ≥ threshold; rise needs strictly smaller then larger.
- Leap years have 366 days; the 366th day is never in a bin.

## 3. What I could not understand or am not sure of

- The sign convention of Bigint `/` for negative numbers (I assume round-down).
- What `far` is for, and whether place 0 is checked against 4 or 6 inside each calculation (it is not checked within deviation_spec).
- The meaning of `on_day` and the day numbering.
- Whether the threshold is meant to use the current year (`own`).
- What `seven = 0` is meant to do.
- The purpose of the `rise` test.

## 4. What looks wrong, odd or arbitrary

- Calc 6 finds the onset week from a percentile of pooled 52-week totals, which is mostly a fixed calendar date. The current year only affects it through the optional `own` term, and it does not test rainfall against a rainfall rule such as a daily-amount threshold.
- The "rise" test is any increase between two consecutive days, with no rainfall amount. That is not an onset criterion I recognise.
- Searching starts at week 18 by a hard-coded constant.
- `seven = 0` makes bins overlap by one day and gives bin 0 seven days while the others have eight.
- The middle-class boundary differs by one point between `older` and not older, and classes are assigned from unrounded values while the printed number is rounded.
- A zero normal makes the whole cell a hole, and the same −1000000 sentinel is used for missing and invalid.
- The 28-day window and the 52-week layout are hard-wired; the class thresholds (−19, −59, −60) are not explained.

## 5. Passes and effort

I read the text once in full and then re-read the cell layout (calc 4) and the list layout (calc 6). The most effort went to the recursive `mix`, `tally` and `placed`/`in_order` definitions, and to how the day and bin indices map onto the byte positions.
