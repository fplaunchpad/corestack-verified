# explanation.md

## 1. What the two calculations do (for a hydrologist)

The input is one long row of whole numbers. The first number is a file-type code (4 or 6). Numbers 1 to 7 are settings. The rest is data.

**Calculation A (file starts with 4): percent departure from normal rainfall.** The data is a set of grid cells. Each cell has a weight (1 to 1,000,000) and, for each year, 28 daily values arranged as four 7-day weeks. Year 0 is the current year; years 1 to `past` are the normal years. For each of the four weeks, the calculation takes a weight-averaged total over cells, for the current year and for the normal years, and compares them. The output is the percent departure, rounded half-up to a whole number, and a class: 0 if at least -19%, 1 if a moderate deficit, 2 if a large deficit. It is probably an IMD-style rainfall-departure index for a 28-day period (the -19, -59 and -60 thresholds match the IMD categories), but I am guessing.

Settings: flag 1 (ratios) averages per-cell departures weighted by cell weight, while flag 0 averages totals then compares. Flag 1 (strict) gives no answer if any needed value is missing, while flag 0 skips missing values. Flag 1 (older) uses a -59 boundary for class 1 instead of -60.

**Calculation B (file starts with 6): onset week and day from daily values.** The data is daily values for consecutive calendar years from 1981, each year preceded by its length (365 or 366). The calculation sums each week over years (weeks are 7-day blocks of day-of-year), finds a percentile of the 52 weekly totals (`percent`, interpolated or nearest-rank), and takes the first week from week 18 onward whose total reaches it. Inside that week it looks for the first day, offset 1 to 5, where the daily value rises. It returns the week, the day, whether a week was found, and whether a rise was found. This looks like a monsoon-onset or sowing-date detector.

Settings: `percent` (0 to 100) is the percentile; `rank_step` picks nearest-rank or interpolation; `seven` picks 7-day bins from day 1 or bins starting at 7i; `on_day` picks the day after the rise or the rise day; `own` includes or excludes the last year.

## 2. Conventions

- File layout: 8-byte little-endian signed integers; numbers below -2^62 are sentinel "far".
- Deviation: value -1 means missing. A cell-week with any negative value is dropped (flag 0) or makes the answer missing (strict).
- Deviation: a normal total of 0 or less makes the cell or whole answer Missing; Missing is reported as hundredths -1000000 and class -1.
- Rounding: hundredths = floor(100 * ratio + 1/2), i.e. half-up toward plus infinity.
- Class 0: value >= -19. Older: class 1 if value >= -59, else 2. Non-older: class 1 if value > -60, else 2.
- Refusals in deviation: 0 malformed size or flags; 1 past outside 1..120; 2 cells outside 1..100000 or weights outside 1..1000000; 3 years != past+1 or days != 28; 4 data outside -1..2000000.
- Older: 0 malformed or wrong list layout; 1 years outside 1..120, or one year with own=0; 2 percent outside 0..100; 3 list counts or lengths wrong; 4 values outside 0..10^12.
- Older bins: with seven=0, bin i covers days 7i to 7i+7 (8 days), except bin 0 which covers days 1 to 7.
- Older: the percentile limit is 100 times the k-th smallest weekly total (nearest-rank), or a linear interpolation between ranks with factor h/100 where h = 51*percent.
- Older search: week index starts at 18; the day returned is 7i+1 if no rise, else 7i+k+1 (on_day 1) or 7i+k.
- The header code (4 or 6) is not checked by either spec; dispatch is outside the text.

## 3. What I could not understand or am not sure of

- What the flags are named for. `older` in deviation is not explained; I assume it is a legacy class rule.
- Whether daily values in calculation B are rainfall. A "rise" in daily rainfall is an odd test, so the variable may be something else (for example a stage or a cumulative value).
- Semantics of Map_spec.byte, Rounding.divide (I assume ceiling for `up`), Bigint division for negatives, and Iarray. I assumed standard semantics.
- Why the year count starts at 1981 and why the leap rule is Gregorian.
- What 'days' = 28 means: I read it as four 7-day weeks, not as calendar days.
- Whether the four weeks in deviation should use the same cells. I have not decided this.

## 4. What looks wrong, odd or arbitrary

- Class boundaries are asymmetric: with `older`, a value in (-60, -59) is class 2; without it, class 1. The reported hundredths and class can disagree near -19 and -60 (for example -19.4 reports -19 but class 1).
- Non-strict deviation drops cells per week, so the current-year and normal averages may use different cell sets, and the four weeks may too.
- Strict mode gives no answer for one gap anywhere, which is harsh.
- seven=0 makes 8-day overlapping bins, which looks like an off-by-one bug.
- The percentile uses 52 weeks and 51*percent/100 interpolation with no justification.
- Searching starts at week 18 (fixed), and the `rise` test looks only at offsets 1 to 5.
- Normal totals of zero are Missing, not treated as zero departure.
- Missing values use -1 in one spec, while malformed bytes come out as -2^62; both act as missing for sums.
- The output has no units or documented reference period.

## 5. Passes and effort

One full careful pass over definition.txt, then a second pass over the bin and percentile functions (`bins`, `placed`, `limit`). The most effort went into the byte encoding, the order-statistic `placed`, and the list walk in `behind`, which decides where each list starts.
