# 1. For a hydrologist

**First calculation: rainfall departure over four weeks.** The file holds daily rain for a number of grid cells, each with a weight (probably its area inside a watershed), for the same 28 days in one year of interest and in 1 to 120 comparison years. It works out by how many percent the rain of the year of interest lies above or below the mean of the comparison years, and puts it in one of three classes: near normal or wetter, deficient, very deficient. I guess it feeds a drought or dry-spell assessment. The options choose:
- average the rain over the area first and take one departure (0), or take a departure for each cell and average those by weight (1);
- leave out cells with missing days (0), or give no answer when any cell has to be left out (1);
- where the lowest class begins: rain at 40 % of normal or less (0), or anything below 41 % (1, apparently an older rule).

**Second calculation: the day the monsoon begins, by an older method.** The file holds daily rain at one place, whole years from 1981 on; the last year is the year of interest. Each year is cut into 52 weeks and rain is added up week by week over all years. The first week from week 19 (7 May) on whose total reaches a chosen percentile of the 52 weekly totals is the "onset week". Inside that week, the daily rain of the last year is searched for the first day with more rain than the day before. The options choose:
- the percentile, 0 to 100;
- how it is taken: straight line between two ranks (0), or an actual weekly total by rank (1);
- weeks of seven days (1), or weeks that also contain the last day of the week before (0);
- report the day before the rise (0), or the day of the rise (1);
- leave the year of interest out of the totals (0), or include it (1).

The result is week, day of year, and two marks: whether a week reached the limit, and whether a rise was found.

# 2. Conventions

First calculation
- Year 0 in the file is the year of interest; years 1..p are the comparison years. Order: cell, year, day.
- Weights are whole, 1 to 1,000,000; rain is whole, 0 to 2,000,000; -1 is missing.
- Option 0: each week has its own area mean, over cells with no missing day in that week; the four means are added. A single missing day in any comparison year removes the cell from the normal of that week. Year of interest and normal choose their cells separately.
- Option 1: a cell counts only if all days of all years are present and its comparison years have some rain.
- h is the departure in hundredths of a percent, nearest, an exact half goes up (towards plus infinity).
- The class uses the exact value, not h. Class 0: rain at least 81 % of normal. Class 1: down to more than 40 % (older = 0) or at least 41 % (older = 1). Class 2: the rest.
- t/u is the exact departure in percent.
- No answer = [-1000000, -1, 0, 0]: a week with no usable cell, a normal of zero, no cell that counts, or (strict) any cell left out, for option 1 also one left out because its normal is zero.
- Refused: 0 shape, length or on/off options; 1 comparison years not 1..120; 2 cells not 1..100,000 or a weight out of range; 3 years not p+1 or days not 28; 4 a rain value out of range. The first that applies is given.

Second calculation
- Weeks are numbered from 0; week i is days 7i+1..7i+7; days from 1. Days 365 and 366 are never used.
- With option 0, week i also contains day 7i (week 0 cannot, so it has 7 days, the others 8).
- Percentile by rank: place ceil(52p/100), at least 1. Straight line: position 51p/100 counted from 0.
- A total equal to the limit reaches it. Weeks 18 to 51 are searched. If none reaches it: week 18, mark 0.
- Rise means strictly more. Compared pairs: (1,2) to (5,6) of the week. If none: first day of the week, mark 0, whatever on_day says.
- No missing data allowed. Values 0 to 10^12. Every year has a length in front of it, 365 or 366 by the calendar from 1981.
- Refused: 0 shape or on/off options; 1 years not 1..120, or one year only with that year left out; 2 percentile outside 0..100; 3 wrong number or length of years; 4 value out of range.

Both
- A number that is not in the file, or does not fit in 63 bits, reads as a huge negative number and so ends in a refusal.

# 3. Not understood or not sure

- Does it fix the answer? First calculation: h and k yes. t and u no: only the ratio t/u with u > 0; 1/2 and 2/4 both satisfy it. Not said to be in lowest terms. Second: all four numbers are fixed, as far as I can see; the limit is an existence claim, but only one value fits.
- Nothing at all is stated here about what `answer` gives for a refused file; I know ["refused", n] only from the instructions. Nor is it stated that number 0 of the file is looked at (4 or 6), or what happens to other values.
- No units anywhere: neither rain, nor weights, nor "percent" options are named with a unit. "Cells", "area", "monsoon" and "watershed" are my guesses, mostly from names such as `ratios`, `strict`, `older`, `past`, `seven`, `on_day`, `own`.
- That year 0 is the year of interest follows only from the index arithmetic. The order of the comparison years, and whether they come before it, is not said (it does not matter for the result).
- 1981 as first year is only in the refusals; the calendar date of the days is my reading.
- `Map_spec.byte`, `Int.Refined.div/rem`, `Rounding.divide`, `value`, `Missing`, `Ratio` are used but not given. I took byte as 0..255, and division as ordinary (all inputs there are non-negative).
- Defined but unused for these two statements: `up`, `smaller`, `larger`, `on_grid`, `nth`, `long`, `size`, `has`, `no_higher`, `are_fine`, `is`, `is_100`. I kept looking for what they were for. `module Fractions` has no visible `end`.
- The weekly totals are sums, not means. That changes nothing in the comparison, but had to be checked.
- "older" is both the name of the second calculation and an option of the first; I do not know whether they are related.

# 4. Odd, arbitrary or wrong as science

First calculation
- With option 0 the year of interest and the normal can be averaged over different cells. If a wet cell has a gap in the present year only, a deficit appears that is not there. That is a bias, and nothing in the output warns of it.
- One missing day in 120 years throws the cell out of the normal. The normal should be the mean of the years that are there. The strict variant will be "no answer" for most real station data.
- No count of cells left out or area covered is reported; an answer may rest on one cell of 100,000.
- With option 1 near-dry cells give huge ratios that rule the mean; cells with a zero normal drop out silently.
- Limits of 81 % and 41 % look like tables written in whole percents (-19, -20 to -59, -60) forced onto real numbers. -19.5 % is "deficient" by accident. With older = 0 the two limits use different logic (81, but 40).
- The class can disagree with the printed h: -19.001 % prints as -19.00 but is class 1.
- No class for excess rain or for no rain at all.
- A sum of four weekly means over changing cells is not the areal rain of any fixed area.

Second calculation
- It is not an onset of that year. The week comes from the many-year totals and is the same for every year apart from the choice `own`; only the day inside a fixed week depends on the year. A monsoon three weeks late is still dated in the same week.
- Any rise counts: 0 to 0.1 mm is an onset. No amount, no wet spell, no check for a false start.
- Day 7 of the week can never be the day of the rise: the pair (6,7) is not looked at. Looks like an off-by-one.
- Eight-day overlapping weeks count every seventh day twice. Looks like an old bug kept as an option. The first week then has a day less than the others, which enters the percentile.
- Reporting the day before the rise as the onset looks like an index slip kept as an option.
- When nothing is found it still returns a plausible date (7 May, or the first day of the week); a reader who ignores the marks is misled.
- Starting at week 18 is a constant for one region, not explained. If week 18 already exceeds the limit (pre-monsoon showers, low percentile) that is the onset. North-east-monsoon regions would be dated wrongly.
- After February days of leap years are one calendar day off against others; small.
- A single year of record is accepted as a climate when own = 1.

# 5. Effort

Two full passes, and a third over the two theorems and the index functions. Most effort: the nested products in `over`, `product` and `gains`, which are only fractions brought to a common denominator to avoid division; then finding which years `first`/`behind` select; then the shifts in `is_line`.
