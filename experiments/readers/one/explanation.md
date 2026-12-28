Note on independence: my session came with context I did not ask for: a git status, commit titles (one says "the older monsoon onset"; an untracked folder is called "dry_weeks") and memory notes that name a drought/watershed project. I opened nothing outside this folder, but the guess "monsoon onset" below is not fully independent.

## 1. For a hydrologist

**First calculation: four-week rainfall departure.** For one area made of grid cells, the file gives each cell's weight (probably its area in the region), then 28 days of rain for the current year, then the same 28 days for each of up to 120 past years. The result is the percent departure of the current four-week rain from its long-term mean: 100 x (rain - normal) / normal, in hundredths of a percent, with a class: 0 = normal or wetter, 1 = deficient, 2 = scanty. This looks like the Indian meteorological/drought-manual classes, for a monthly drought check.
Options:
- ratios: 0 averages rain and normal over the area first and then compares them; 1 computes each cell's departure and averages those.
- strict: 1 gives no answer if any part has missing data; 0 leaves out the missing part.
- older: where class 2 begins: below -59 % (older) or at -60 % and below.

**Second calculation: start of the rainy season.** The file gives daily values (probably rain) for complete calendar years from 1981. Each year is cut into 52 weeks, and each week is summed over all years. A threshold is taken as a chosen percentile of those 52 totals. The onset week is the first week from the 19th on (from 7 May) that reaches it. Then, in the last year only, the onset day is the first day in that week after which the daily value goes up.
Options:
- percent: the percentile.
- rank_step: 1 takes an actual week's total (nearest rank); 0 interpolates between two.
- seven: 1 uses clean 7-day weeks; 0 uses 8-day ones that share a day with the week before.
- on_day: 1 reports the higher day; 0 the day before it.
- own: whether the last year itself counts in the weekly totals.

It seems meant to fix a monsoon start date for each year, from which dry spells or drought weeks would be counted.

## 2. Conventions

Both
- Numbers are 8-byte little-endian signed; one outside the 63-bit range reads as a huge negative, and so is normally refused.
- Refusals are tested in order and the first gives the number. 0 = wrong size, or a yes/no option not 0/1.
- The number at place 0 is never tested in these two texts.

First
- Refused 1: past years not 1..120. 2: cells not 1..100,000 or a weight not 1..1,000,000. 3: years is not past + 1, or days is not 28. 4: a daily value not in -1..2,000,000.
- Current year comes first in each cell, then the past years.
- -1 is missing. One missing day makes that cell's week missing. One missing day in any past year makes that week's normal missing for that cell.
- ratios 0, strict 0: a missing cell-week is left out of that week's mean, weights rescaled; rain and normal are treated separately, so they may rest on different cells. The four weekly means are added; a week with no cell at all gives no answer.
- ratios 0, strict 1: any missing cell-week gives no answer.
- ratios 1: a cell needs all four weeks of both rain and normal, and a normal above 0; otherwise it is left out (strict 0) or there is no answer (strict 1).
- A normal of zero gives "missing", never infinity.
- Missing is written -1,000,000 with class -1.
- Rounding to the nearest hundredth, halves upward (toward plus infinity), if "/" rounds down. See 3.
- The class uses the exact value, not the rounded one. Exactly -19 is class 0. Between -19 and -20 is class 1. older: exactly -59 is class 1, below is 2. newer: exactly -60 is class 2.
- The last two numbers are the exact fraction (percent), not reduced.

Second
- Refused 0 also: the lists do not fill the file exactly. 1: years not 1..120, or one year with own = 0. 2: percent not 0..100. 3: number of lists is not years, or a list is not 365/366 long as the calendar from 1981 says. 4: a value not in 0..10^12.
- No missing data: a negative value is refused.
- Week i (0..51) is days 7i+1..7i+7. With seven = 0 it is days 7i..7i+7, but the first is days 1..7.
- Day 365 and 366 are never used.
- Nearest rank: position = 52p/100 rounded up, at least 1. Interpolated: position 51p/100 above the smallest.
- Reaching the threshold includes equality. Weeks 0..17 count for the threshold but cannot be the onset.
- No week reaches it: week 18 is used and the third number is 0.
- The rise must be strict; compared are days 1-2, 2-3, 3-4, 4-5, 5-6 of the week, and the first wins. Day 6 to 7 is not compared.
- No rise: the first day of the week, whatever on_day says, and the fourth number is 0.
- Answer: week (from 0), day of the year (from 1), week found, rise found.

## 3. Not understood, or not sure

- **How Bigint "/" treats negative numbers.** The text does not say. Rounding down gives round-to-nearest; cutting toward zero (the usual OCaml behaviour) would give wrong hundredths for nearly every negative departure. I assume down. This changes answers by one hundredth.
- Int.Refined.div/rem, Rounding and Map_spec are not in the text; I assume the ordinary meaning (used only on non-negative numbers, so harmless).
- No units: mm, tenths or hundredths of mm? What is a weight: area, pixel count, coverage?
- Is the second calculation really about rain? Nothing in the text says so; it could be any daily non-negative quantity. Only the start in 1981 and week 18 suggest it.
- Is the last year the year of interest, and must the file end there? The program treats it so, the names do not say so. "season_at", "own", "seven", "found" had to be decoded.
- Why "older" in older_spec, and whether it is related to the option `older` of the first text. I do not think so.
- Whether leaving out day 6-to-7, the overlapping week, and the drop of days 365/366 are meant or are faults of an older program being reproduced. I suspect the latter, with options for the corrected form of some.
- Whether rain and normal resting on different cells is deliberate.
- The class numbers have no names. "Deficient/scanty" is my knowledge, not the text's.
- `up`'s silent 0 for large or non-positive input, `on_grid`, `smaller` and `Nothing`: the last three are not used here.
- Whether the 28 days are the same calendar dates in all years.

## 4. Wrong, odd or arbitrary as science

First
- With strict = 0 and ratios = 0, rain and normal can come from different cells. If a dry cell lacks today's data, a region with perfectly normal rain shows an excess. This is a real bias, not a detail.
- One missing day in 120 years removes a cell-week's whole normal. Past years should be left out singly.
- The mean of cell ratios (ratios = 1) lets nearly dry cells dominate: a cell with a normal of 0.1 mm can carry the region. The two methods can differ hugely; also a cell with zero normal silently drops out, or under strict removes the answer for the whole region.
- The gaps -19..-20 and -59..-60 come from tables printed in whole percents. Putting -19.5 in "deficient" is a choice; -20 is the more natural limit. The newer option treats the two gaps in opposite ways (-19.5 goes to the drier class, -59.5 to the milder), and older treats both alike.
- No separate class for excess or for no rain, so class 0 mixes normal with flood.
- One past year is accepted as a "normal"; 30 is customary.

Second
- The onset week is a climatological property (all years pooled); only the day within that week is of the year itself. So the "onset" of a given year can move by only about five days. It cannot detect a late or early monsoon, which is what an onset date is for.
- own = 1 lets the year help to define its own threshold; if the files stop at that year, onset weeks of early years rest on very few years.
- "The value goes up from one day to the next" is no onset test: 0 to 0.1 mm qualifies. No amount, no persistence, no dry spell check.
- One wet pre-monsoon week in one year can carry a pooled sum past the threshold.
- Week 18 as the earliest start is fixed, unfit for the north-east monsoon or two-season regions. The fallback also returns week 18, so failure looks like an early onset unless the flag is read. A low percentile or a dry place (threshold 0) also gives week 18, flagged as found.
- Eight-day overlapping weeks count a day twice, and the first week is shorter. Not comparing day 6 to 7 looks like an off-by-one error.
- After February weeks shift by a day in leap years.
- on_day = 0 reports the day before the rain, but in the no-rise case both options give the first day.

## 5. Effort

One full pass, then a second pass over the two main parts, and a third over `rise`, `placed`, `limit` and `tally`. Most effort: place arithmetic (what lies at i + 28, at + d), `placed` (a k-th smallest in disguise), nested comparisons in `rise` and `found`, and guessing the meaning of short names. The formulas themselves were easy.
