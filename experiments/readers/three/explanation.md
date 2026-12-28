# 1. For a hydrologist

**First calculation (sections 4 and 5).** How far the rain of four weeks lies above or below the usual rain for a small area such as a watershed. You bring 28 daily rain values for the season, and the same dates in one or more past years, for each rain-grid cell that touches the watershed, with the number of watershed pixels in each cell as its weight. The past years give the normal. The result is the percentage deviation, 100 (rain - normal) / normal, and a class: normal, deficit, scanty, or not known. I guess it is one of several indicators of a drought assessment that moves week by week through the kharif season, in the style of the Indian drought manual.

The options:
- *mean*: average the rain over the watershed first and take one deviation (totals), or take a deviation for each cell and average those (ratios).
- *gaps*: leave out cells with missing data (skip), or give no result once one cell is missing (strict).
- *limits*: whether scanty starts at -60 % (manual) or just below -59 % (older).

**Second calculation (section 6).** A date for the start of the monsoon for a tehsil. You bring daily rain, already totalled over a large climatic zone, for every year from 1981 to the season. The year is cut into 52 weeks. The rain of each week is added over all years, and the first week from early May on that is among the wettest weeks (above a chosen percentile) is the onset week. Within that week the daily rain of the season itself picks the day: where the rain first goes up from one day to the next. I guess it reproduces the start date that an existing map layer uses to begin counting dry spells or cropping weeks.

The options:
- *percent*: how wet a week must be compared with the others.
- *rank*: percentile by interpolation (line), or an actual value of the list (step).
- *bins*: weeks of eight days that share an end day, or of seven.
- *day*: the day before the rise, or the day of the rise.
- *own*: whether the season itself counts in the long-term course.

# 2. Conventions

General
- All arithmetic exact. Rounding once, at the end. Nearest: halves go up (-2.5 gives -2).
- Missing rain is -1. Missing deviation is -1,000,000 with class -1. Deviation is in hundredths of a percent.
- Refusal reasons are tried in order, the first that holds is given. 0 is for a file that does not fit.

First calculation
- A week of a cell is missing if one of its days is. The normal of a cell and week is missing if one day in one past year is. The normal is a plain mean over the past years.
- Season and normal are averaged over cells independently, week by week. Under skip they may use different cells, and different cells in different weeks. The weights of the left-out cells leave the denominator too.
- One missing week makes the four-week sum missing, also under skip.
- Normal of 0: missing, even if it rained.
- ratios: a cell with a missing week or a normal of 0 has no q; skip leaves it out, strict makes the answer missing.
- Class on the exact q. -19 exactly is normal. manual: -60 exactly is scanty. older: -59 exactly is deficit. No upper class.
- Refused: 1 past years not 1..120; 2 cells not 1..100,000 or weight not 1..1,000,000; 3 not 28 numbers; 4 rain outside -1..2,000,000.

Second calculation
- Years are consecutive from 1981, the season is the last. Days counted from 1.
- eight: bin i = days 7i..7i+7, bin 0 has only 7 days, end days counted twice. seven: 7i+1..7i+7. Days 365 and 366 are in no bin.
- Sums, not means. L is not rounded. line: h = percent*51/100, interpolated. step: up(percent*52/100), at least 1.
- Search from bin 18 (day 127) on; reaching L (equality) is enough. None: bin 18 and passed 0; the day is still searched for in that bin.
- Day: six days 7i+1..7i+6, first strict rise. No rise: day 7i+1, rose 0, for both values of `day`.
- Refused: 1 years not 1..120, or one with own 0; 2 percent not 0..100; 3 wrong length of a year; 4 value outside 0..10^12, so -1 too.

# 3. Not understood, or two readings

1. **Which refusal for a wrong count.** files.md says 0 when there are "more or fewer numbers than it says"; the rule says 3 for "not 28 numbers". I read: a header that says 27, with 27 given, is 3; a header that says 28 with 27 given is 0. A header whose number of lists is not P + 1 (or, in section 6, not the number of years) is not covered by any words: 0 or 3? I take 0, without conviction.
2. **0 before 1, 2, ...?** I assume that 0 is tested first (an option of 2 together with P = 121). It is not said.
3. A count of 0 cells: 2 by the rule, but the file also fits. A negative count: 2 or 0? Not said.
4. **Which year is the season in section 6** is not said outright. "The years from 1981 to the season" implies the last. The same for "a year without 365 numbers, or 366 in a leap year": it can be read as "365 or 366 will both do in a leap year". I take exactly 366. "A year has 365 or 366 numbers" helps the wrong reading.
5. "The rule uses each year that it is given once": given once, or used once? Probably: no weighting and no check for repeats.
6. Section 4 speaks of "one day of one year is missing" for the normal. It takes a second look to see that this empties the normal for one gap in 40 years. I believe it is meant.
7. Step 3 under skip: one could think that skip also lets a week be left out. It does not.
8. Step 5, "if there is none, the onset is day 7i + 1": also for `day` = `on`? I take yes. Also whether step 5 is applied at all when passed is 0. Example 4 does not settle it, as there is no rain there. I take yes.
9. The text has holes. Sections 2 and 3 are absent, and so is step 1 of section 6, but example 1 there, "zone", `first`, `largest` and "`percent` comes from step 1" lean on it. "As in the proved block" and "the drought layers" mean nothing to an outsider. The rain grid, positions and "up" in section 1 are of little or no use for what remains.
10. "Box", "zone", "area" and "tehsil" are used for the place in section 6 without saying how they relate.
11. The date sentence at the end of section 6 ("one day earlier in the calendar in a leap year for the same number") is hard, but right.
12. In section 1 the standard week is defined for onset days up to 31 August only, while section 4 uses windows up to w = 40, which run to 28 October. I assume it just goes on.
13. "The mean of the cells by weight" never gives the formula, sum(w x)/sum(w) over the cells that count.
14. "-1,000,000 is missing. No other deviation is below -10,000" is a fact that follows, but reads like a rule or a clamp.

# 4. Wrong, odd or arbitrary as science

Second calculation. I would not call its result a monsoon onset.
- **The week comes from the climatology, not from the season.** With some 40 years summed, the season hardly moves it. So the "onset" of every year falls in the same week for the zone, and can differ between years by at most five days. A monsoon two or three weeks late cannot be seen. This defeats the purpose if the date is used to study dry spells or drought.
- **The day is noise.** Any rise counts, even of one unit, with no threshold, no wet-spell length and no check for a false start. On a zone total nearly every week has a rise on the first or second day.
- `before` calls the day *before* the rain rises the onset.
- No rise gives the first day of the week, so "it rained steadily", "it only got drier" and "it was bone dry" all give the same date. `rose` tells it, but only if somebody reads it.
- Only six of the days are looked at; a rise into day 7i+7 is missed, though that day is in the bin.
- Eight-day bins that count the shared days twice look like a programming slip (inclusive end date) kept for compatibility. Bin 0 is a day short, which lowers its sum and so touches the percentile a little.
- If no week passes, 7 May is given as onset. No answer would be more honest. No rain at all even gives `passed` 1.
- The search runs to December, so in a zone with winter or north-east monsoon rain the date may mean something else.
- With own = 1 the season's later rain helps to set its own onset: no use for a forecast or real time.
- One date from a large zone for a tehsil. Leap years shift the calendar weeks by a day against the other years.
- The percentile is an arbitrary knob: it is a share of weeks of the year, not an amount of rain.

First calculation. Sound in outline, but:
- **skip can compare different places.** If the wet cell has a gap in the season, dry cells are set against a normal with the wet one in it, and a deficit appears from nothing. Example 6 shows it: -50 % where the only cell with full data is exactly normal. A common set of cells would be the fair thing.
- One missing day in one past year kills the normal of that cell and week, although the other years would do. Far too strict, and oddly harsh under an option called "skip".
- The normal is the mean of all years since 1981 to the year before. It changes in length and content from season to season, is not a standard 30-year normal, and with one past year is not a normal at all. Nothing warns of it.
- Fixed percentages take no account of variability: -40 % is ordinary in a dry region and rare in a wet one, and in early May or October the normal is so small that the percentage is wild.
- Normal 0 and rain 5 is "not known". Defensible for the number, but there is plainly no deficit.
- Everything above -19 % is "normal", also +150 % and floods. The usual scheme has an excess class from +20 %.
- The usual tables are for whole percents (-19, then -20 to -59, then -60). Using -19 on an exact number makes -19.5 a deficit; -20 would be as good a reading. The `older` limit -59 looks like the same table misread at the other end.
- ratios gives a nearly rainless cell with a huge percentage as much say as a wet one.
- The class can disagree with the printed number (-6,000 printed, class 1). Correct as stated, but it will confuse users.

# 5. Effort

One full pass over the text, then two or three returns to section 4 step 2, section 6 steps 1, 3 and 5, and the file layout. Most effort: whether the two averages under skip are really independent (the example settled it), which refusal number applies when counts disagree, and working through example 3 of section 6. The absent step 1 cost time too, looking for what `percent`, zone and `first` were. The examples helped more than the prose.
