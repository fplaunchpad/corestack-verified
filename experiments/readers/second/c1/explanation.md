# Explanation

## 1. What the calculations do (for a hydrologist who does not program)

**Calculation A (sections 4 and 5: deviation and class).** Take one season of daily rain for a watershed made of one or more rain cells. Four weeks (28 days) of the season are summed week by week and compared with the same four weeks in each past year from 1981 to the year before. The normal N is the mean over those years. The departure q = 100 (A - N) / N, in percent, is then classed as normal (q at least -19), deficit (between -60 and -19) or scanty (at most -60). The options choose: `mean` = totals (average the rain across cells first, then compute q) or ratios (compute q per cell, then average); `gaps` = skip (ignore cells with missing data) or strict (any missing cell makes the answer missing); `limits` = manual or older (the same thresholds with the boundary on different sides). I guess it is a drought classifier for a watershed.

**Calculation B (section 6: older onset).** For a tehsil, take the daily rain of a large zone for 1981 up to the season. Sum the rain in 52 seven-day bins across years. The percentile `percent` of those 52 sums is a threshold L. The onset bin is the first bin from 18 on whose sum reaches L. Inside that bin the first day of a rise in daily rain is the onset day. The options choose: percentile by interpolation (`line`) or by rank (`step`); bins of eight days with shared boundary days (`eight`) or seven (`seven`); the day reported as the day before the rise or the rise day itself (`before`, `on`); and whether the season is included in the climatology (`own`). I guess it is a sowing or monsoon-onset advisory date.

## 2. Conventions

- Nearest = largest whole number at most v + 1/2 (halves go up). Up = smallest whole number at least v.
- Rain in micrometres a day; -1 is missing rain. Missing rain is refused in section 6.
- Deviation in hundredths of a percent; -1,000,000 is missing.
- Day 0 is 7 May; the day of the year is 127 + d (128 + d in a leap year). Leap year: divisible by 4, not by 100 unless by 400.
- N = 0 makes q missing. Class uses the exact q, not the rounded one.
- Refusals are checked in the listed order; the first that holds is the reason.
- Section 6 with no bin reaching L: onset bin 18, passed 0.
- `day` = before gives day 7i + j; `on` gives 7i + j + 1; no rise gives 7i + 1.

## 3. What I could not understand or am not sure of

- rule.md has no sections 2 or 3 (the grid, parts, box), but section 7 refers to them. I assume no question needs them.
- The layout of the section 4 header in files.md is unclear: it lists "how many cells, lists for each cell (P + 1), numbers in each (28)", and it is not clear whether P + 1 is written in the file or implied. Some question files may not fit it.
- The window index w is not in the input; I assume the 28 days given are the window.
- Whether "the year before the season" means the years given in the file, and whether the file's P counts them.
- Section 6: whether `own` = 1 means the season is the last of the years listed (section 7, point 9 says so).

## 4. What looks wrong, odd or arbitrary

- The thresholds -19 and -60 are not explained. Under `older` the deficit boundary is -59 inclusive, so the classes shift by one percent at the boundary only.
- Ratios averages per-cell q, so a small dry cell can outweigh the watershed; mean of totals and mean of ratios can disagree strongly.
- Normal is an unweighted mean of past years with no trend and a fixed start in 1981.
- No class for surplus: q = 150 is normal, so flood years are lumped with normal.
- Section 6: when no bin reaches L the answer is bin 18, day 127 to 132, with passed = 0. That reads like a real onset date.
- `eight` bins share one day at each boundary, so that day counts twice in the threshold sums.
- The rise test compares two consecutive days, so a single small increase defines the onset. This is noise sensitive.
- `day` = before gives the dry day before the rise, which is asymmetric to `on`.

## 5. Passes and effort

- One full pass of rule.md and files.md, plus the question file structure. Expect at least one more pass.
- Cost of effort: the section 4 header and P + 1 layout, and the refusal order.
