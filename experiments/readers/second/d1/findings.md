# Findings: does definition.txt say what rule.md says?

Line numbers are those of definition.txt as numbered by `cat -n`. Reading only; nothing was run.

## 1. Places where the definition differs from the rule

**D1. Rounding of the answer (line 140).** `hundredths` computes `(100Z * q.top) / q.bottom`, a plain Bigint division. It is not "nearest, a half goes up" (rule 1, and section 4 "Answer").
- Input: one cell, weight 1, P = 1, past year with 4000 on day 1 and 0 elsewhere; season with 4001 on day 1 and 0 elsewhere; `totals`, `skip`, `older` 0.
- Rule: q = 0.025, 100q = 2.5, nearest = **3**. Class 0.
- Definition: 10000 / 4000 = **2** (floor and truncation agree for a positive value). Class 0.
- Negative half: 4000 vs 3999 gives 100q = -2.5. Rule: **-2**. Definition: -3 if Bigint `/` floors (as Zarith does), -2 if it truncates. Depends on Bigint, which is not in this folder.
- Sure: 90% for the positive case.

**D2. Class boundary at q = -19 (line 145).** The test is `-19 * q.bottom < q.top`, so q = -19 exactly is not class 0. Section 5 says class 0 is q ≥ -19.
- Input: rule example 1, normal 100, rain 81 (one cell, one past year, rain on day 1). q = -19.
- Rule: **class 0** (its own example says so). Definition: **class 1** under both limits (the test `-19 * 100 < -1900` is false, so it falls through to the deficit test).
- Sure: 95%.

**D3. Ratios with skip (lines 137-138).** `of_ratios` takes `strict` but never uses it. Any missing cell makes the result Missing (`m.hole`).
- Rule (section 4, ratios): missing cells are skipped unless `strict`. Rule example 6 says `ratios` with `skip` gives **0**.
- Input: example 6 (two cells, weight 1, normals 100 and 300, rain 100 on day 1 for cell 1, cell 2 has no value on day 1).
- Definition: **-1000000, class -1**.
- Sure: 95%.

**D4. Step rank uses 51 where the rule has 52 (line 211).** `up (51 * j.percent) 100`. The rule says `j = up(percent · 52 / 100)`.
- Input: one year (1981, 365 numbers, values 0 except day 7i+1 = i for i = 0..51), own 1, bins seven, day before, rank step, percent 98.
- Rule: j = 51, L = s_51 = 50, i = 50, day 351, passed 1, rose 0: **50 351 1 0**.
- Definition: j = 50, L = 49, i = 49, rise at k = 2, day 345: **49 345 1 1**.
- Sure: 95%.

**D5. Rise test is non-strict (lines 223-224).** `rise` returns the first k with x_k ≤ x_(k+1). The rule takes the first j with x_(j+1) > x_j (strictly greater). Constant or zero stretches are therefore read as rises.
- Input: rule example 5 of section 6 (no rain; one year 1981, own 1, percent 0, bins eight).
- Rule: i = 18, day 127, passed 1, rose 0.
- Definition: rose = 1 at k = 1, day 127 (see D6 for passed).
- Also rule example 3 (1982 rain 1 from t): t = 155 gives rose 0 in the rule, rose 1 in the definition (day 155 either way). t = 158 gives day 157 in the rule, day 155 in the definition. t = 161 gives rose 0 in the rule, rose 1 in the definition. Rule example 4 (9 on days 1 to 49): rule rose 0, definition rose 1.
- Sure: 97%.

**D6. passed is tied to the bin number, not to whether a bin reached the limit (line 230).** `passed` is `if i = 18 then 0 else 1`. The rule says passed is 0 only when no bin reaches L, and 1 otherwise, so bin 18 reaching L gives passed 1 (rule example 5 says so).
- Same input as D5: rule passed 1, definition passed 0.
- Sure: 95%.

**D7. Header first number not checked (lines 59-61 and 169-170).** `fits` never tests `num b 0` (4 for deviation, 6 for older). files.md says a file with "another first number" is `refused 0`.
- Input: a deviation file otherwise valid with first number 5. files.md: `refused 0`. Definition: an answer.
- Sure: 85%.

**D8. Lists count versus years (lines 67, 183).** The definition refuses a count of lists that differs from P + 1 (deviation) or from `years` (older) as reason 3 (Days). files.md would call "more or fewer numbers than it says" reason 0. Rule 7.6 supports reason 3 for section 4, so this is probably intended. Low confidence (about 40%) that it is a difference for section 6.

## 2. Places where the rule leaves something open and the definition decides it

- Normal "on its own" (rule 4, step 2): the normal uses the same gap flag but its own missing cells (`tally` with `normal = true`, line 104). Decided.
- Per-week gaps (step 1, `skip`): a gap in one week drops the cell from that week only (lines 98-105 are per week). Decided.
- Season is the last year (section 6, last line; line 220). Decided, and the rule's 7.9 agrees.
- Step rank with percent 0: `larger 1` (line 211). Decided as "at least 1".
- Bin 0 with eight: days 1 to 7 (line 187, `larger 1 (7i)`). Decided.
- Missing as "no value in any cell with N = 0" in ratios: `deviation` returns Missing when N = 0 (line 115), so a cell with N = 0 is missing in ratios. Decided, but see D3: with `skip` the definition does not drop it.
- Output for a missing answer: -1000000, class -1, 0, 0 (lines 140, 144, 148). Decided.
- Day for `on` without a rise: 7i + 1 (line 229). Decided.
- Order of refusal reasons: fits (0) is checked before 1 to 4. Decided.
- Rounding of negative halves: not stated by the rule beyond "half goes up". The definition has no rounding function; see D1.

## 3. Sentence by sentence, sections 4 to 6

Section 4
- "A window of 28 days, four weeks of seven days." Line 67 (days = 28), 83 (four 7-day weeks at offsets 0, 7, 14, 21).
- "In the drought layers it is window w, for w from 19 to 40, and starts 7(w - 19) days after 7 May." Not found (caller's dates; the file carries no dates).
- "It has the same dates in every year." Not found as a line; implied by the fixed offsets in lines 83-84.
- "One season and one or more past years." Lines 65 (1 ≤ past), 67 (years = past + 1).
- "A list of rain cells with their weight..." Lines 66 (cells), 81 (weight = num b w).
- "For each cell the 28 daily numbers of the season and of each past year." Lines 83-84, 86-87, 67-68.
- "For a single rain cell the list has one line, and its weight has no effect." Line 66 (1 ≤ cells); weight cancels in lines 108 and 138.
- "*Which past years.* All from 1981 to the year before the season." Not found (caller's choice; no year check).
- "This is the caller's choice, and the rule uses each year that it is given once." Lines 75-76 (sum over the past years once each).
- "Rule with mean = totals:" Line 151.
- Step 1, "the rain of the season is the sum of the seven days, missing when one day is missing." Lines 71-72 (negative gives -1), 83.
- "The normal is the mean, over all past years, of the same sum." Lines 75-76, 84, 107-108.
- "It is missing when one day of one year is missing." Lines 72, 76.
- Step 2, "the rain of the watershed is the mean of the cells by weight." Lines 99-108.
- "With gaps = skip, over the cells where it is not missing." Line 105 (gap cells not added).
- "It is missing when there are none." Line 108 (weights ≤ 0).
- "With gaps = strict, it is missing when one cell is." Line 108 (strict and gap).
- "The normal goes by the same words on its own, so the two may be over different cells." Lines 104, 121.
- Step 3, "A is the sum of the rain of the four weeks, and N that of the four normals." Lines 118-119, 121.
- "Each is missing when one of its weeks is." Lines 110-111 (Missing propagates), 119.
- Step 4, "q = 100 (A - N) / N." Lines 113-115.
- "It is missing when A or N is missing or N = 0." Lines 113-116 (n.top ≤ 0, equivalent to N = 0 since rain is ≥ 0).
- "With mean = ratios: for each cell on its own q is worked out by steps 1, 3 and 4." Lines 126, 129-136.
- "The result is the mean by weight of the q that are not missing." Lines 136-138. Differs for skip: see D3.
- "It is missing when there are none, or with strict when one is." Line 138 for "none" (weighed ≤ 0). For strict, line 138 does the same as for skip. See D3.
- "**Answer.** The nearest whole number to 100 q, or -1,000,000 when q is missing." Line 140. Not nearest: see D1. Missing case: line 140.
- "Section 5 takes the exact q." Line 148 (numerator and denominator are the exact q).
- Refused 1 (years, 1 to 120 past years). Line 65.
- Refused 2 (cells 1 to 100,000, weight 1 to 1,000,000). Line 66.
- Refused 3 (not 28 numbers for a cell and year). Line 67.
- Refused 4 (rain -1 to 2,000,000). Line 68.

Section 5
- Table, row -1: q missing gives -1. Line 144.
- Table, row 0 (q ≥ -19). Line 145 tests strict -19 < q. Differs at q = -19: see D2.
- Table, row 1 manual (-60 < q < -19). Line 145.
- Table, row 1 older (-59 ≤ q < -19). Line 145.
- Table, row 2 (manual q ≤ -60, older q < -59). Line 145.
- "It is decided on the exact q, and not on the rounded number." Lines 142-145 (uses q.top and q.bottom).
- "There is no class for too much rain: q = 150 is normal." Line 145 (first branch).
- "With manual, class 2 is scanty of native/drought." Not found (cross-reference; not checked).
- Examples 1 to 7 of sections 4 and 5. Not found as lines; checked by hand: 1 (except 81 at D2), 2, 3, 4, 5, 7 agree; 6 (ratios skip) differs (D3).

Section 6
- "One date for a whole tehsil, from the mean course of the rain in a large box around it." Not found (purpose; the zone is an input in the file, the box is not).
- "It is the rule of the Earth Engine layers." Not found.
- Step 2 input "the years from 1981 to the season without a gap." Lines 173-174 (lengths from 1981), 176 (values), 184 (refused).
- "for each day of each year the rain of the whole zone, from 0 to 10^12." Line 176.
- "A year has 365 or 366 numbers." Lines 173-174.
- "The days of a year are counted from 1." Lines 191-192 (day d at offset d from the count).
- "percent comes from step 1." Not found (step 1 is not in the file; percent is an input, line 164).
- Bins, "There are 52, numbered i = 0 to 51." Line 199.
- "With bins = eight bin i has the days 7i to 7i + 7, both included." Lines 187-188, 192.
- "There is no day 0, so bin 0 has 7 days and the others 8, and the last day of a bin is also the first of the next." Lines 187 (`larger 1`), 188.
- "With bins = seven it has the days 7i + 1 to 7i + 7." Lines 187, 188, 192.
- "Day 365 and day 366 are in no bin." Lines 188, 199 (bins end at 364).
- Step 2, "W_i is the sum over the days of bin i, over all years." Lines 192, 194-196.
- "With own = 1 the season is one of the years, with own = 0 it is left out." Line 196.
- "A sum does here for the mean, as only the order matters." Not a condition; the definition uses sums (line 192).
- Step 3, "The limit L is the percentile percent of the 52 numbers W_i." Lines 202-215.
- "Put them in order, s_1 ≤ ... ≤ s_52." Lines 202-208 (`placed`, `in_order`).
- rank line, "h = percent · 51 / 100 and k its whole part." Line 213.
- rank line, "L = s_(k+1) + (h - k)(s_(k+2) - s_(k+1)), and s_52 when k = 51." Lines 214-215.
- "It is not rounded." Line 215 (scaled by 100, exact).
- rank step, "L = s_j with j = up(percent · 52 / 100), and at least 1." Line 211 uses 51: see D4. "At least 1": larger 1, line 211.
- Step 4, "The bin of onset is the first i from 18 to 51 with W_i ≥ L." Lines 217-218.
- "If there is none it is 18, and passed is 0." Lines 228, 230 (none: passed 0, correct), but see D6.
- "Otherwise passed is 1." Line 230. Differs when bin 18 reaches L: D6.
- Step 5, "Take the rain of the season on the six days 7i + 1 to 7i + 6: x_1 to x_6." Lines 220-221 (season), 223-224 (day at + d + k).
- "Let j be the first from 1 to 5 with x_(j+1) > x_j." Lines 223-224. The test is ≤, not >: D5.
- "If there is one, rose is 1, and the onset is day 7i + j with day = before, and 7i + j + 1 with day = on." Lines 229-230. Wrong detection: D5.
- "If there is none, rose is 0 and the onset is day 7i + 1." Line 229 (k = 0), 230 (rose 0). Reached only when no k; see D5.
- **Answer.** "i, the day of the year, passed and rose." Line 230.
- "The date is the day of the year in the year of the season ..." Not found (no calendar conversion; the answer is the day number).
- Refused 1 (years 1 to 120, or one with own 0). Line 181.
- Refused 2 (percent 0 to 100). Line 182.
- Refused 3 (365 or 366 numbers per year). Lines 173-174, 183.
- Refused 4 (a number from 0 to 10^12). Lines 176, 184.
- Examples 1 to 7: example 1 (boxes, zones) not found. Example 2 (percentiles with 5 in place of 52) not checkable as written. Example 3 (t = 155, 158, 161, and bins seven): D5 and D6 differ; i = 22 agrees (I computed W and L = 8008). Example 4 (9 on days 1 to 49) gives rose 1 in the definition, against 0 (D5). Example 5 (no rain) differs (D5, D6).

## 4. Passes and trust

Three passes: a first read of the rule and definition, a sentence-by-sentence check against the definition, and a recomputation by hand of the numeric examples (sections 4 to 6), including the D4 and D5 inputs.

Less trusted, since the definitions they depend on are not in this folder:
- Bigint `/` (floor or truncation). D1 for negative halves.
- `Rounding.divide` (used only in `up`, assumed ceiling).
- `Map_spec.byte` (assumed 0 to 255), `Iarray.length`, `Int.Refined.div` and `rem`, and the `far` sentinel for indices out of range.
- The `[@def]`, `@ total` and `[@@decreases]` annotations, read as no-ops.
- `Sums.sum` read as the sum over a ≤ k < b.
- I did not check the window-date claims in section 4 (they are not in the file).
- Hand arithmetic for the W_i and L in section 6 example 3 (1 check, consistent with the rule's i = 22). Other examples were checked once.
