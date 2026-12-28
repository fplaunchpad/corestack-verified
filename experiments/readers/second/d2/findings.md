# Findings: does definition.txt say what rule.md says?

Read by hand only: TASK.md, files.md, rule.md, definition.txt. Nothing else was opened. No program was written or run. Line numbers are those of definition.txt (`cat -n`). The definition uses Bigint, Int.Refined, Rounding, Iarray, Map_spec and a top-level dispatcher, none of which are in this folder. I took their meaning from their names.

## 1. Places where the definition differs from the rule

**A. Class 0 boundary (line 145).** Rule section 5: class 0 is `q ≥ -19`. Definition: `-19Z * q.bottom < q.top`, so q = -19 exactly falls through to class 1. Both `manual` and `older` are affected.
- Input: header `4 0 0 0 1 1 2 28`, weight `1`, season `81` then 27 zeros, past year `100` then 27 zeros.
- Rule: `-1900 0 -1900 100`. Definition: `-1900 1 -1900 100`. Rule example 1 ("Rain 81: -1,900, class 0") says 0.
- Confidence: 95%.

**B. Rounding of the answer (line 140).** Rule section 1 and section 4: nearest, i.e. the largest integer at most v + 1/2, so 2.5 gives 3. Definition: `(100Z * q.top) / q.bottom`, which is floor or truncation, not nearest.
- Input: header `4 0 0 0 1 1 2 28`, weight `1`, season `4001` then 27 zeros, past year `4000` then 27 zeros. Here 100q = 2.5.
- Rule: `3 0 100 4000`. Definition: `2 0 100 4000`. The answer is 2 under either floor or truncation, so the result does not depend on the Bigint `/` convention.
- Confidence: 88%. The Bigint `/` semantics are not visible, but this witness is positive and gives 2 either way.

**C. `ratios` with `skip` (lines 137-138).** Rule section 4: with `skip`, missing cells are dropped from the weighted mean; it is missing only if none remain. Definition: `of_ratios (strict : bool)` never reads `strict`. Any missing cell sets `hole` and the answer is Missing in both modes.
- Input: header `4 1 0 0 1 2 2 28`, weights `1 1`. Cell 1: season `100` then zeros, past year `100` then zeros. Cell 2: season `-1` then zeros, past year `300` then zeros.
- Rule (rule example 6, "ratios with skip: 0"): q = 0 from cell 1 alone, so `0 0`. Definition: `-1000000 -1 0 0`.
- Confidence: 95%.

**D. `passed` when the onset bin is 18 (line 230).** Rule step 4: `passed` is 1 whenever a bin from 18 on reaches L, and 0 only when none does. Definition: `(if i = 18 then 0Z else 1Z)`, so bin 18 reached gives 0.
- Input: section 6 header `6 50 0 0 0 1 1 1`, one list of 365 zeros (year 1981, own 1). L = 0 and bin 18 reaches it.
- Rule (rule example 5): `18 127 1 0`. Definition: `18 127 0 0`.
- Confidence: 95%.

**E. Rise test is `≤`, not `>` (line 224).** Rule step 5: first j with x_(j+1) > x_j, strictly. Definition: `if num b (at+(d+k)) ≤ num b (at+(d+k+1)) then k`, so equal neighbours count as a rise.
- Input: section 6 header `6 75 0 0 0 1 2 2`, two lists. 1981: `1100` on days 154-161, `1000` on 162-300, else 0. 1982: `1` on days 158-300, else 0. Bins 'eight', 'before', own 1.
- Rule (rule example 3, t = 158): `22 157 1 1`. Definition: `22 155 1 1`. The first pair of season days (155, 156) is 0, 0, which the definition counts as a rise.
- The same cause gives rule example 3 with t = 155 (rule: day 155, rose 0; definition: rose 1) and t = 161 (rule: rose 0; definition: rose 1).
- Confidence: 92%. I took i = 22 from the rule example and did not recompute the bin sums W.

**F. `rank = step` uses 51, not 52 (line 211).** Rule step 3: j = up(percent · 52 / 100), at least 1. Definition: `up (51 * j.percent) 100`. The two differ at percent 100: rule gives j = 52 (maximum), definition gives j = 51.
- Input: section 6 header `6 100 1 0 0 1 1 1`, one list of 365 numbers with `5` on day 360 and zeros elsewhere. W_51 = 5 and all other W_i = 0.
- Rule: L = s_52 = 5, so i = 51 (and the rise then gives day 359, rose 1). Definition: L = s_51 = 0, so i = 18.
- Confidence: 92%.

**G. Header first number not checked (lines 59-60, 169-170).** Rule section 1, Refusals paragraph (rule line 13): "another first number" is refused as 0. Neither `fits` checks `num b 0` = 4 or = 6. If the dispatcher is outside this folder, this is not a mismatch.
- Confidence that this is a mismatch in these files: 60%.

Everything else in sections 4-6 matched the rule as far as I could read it, including the weight cancellation, the `N = 0` rule, the four-week sums, the 52-bin layout, bin 0 having 7 days, the `up` definition for rank 'line', the refusal order and the refusal codes.

## 2. Where the rule leaves something open and the definition decides

- **Lists not equal to years (section 6).** Rule refusal list gives 0 for a file that does not fit and no code for a count of lists that differs from the number of years. Definition (line 183) refuses it as 3, *Days*.
- **`percent` "comes from step 1" (section 6, line 61).** The rule has no step 1. Definition takes `percent` from the header (line 164).
- **Season in section 6.** Definition uses the last year as the season (lines 220, 196). Rule section 7.9 says the same, so this is consistent.
- **Only one year with `own` 0 (section 6).** Refused as 1 (line 181). The rule says this.
- **Lists and past years for section 4.** Definition requires years = P + 1 and days = 28 (line 67). The rule implies this but does not state the check as a refusal reason when a cell has the wrong number of years; that case falls under `fits` (0) in the definition.
- **Bin 18 floor.** The definition searches from 18 (line 218). Rule step 4 says the same.
- **Division by zero in `hundredths`.** Definition returns -1,000,000 when the denominator is 0 (line 140). Rule section 4 says missing when N = 0, which is consistent.

## 3. Sentences of rule sections 4 to 6 and the matching line

Section 4 (rule lines 17-32):
- window of 28 days, four weeks of seven: 83
- window w from 19 to 40, starts 7(w-19) after 7 May, same dates each year: not found (caller input, not checked)
- one season and one or more past years: 67, 86-87
- list of cells with weight: 81, 105
- 28 daily numbers per cell and year: 83-84, 87
- single cell has one line, weight has no effect: not found as a statement; holds by cancellation at 105, 108, 115
- which past years, all from 1981: not found (caller choice; 1981 appears only in section 6)
- each year given once: 84
- step 1 season sum, missing when one day missing: 72, 83
- step 1 normal is the mean over past years of the same sum: 75-76, 108
- step 1 normal missing when one day of one year is missing: 76, 105
- step 2 mean of cells by weight: 105, 108
- skip: 105
- missing when there are none: 108
- strict: missing when one cell is: 108
- normal goes by the same words on its own: 107, 119, 121
- step 3 A is sum of four weeks, N of four normals: 118-119, 125
- each missing when one week is: 110-111, 119, 124
- step 4 q = 100(A - N)/N: 115
- missing when A or N missing or N = 0: 114-116
- ratios: each cell's q by steps 1, 3, 4: 126
- ratios: mean by weight of the q that are not missing: 129-138 (MISMATCH with skip, see 1C)
- ratios: missing when none, or with strict when one is: 138 (strict part not separately checked; see 1C)
- answer: nearest whole number to 100q: 140 (MISMATCH, see 1B)
- -1,000,000 when q missing: 140
- section 5 takes the exact q: 152-156
- refusal 1, years 1 to 120: 65
- refusal 2, cells 1 to 100,000 and weight 1 to 1,000,000: 66
- refusal 3, days 28 per cell and year: 67
- refusal 4, rain -1 to 2,000,000: 68
- refusals in order, first that holds, no figures: 63-69
- missing rain not a reason except in section 6: 68

Section 5 (rule lines 37-44):
- table rows: 142-145 (row -1 at 144; row 0 at 145 MISMATCH at boundary -19; row 1 at 145; row 2 at 145)
- decided on exact q, not rounded: 142-145
- no class for too much rain: 145
- with manual, class 2 is scanty of drought_spec: not found (cross-reference; class 2 under manual is the else branch at 145)

Section 6 (rule lines 59-71):
- tehsil box and Earth Engine layers: not found (context)
- years 1981 to season without gap: 173, 176, 220
- each year 365 or 366 numbers: 173
- days counted from 1: 196 (day d at prefix + d)
- values from 0 to 10^12: 176
- percent comes from step 1: not found (see 2)
- 52 bins, i = 0 to 51: 199
- eight bins: 187, 188
- seven bins: 187
- no day 0, bin 0 has 7 days: 187
- last day of a bin is first of the next: 187-188
- days 365 and 366 in no bin: implied by 199 (bins end at 364)
- W_i sum over days of bin i over all years: 192, 196
- own = 1 season is one year; own = 0 left out: 196
- percentile L, sorted s_1..s_52: 208, 210
- rank line: h, k, interpolation, s_52 when k = 51: 213-215
- line is not rounded: 215
- rank step: j = up(percent · 52/100), at least 1: 211 (MISMATCH, see 1F)
- bin of onset: first i from 18 to 51 with W_i ≥ L: 217-218
- none gives 18 and passed 0: 227-230
- otherwise passed is 1: 230 (MISMATCH when i = 18, see 1D)
- six days 7i+1 to 7i+6: 224
- first j from 1 to 5 with x_(j+1) > x_j: 224 (MISMATCH, see 1E)
- rose 1, onset day 7i+j (before) or 7i+j+1 (on): 229
- none gives rose 0, day 7i+1: 224, 229
- answer i, day, passed, rose: 230
- date is one day earlier in a leap year: not found (interpretation, not checked)
- refusal 1, years 1 to 120 or one with own 0: 181
- refusal 2, percent 0 to 100: 182
- refusal 3, year without 365 numbers or 366 in a leap year: 173, 183
- refusal 4, values 0 to 10^12, missing day refused: 176, 184

## 4. Passes and trust

- I made one full read of all four files, then a second pass over sections 4 to 6 of the definition, checking each rule sentence against the code and rechecking every mismatch with a hand-worked input.
- I would not trust my reading of: the Bigint `/` direction (1B), the Int.Refined, Rounding, Iarray and Map_spec helpers, the byte decoding in `num` (taken as read), the top-level dispatcher (G), my exact output for witness E (I took i = 22 from the rule and did not recompute the bin sums), and my hand arithmetic in witnesses D, E and F.
- Main points: A, C, D and F are clear mismatches with the rule's own worked examples (A, C, D, E match rule examples 1, 6, 5 and 3). B and G are less certain. E was the hardest to see because `≤` and `>` look alike on a page.
