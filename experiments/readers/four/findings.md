# Findings

By reading alone; nothing was run. Line numbers are those of definition.txt, the first line being 1. Only rule.md, files.md and definition.txt were opened.

## 1. Where the definition differs from the rule

**1.1 The deviation is not rounded to the nearest. Line 140, `(100Z * q.top) / q.bottom`.**
Rule: "The nearest whole number to 100 q", with nearest "the largest whole number that is at most v + 1/2". No half is added.
Input: one cell of weight 1, one past year, all rain on the first day, normal 3, rain 5. q = 200/3, 100 q = 6666.67.
Rule `6667 0 200 3`, definition `6666 0 200 3`. The example holds whether `/` goes down or towards 0. 98%.

**1.2 q = -19 is given class 1. Line 145, `-19Z * q.bottom < q.top`.**
Rule: "0, normal: q ≥ -19". The definition has q > -19. Both `limits` are affected.
Input: normal 100, rain 81 (example 1 of the rule).
Rule `-1900 0 -1900 100`, definition `-1900 1 -1900 100`. 99%.

**1.3 `ratios` with `skip` acts as `strict`. Line 138, `m.weighed <= 0Z || m.hole`.**
Rule: "The result is the mean by weight of the q that are not missing. It is missing when there are none, or with `strict` when one is." The argument `strict` of line 137 is never used; line 108 has `strict && t.gap`.
Input: `ratios`, `skip`, two cells of weight 1, normals 100 and 300, rain 100 and 0, the second cell with -1 on the first day of the season (example 6 of the rule).
Rule: q = 0, so deviation 0, class 0. Definition: `-1000000 -1 0 0`. 99%.

**1.4 `rank` = `step` uses 51 in place of 52. Line 211, `up (51 * j.percent) 100`.**
Rule: "`L` = s_j with j = up(`percent` · 52 / 100)".
Input: one year (1981), `own` 1, `percent` 100, `step`, `seven`, `before`. Rain 6, 5, 4, 3, 2, 1 on days 141 to 146, and 7, 6, 5, 4, 3, 2 on days 148 to 153, else 0. So W_20 = 21, W_21 = 27, the others 0.
Rule: j = 52, L = 27, `21 148 1 0`. Definition: j = 51, L = 21, bin 20, `20 141 1 0`. (The rain falls within each bin, so 1.5 plays no part, and the bin is not 18, so 1.6 plays none.) Not every percent differs: 50 and 75 give the same j. 99%.

**1.5 Two equal days count as a rise. Line 224, `num b (at + (d + k)) <= num b (at + (d + k + 1))`.**
Rule: "the first from 1 to 5 with x_(j+1) > x_j". The definition has x_(j+1) ≥ x_j.
Input: example 3 of the rule with t = 158, `before`. The six days are 0, 0, 0, 1, 1, 1.
Rule `22 157 1 1`, definition `22 155 1 1`. With t = 155 (1 on all six) the rule has `22 155 1 0`, the definition `22 155 1 1`. 99%.

**1.6 `passed` is 0 also when bin 18 does reach the limit. Line 230, `if i = 18 then 0Z else 1Z`.**
Rule: "If there is none it is 18, and `passed` is 0. Otherwise `passed` is 1." The test should be on `first < 0`, as in line 228.
Input: one year, `own` 1, `percent` 100, `line`, `eight`, `before`, rain 6, 5, 4, 3, 2, 1 on days 127 to 132, else 0. W_18 = 21 = L.
Rule `18 127 1 0`, definition `18 127 0 0`. 99%.

Examples of the rule that the definition fails: sections 4 and 5, example 1 (rain 81) and example 6 (`ratios`, `skip`); example 3 too if `/` goes towards 0 (-5,999), but not if it goes down. Section 6, example 3 (each t), example 4 (`rose` is 1, not 0), example 5 (gives `18 127 0 1`, not `18 127 1 0`).

## 2. What the rule leaves open and the definition decides

- **The first number.** Neither `fits` (59-61, 169-170) looks at `num b 0`. files.md says another first number is refusal 0. I take it that a caller not shown here picks the section by it. If not, this is a further difference.
- **Years of section 6** (173, 176, 196, 221). The first list is taken as 1981 and each next one a year on, the last being the season. The file holds no years, so this follows "from 1981 to the season without a gap", but it cannot be checked by the program.
- **How many years and how many lists disagree** (183): refusal 3. How many lists for a cell is not P + 1 (67): refusal 3 also. The rule's reasons speak only of the numbers in a year.
- **A negative number of cells, lists or days** (60): refusal 0, not 2 or 3.
- **Whole numbers beyond 62 bits** (13-20) are read as -2^62. They end up outside every permitted range.
- **The exact q in the answer** (115, 138, 148) is not in lowest terms. Its numerator and denominator are fixed by the way of computing; files.md permits this.
- **`own` = 0** (196, 220): only the bins leave the season out; the day is still sought in the season. This is the natural reading of step 5.
- **Equal numbers in the order** (202-208): the k-th smallest counting repeats, as s_1 ≤ ... ≤ s_52 suggests.
- **Which years, which window**: left to the caller, as the rule says.
- **`/` on negative Bigint** (140): I cannot see whether it goes down or towards 0.

## 3. Sentences of sections 4 to 6

### Section 4
| Sentence | Line |
|---|---|
| A window of 28 days, four weeks of seven | 67, 83-84 |
| Window w, 19 to 40, starts 7(w - 19) days after 7 May | not found (caller) |
| The same dates in every year | not found (caller) |
| One season and one or more past years | 65, 83-84 |
| Rain cells with their weight | 66, 83, 87 |
| 28 daily numbers of the season and each past year | 58, 67, 83-84, 87 |
| A single cell: weight has no effect | follows from 105, 108, 136, 138 |
| Which past years: 1981 to the year before | not found (caller) |
| Uses each year it is given once | 75-76 |
| 1. Rain of the season is the sum of seven days, missing when one is | 71-72, 83 |
| 1. The normal is the mean over all past years of that sum | 75-76, 84; divided at 108 and 125 |
| 1. Missing when one day of one year is | 72, 76 |
| 2. Mean of the cells by weight | 99-108 |
| 2. `skip`: over the cells where it is not missing | 105 |
| 2. Missing when there are none | 108 |
| 2. `strict`: missing when one cell is | 108 |
| 2. The normal by the same words on its own | 104, 121 |
| 3. A and N are sums of four weeks | 119 |
| 3. Missing when one week is | 111 |
| 4. q = 100 (A - N) / N | 115 |
| 4. Missing when A or N is, or N = 0 | 115-116 |
| `ratios`: q for each cell by steps 1, 3 and 4 | 123-126 |
| `ratios`: mean by weight of the q not missing | 129-138; **differs, 1.3** |
| `ratios`: missing when none, or with `strict` when one is | 138; **differs, 1.3** |
| Nearest whole number to 100 q, or -1,000,000 | 140; **differs, 1.1** |
| Section 5 takes the exact q | 143-148 |
| Refused 1, Years | 65 |
| Refused 2, Cells | 66 |
| Refused 3, Days | 67 |
| Refused 4, Values | 68 |

### Section 5
| Sentence | Line |
|---|---|
| -1: q is missing | 144 |
| 0: q ≥ -19 | 145; **differs, 1.2** |
| 1, `manual`: -60 < q < -19 | 145; lower end right, upper end **differs, 1.2** |
| 1, `older`: -59 ≤ q < -19 | 145; lower end right, upper end **differs, 1.2** |
| 2, `manual`: q ≤ -60 | 145 |
| 2, `older`: q < -59 | 145 |
| Decided on the exact q | 145 |
| No class for too much rain | 145 |
| Class 2 is `scanty` of native/drought | not found (another file, not opened) |

### Section 6
| Sentence | Line |
|---|---|
| One date for a whole tehsil, from a large box | not found (step 1 is not in the material) |
| It is the rule of the Earth Engine layers | not found (background) |
| Years from 1981 to the season without a gap | 173, 176, 196, 221 |
| Rain from 0 to 10^12 | 176, 184 |
| A year has 365 or 366 numbers | 41, 173 |
| Days counted from 1 | 191 |
| `percent` comes from step 1 | 164 (read from the file) |
| 1. 52 bins, 0 to 51 | 199 |
| 1. `eight`: 7i to 7i + 7 | 187-188, 192 |
| 1. No day 0, bin 0 has 7 days, shared day | 187 (`larger 1`), 188 |
| 1. `seven`: 7i + 1 to 7i + 7 | 187-188 |
| 1. Days 365 and 366 in no bin | 188 with 199 (last day 364) |
| 2. W_i is the sum over the days, all years | 192-197 |
| 2. `own` | 196 |
| 2. A sum does for the mean | 194-197 (no division) |
| 3. L is a percentile of the 52 numbers | 210-215 |
| 3. In order, s_1 to s_52 | 202-208 |
| 3. `line`: h, k and L | 213-215 (all times 100) |
| 3. s_52 when k = 51 | 214 |
| 3. Not rounded | 215, 218 |
| 3. `step`: j = up(percent · 52 / 100), at least 1 | 211; **differs, 1.4** |
| 4. First i from 18 to 51 with W_i ≥ L | 217-218, 236 |
| 4. If none, 18 | 228, 237 |
| 4. `passed` 0 if none, otherwise 1 | 230; **differs, 1.6** |
| 5. Season's days 7i + 1 to 7i + 6 | 220, 224, 237 |
| 5. First j from 1 to 5 with x_(j+1) > x_j | 224; **differs, 1.5** |
| 5. `rose` 1; day 7i + j or 7i + j + 1 | 229-230 |
| 5. None: `rose` 0, day 7i + 1 | 229-230 |
| Answer: i, day, `passed`, `rose` | 230 |
| The date, a day earlier in a leap year | not found (only the day of the year is given out) |
| Refused 1, Years | 181 |
| Refused 2, Percent | 182 |
| Refused 3, Days | 183, 172-173 |
| Refused 4, Values, a missing day too | 184, 175-176 |

## 4. Passes, and what I would not trust

Two passes: one from top to bottom against the rule, and one over the places in the file, the offsets, the ends of each range and the rule's own examples. All six differences showed in the first pass; the second gave the inputs.

I trust my reading least in these parts:
- `/` on Bigint for negative numbers (140), which is not defined here. It does not affect 1.1.
- The places in the file (83-87, 166-167, 191, 220). I checked them by hand, but an error of one there is easy to miss.
- The fractions of `mix` (136) and `deviation` (115), checked by algebra and not on many numbers.
- `placed` (204-207), which picks the k-th smallest in an indirect way.
- `Rounding.divide`, `Map_spec.byte` and `Int.Refined.div` and `rem`, taken to mean what their names say.
- Who looks at the first number of the file (section 2).
