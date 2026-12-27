# Pipeline D: risk of deforestation

The rule in words, for revision `d5cdc25d` of CoRE Stack. Draft of 27 December 2026. A decision that the team or KC has to confirm is marked **CHOICE**. Where two answers are plausible, it is an argument. File names without a folder are in `computing/forest_additionality/`.

The calculation looks at where forest was lost in the past, by the distance to the edge of the forest. It then spreads an amount of future loss over the forest that is left, in the same pattern. The amounts of the pixels add up to that amount.

It is done twice. The **test** learns from the first period and spreads the loss that was seen in the second. The **application** learns from both periods together and spreads the loss that is expected later.

## 1. Numbers

- Every input and result is a whole number. Fractions inside the calculation are exact, and only the steps that say "rounded down" round. Some products do not fit in 63 bits.
- **Distances** are in metres. **Areas** are in square millimetres: 1 ha is 10,000,000,000.
- A pixel is 25 m by 25 m. Its area is `P` = 625,000,000 mm² (0.0625 ha). `P` is also the most that a pixel can lose.
- An amount for a pixel is called its **density**: mm² of forest that it is expected to lose. It is from 0 to `P`.

## 2. Inputs

Three years `T1 < T2 < T3`, with `T3 - T1` at most 100. In CoRE Stack they are five years apart, such as 2005, 2010 and 2015.

**Pixels**, `n` of them, from 1 to 16,777,216. Each has

| | Values |
|---|---|
| `inside` | 1 in the district, 0 outside |
| `division` | 0 to 999, the part of the district |
| `s1`, `s2`, `s3` | state in `T1`, `T2`, `T3`: 1 forest, 0 no forest, -1 not known |
| `d1`, `d2`, `d3` | distance to the edge of the forest in each year, as measured in that year |

For a pixel inside, and for each year:

- forest: the distance is from 25 to 100,000. A forest pixel is at least one pixel away from its nearest pixel without forest;
- no forest: the distance is 0;
- not known: the distance is not read.

For a pixel outside, only `inside` is read. The other values can be anything. The order of the pixels does not change any figure.

**Arguments.**

| | Values | The code |
|---|---|---|
| `gap` | what to do with a class that has no rate, step 6: 0 refuse, 1 the nearest class, 2 the next higher class | close to 2, see step 6 |
| `ahead` | 1 to 100, the years over which the expected loss is spread, step 7 | 1 |

> **CHOICE, land cover that is not known.** A pixel that is not known in a year takes no part in a step that needs this year. The code has no such state: a fill value of the land cover becomes "no forest" (`GEE_Manager.py:145`, `195`), so forest with a gap in the later year counts as lost. In Chintamani's district the four maps have no gap.

## 3. Losses

For a period from year `a` to year `b`, with states `sa` and `sb`:

- a pixel is **counted** if it is inside, `sa` = 1, and `sb` is 0 or 1;
- a pixel is **lost** if it is counted and `sb` = 0.

There are three periods: `T1` to `T2`, `T1` to `T3`, and `T2` to `T3`. A pixel that was lost by `T2` and is forest again in `T3` is lost in the first period and not in the second. One that was not forest in `T1` is counted in neither of the first two. A gain of forest is not used.

## 4. The threshold

`N` is the distance beyond which loss is negligible. It is calculated once, and every later step uses the same.

Take `d1` of all pixels lost from `T1` to `T3`. If there are none, there is no threshold and the calculation is refused (section 8).

1. `m` is the smallest of these distances.
2. Bin `k` (0, 1, 2, ...) holds the distances from `m + 25k` up to, but not including, `m + 25(k+1)`.
3. `k` is the first bin for which the losses in bins 0 to `k` are at least 99.5% of all: `1000 × losses up to k ≥ 995 × all losses`.
4. `N = m + 25k + 12`: the middle of the bin, rounded down.

> **CHOICE, bins.** They start at the smallest distance, as in the code (`VulnerabilityMap.py:60`), and not at 0 or 25. The code uses `numpy.histogram`, whose last bin also takes its upper end. So when the largest distance is exactly `m + 25j` with `j ≥ 1`, the code puts it in the bin below, and `N` can be 25 m smaller. When all distances are equal, the code stops with an error. Here every bin is the same.

> **CHOICE, which losses.** The losses are those of the whole time, also for the test. The guide in the checkout says that VT0007 asks for this. The test then uses a little of what it is tested on.

`N` is at least 37, as `m` is at least 25.

## 5. Classes of distance

A forest pixel gets a class from 1, far from the edge, to 30, at the edge. Between `N` and 25 m there are 29 classes, and each limit is the same fraction of the one before.

The limit number `i`, for `i` = 0 to 29, is `N × (25/N)^(i/29)`. Limit 0 is `N` and limit 29 is 25. The others are not whole numbers, but a whole distance `d` can be compared exactly:

    d is at or above limit i   exactly when   d^29 ≥ N^(29-i) × 25^i

The **class of d**, for `d ≥ 25`:

- 1 if `d ≥ N`;
- otherwise `i + 1`, where `i` is the smallest number from 1 to 29 with `d` at or above limit `i`.

So class `i + 1` holds the distances from limit `i` up to, but not including, limit `i - 1`. For `i` = 29 the condition is `d ≥ 25`, so there is always a class. The class never grows with the distance. A pixel without forest has no class.

It is enough to know, for each `i`, the smallest whole distance at or above limit `i`. For `N` = 137 these are, from `i` = 1: 130, 122, 115, 109, 103, 97, 91, 86, 81, 77, 72, 68, 64, 61, 57, 54, 51, 48, 45, 43, 40, 38, 36, 34, 32, 30, 29, 27, 25.

> **CHOICE, distances in whole metres.** The code cuts a distance to whole metres before it is classified (35.36 becomes 35). The rule takes such whole numbers as input. The alternative is to compare the exact distance, which is 25 times a square root.

Many classes are empty. On a grid of 25 m the first distances are 25, 35, 50, 55, 70 and 75 m, and the classes near the edge are 1 or 2 m wide. With `N` = 137 only 14 of the 30 classes occur in Chintamani's district.

## 6. Rates

**Region.** A forest pixel inside belongs to the region (class, division). Two pixels are in the same region when both are equal.

**Fitted table.** Take the period that is learnt from. Every counted pixel belongs to the region of its class by `d1` and `N`, and its division. For each region:

- `A` is the number of counted pixels, `L` the number of lost ones;
- its rate is `L / A`, an exact fraction from 0 to 1.

A region is in the table exactly when `A` is at least 1. `L` can be 0, and the rate is then 0. This is not the same as having no rate.

**Regions of the prediction.** The pixels that can lose forest are those inside that are forest at the start of the prediction: `s2` = 1 for the test, `s3` = 1 for the application. Their region comes from the distance in that same year (`d2` or `d3`), the same `N`, and the division.

**The rate of such a region (c, g):**

1. If the region is in the fitted table, its rate.
2. Otherwise, if class `c` is in the table in any division: the sum of `L` over all divisions with class `c`, divided by the sum of `A` over them.
3. Otherwise by `gap`, with the classes that are in the table in any division:
   - `gap` = 0: no rate. The stage is refused.
   - `gap` = 1: the class nearest to `c`, and of two equally near the higher one.
   - `gap` = 2: the nearest class above `c`, or the nearest below it when there is none above.

   The rate is that of the class found, taken over all divisions as in 2.
4. If the table is empty: no rate, for every `gap`. The stage is refused.

> **CHOICE, a class without a rate.** Step 2 is what the code means to do (`AllocationTool.py:484-534`), but its result is not used. In effect the code gives the next region of the table in the order of `class × 1000 + division`, and stops with an error when there is none (issue 237). A run of CoRE Stack has one division, the whole district, so step 2 never helps there. The team has not yet said which rate such a class should get. A rate of 0 is not offered, as it would call forest safe for lack of data.

> **CHOICE, rates are not rounded.** The code uses floating point.

## 7. Spreading the amount

**The amount to spread, `T`, in mm²:**

- test: `P ×` the number of pixels lost from `T2` to `T3`;
- application: `P × ahead ×` the number of pixels lost from `T1` to `T3`, divided by `T3 - T1`, rounded down.

> **CHOICE, one year or several.** The code spreads the loss of one year, so a pixel can lose its whole area in one year. The guide in the checkout says that a baseline is valid for six years. Six times a map of one year can take more than its area from a pixel. With `ahead` = 6 the limit holds for the six years together.

> **CHOICE, only losses inside.** The code adds up the losses of the whole map (`AllocationTool.py:252`, `FinalClass.py:303`). In its own maps nothing is forest outside the district, so it makes no difference there.

Let the prediction have regions `r`, each with `n_r ≥ 1` pixels and the rate `f_r`. The **room** is `P ×` the number of pixels whose rate is above 0.

- If `T` is more than the room, the stage is refused.
- If `T` is 0, every density is 0.
- Otherwise there is one number `x > 0` such that the exact densities `min(P, x × f_r)` add up to `T` over all pixels. The **density** of every pixel of region `r` is `min(P, x × f_r)`, rounded down.

These exact densities are unique. When `T` equals the room, any large enough `x` does, and every pixel with a rate above 0 gets `P`.

*Another way to say it.* Let `F` be the regions that are full, with density `P`. The others share what is left, `R = T - P × (pixels in F)`, in proportion to their rates. With `S` the sum of `n_r × f_r` over the regions outside `F`, their density is `R × f_r / S`, rounded down. `F` is right when the same quotient `R × f_r / S` is at most `P` for every region outside `F` and at least `P` for every region inside it. When no region outside `F` has a rate above 0, `S` is 0, and `F` is right only if `R` is 0.

*How to find `F`.* Start with no full region. Work out `R` and `S`. Every region outside `F` with `f_r > 0` and `R × f_r ≥ P × S` joins `F`. Repeat until none joins. A region that is full stays full, so this ends after at most as many rounds as there are regions.

**What is kept.** The sum of the densities over all pixels is at most `T`, and less than one mm² for each pixel is missing. The result says how much: `rest = T - sum`. So `0 ≤ rest`, and `rest` is 0 or smaller than the number of pixels that can lose forest. In a district of a million forest pixels it is less than 0.0001 ha. All pixels of a region have the same density, so the rest is not handed out.

> **CHOICE, the end of the scaling.** The code scales all densities by `T / sum`, cuts them at `P`, and repeats this until the sum is within 0.001% of `T`, but at most four times. The rule gives the limit that this goes to. With the default of four rounds the code almost never gets there once a pixel is full (see [faults.md](faults.md)), and then it writes no map.

> **CHOICE, pixels with a rate of 0.** They get nothing, even when there is no room elsewhere, and then the stage is refused. The alternative is to spread what is left over them equally.

## 8. Results, and what is refused

**Status of the whole calculation:**

| | | Given besides |
|---|---|---|
| 1 | an input is outside section 2 | nothing |
| 2 | no pixel was lost from `T1` to `T3`, so there is no threshold | nothing |
| 0 | otherwise | `N`, and the two stages |

The first that applies is given. A loss from `T1` to `T2` or from `T2` to `T3` alone does not help against 2: a pixel lost and grown again is no loss from `T1` to `T3`.

**Each stage**, test and application, has a status of its own. One can be refused and the other not.

| | |
|---|---|
| 3 | a region of the prediction has no rate |
| 4 | `T` is more than the room |
| 0 | otherwise |

The first that applies is given. A stage always gives its fitted table (class, division, `L`, `A`), the regions of its prediction with their number of pixels, and `T`. Both lists are in the order of class, then division, both rising.

With status 0 it also gives for each region of the prediction the class from which its rate came, the `L` and `A` of this rate (as summed in step 6, not reduced), and its density; for each pixel its density; and `rest`. The density of a pixel is

- the density of its region, if it is inside and forest at the start of the prediction;
- 0, if it is inside and not forest then;
- -1, if it is outside, or its state then is not known.

With status 3 or 4 there are no densities, no origin of the rates and no `rest`. No old or partial map takes their place.

A stage with no pixel that can lose forest has no regions. If `T` is 0 its status is 0, otherwise 4.

## 9. Examples

`P` = 625,000,000. Densities are in mm².

**Losses and gaps.** One division, pixels inside, period `T1` to `T3`.

| | `s1` | `s3` | Counted | Lost |
|---|---|---|---|---|
| 1 | 1 | 0 | yes | yes |
| 2 | 1 | 1 | yes | no |
| 3 | 1 | -1 | no | no |
| 4 | -1 | 0 | no | no |
| 5 | 0 | 1 | no | no |

**Threshold.**

| | Distances of the lost pixels | | `N` |
|---|---|---|---|
| 6 | none | | refused, status 2 |
| 7 | 40, 40, 40 | bin 0 has all | 52 |
| 8 | 199 × 25, 1 × 50 | bin 0 has 99.5% exactly, which is enough | 37 |
| 9 | 198 × 25, 2 × 50 | bin 0 has 99.0% | 62 |
| 10 | 90 × 25, 9 × 50, 1 × 100 | bins 0 and 1 have 99%, bin 2 is empty | 112 |
| 11 | 35 × 25, 164 × 50, 1 × 80 | bins 0 and 1 have 99.5% exactly | 62 |

For 9 the code gives 37 and for 10 it gives 87, as 50 and 100 are the last upper end. For 11 it gives 87, as its sum in floating point is just below 0.995.

**Classes.**

| | `N` | Distance and class |
|---|---|---|
| 12 | 137 | 25: 30, 26: 30, 35: 25, 50: 19, 55: 17, 100: 7, 129: 3, 130: 2, 136: 2, 137: 1, 138: 1 |
| 13 | 1000 | 25: 30, 35: 28, 50: 25, 55: 24, 70: 22, 100: 20, 125: 18, 999: 2, 1000: 1, 5000: 1 |
| 14 | 37 | 25: 30, 26: 28, 30: 17, 35: 6, 36: 4, 37: 1 |

In 14 the limits are less than 1 m apart, so several classes hold no whole distance.

**Rates.** Fitted table as `L / A`: (5, 1) 1 / 10, (5, 2) 3 / 30, (9, 1) 8 / 10.

| | Region | `gap` 0 | `gap` 1 | `gap` 2 |
|---|---|---|---|---|
| 15 | (5, 3) | 4 / 40 | 4 / 40 | 4 / 40 |
| 16 | (6, 1) | refused | 4 / 40, from class 5 | 8 / 10, from class 9 |
| 17 | (7, 1) | refused | 8 / 10, a tie, so the higher class | 8 / 10 |
| 18 | (3, 1) | refused | 4 / 40 | 4 / 40 |
| 19 | (12, 1) | refused | 8 / 10 | 8 / 10, from below |

**Spreading.** Regions with their pixels and rates.

| | Regions | `T` | Densities | `rest` |
|---|---|---|---|---|
| 20 | 10 at 1/10, 10 at 5/10 | 2,000,000,000 | 33,333,333 and 166,666,666 | 10 |
| 21 | the same | 7,500,000,000 | 125,000,000 and `P`: the second is just full | 0 |
| 22 | the same | 8,000,000,000 | 175,000,000 and `P`: 1,750,000,000 is left for the first | 0 |
| 23 | the same | 12,500,000,000 | `P` and `P`: all the room | 0 |
| 24 | the same | 12,500,000,001 | refused, status 4 | |
| 25 | 10 at 0/10, 10 at 5/10 | 7,000,000,000 | refused: the room is 6,250,000,000 | |
| 26 | 10 at 0/10, 10 at 0/10 | 0 | 0 and 0 | 0 |
| 27 | 10 each at 1/100, 3/100, 1/10, 5/10 | 22,000,000,000 | 325,000,000 and three times `P` | 0 |
| 28 | 3 at 1/3, 4 at 2/7 | 1,000,000,000 | 155,555,555 and 133,333,333 | 3 |

In 27 the first round fills only the region at 5/10, and the second the one at 1/10. Then 9,500,000,000 is left for the first two, in proportion 1 to 3. The region at 3/100 would get 712,500,000, so the third round fills it as well.

**The amount.** 29: 7 pixels lost from `T1` to `T3`, `T3 - T1` = 3, `ahead` = 1: `T` = 7 × 625,000,000 / 3 = 1,458,333,333, rounded down.

**A small map, application.** 30: twelve pixels inside, one division (1), `T3 - T1` = 10, `ahead` = 1.

| Pixel | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `s1` | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 0 | 0 |
| `d1` | 25 | 25 | 25 | 25 | 50 | 50 | 50 | 50 | 100 | 100 | 0 | 0 |
| `s3` | 0 | 0 | 1 | 1 | 0 | 1 | 1 | 1 | 1 | 1 | 0 | 1 |
| `d3` | 0 | 0 | 25 | 25 | 0 | 25 | 50 | 50 | 75 | 100 | 0 | 25 |
| class in `T1` | 30 | 30 | 30 | 30 | 8 | 8 | 8 | 8 | 1 | 1 | | |
| class in `T3` | | | 30 | 30 | | 30 | 8 | 8 | 1 | 1 | | 30 |
| density | 0 | 0 | 37,500,000 | 37,500,000 | 0 | 37,500,000 | 18,750,000 | 18,750,000 | 0 | 0 | 0 | 37,500,000 |

Lost at 25, 25 and 50 m, so `m` = 25, bin 1 is the first with 99.5%, and `N` = 62. Table: class 1 has 0 / 2, class 8 has 1 / 4, class 30 has 2 / 4. `T` = 3 × `P` / 10 = 187,500,000, and `rest` = 0. Pixel 12 was not forest in `T1`. It is not counted in the table, but it is forest in `T3` and can be lost.

Were pixel 9 not known in `T3`, its density would be -1, and class 1 would have 0 / 1. The other figures would not change.

## Points that were left open

The second program was written from the words alone, and its author listed where they left room. These readings are part of the rule. They were settled on 27 December 2026, before any proof of this pipeline.

1. Status 3 comes before `T`: a region without a rate refuses the stage even if there is nothing to spread.
2. A stage without a region has status 0 or 4, by `T`.
3. No pixel inside at all is allowed and gives status 2.
4. Years are any whole numbers. Only their order and `T3 - T1` are limited.
5. A distance where the state is not known, and everything but `inside` for a pixel outside, is never read. Any value passes.
6. For steps 1 and 2 the class from which a rate comes is the class itself.
