# How rain, fire, wind and drought stress a forest

The rule in words, for revision `d5cdc25d` of CoRE Stack. Draft of 28 December 2026. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible, it is an argument. What is left out is in [boundary.md](boundary.md).

The unit is one pixel of 30 m with its history of years. The rule finds the years in which it was forest and was hit by a hazard. It compares the greenness of such a year, and of the next one, with the greenness of normal years. The last step adds up the pixels of a watershed. Two short rules stand beside it: rain minus evapotranspiration (section 7), which feeds the drought index, and the fire figures (section 8).

## 1. Numbers

- Every input and result is a whole number. **`M` = -1,000,000,000,000 means missing.** No other value can be equal to it.
- `R(a, b)`, for b > 0, is a / b rounded to the nearest whole number, a half up: the largest whole number that is at most a / b + 1/2. R(1, 2) = 1. For a real number x, R(x) is the largest whole number that is at most x + 1/2, so R(-1.5) = -1.
- **A year** is a crop year, from July to June. The years of a pixel are numbered 1 to `Y`. In the code year 1 is 2004-05.

## 2. Inputs of a pixel

| Input | Length | Range, or `M` | Unit |
|---|---|---|---|
| `index`, strength of the hazard in the year | Y, 1 to 60 | `way` 0: 0 to 10,000,000. Else -100,000,000 to 100,000,000 | below |
| `tree`, whether the maps of the year say trees | Y | 0, 1 | |
| `green`, kNDVI, median of the year | Y + 1 | 0 to 1,000,000 | millionths |

`green` has one year more, as the last year needs the year after it. For the year `end` the next year is `end` + 1, also when `end` is below Y.

**Arguments.**

| | Range | Meaning | The code |
|---|---|---|---|
| `way` | 0 to 3 | how `index` is read, step 1 | rain, fire 0; wind 1; drought 2 |
| `edge` | way 0: 1 to 10,000. Way 3: 1 to 100,000,000. Else ±100,000,000 | limit of an event | 1,000; 15,000; -1,000,000 |
| `spread` | 0, 1 | which standard deviation, only for `way` 0 | 0 |
| `start`, `stop` | 1 ≤ start ≤ stop ≤ Y | first and last year of the baseline | 1, 21 (2004 to 2024) |
| `end` | 1 to Y | last year that is judged | chosen by the user |
| `reach` | 0 to 10 | years that a gap in `tree` is filled from | 2 |
| `fill` | 0, 1 | 1: a gap is filled only if there are trees on both sides | 0 |
| `latest` | 0, 1 | which run of forest counts, step 3 | 0 |
| `always` | 0, 1 | 1: the baseline also takes years without forest | rain, fire 0; wind, drought 1 |
| `least` | 1 to 60 | normal years that a baseline needs | 1 |

Units of `index` in the code: for `way` 0 rain on very wet days in mm, or fire power (FRP) in tenths of a MW, summed over the year. Any unit that gives whole numbers will do for `way` 0, as z has none. Wind is in mm/s. Drought is the index SPEI in millionths.

A value outside its range or a list of the wrong length is refused, and there are no figures. This holds for the inputs of sections 4, 7 and 8 too. When there are several reasons, any of them may be named. Missing data is never a reason to refuse. An argument outside its range is refused also where it has no effect, such as `spread` 2 with `way` 1.

## 3. The rule for one pixel

**Step 1. The kind of a year.** Each year is an *event*, *normal*, *neither* or *unknown*. If its `index` is missing it is unknown. Otherwise:

- `way` 1, high is bad: event if `index` > `edge`, else normal.
- `way` 2, low is bad: event if `index` < `edge`, else normal.
- `way` 3, `index` is a z-score in millionths: event if it is above `edge`, normal if it is above -`edge` and below `edge`, else neither.
- `way` 0: the z-score is worked out. Take the present values of `index` in the years `start` to `stop`: n values with sum S and sum of squares Q. Let D = nQ - S². If n = 0 or D = 0, all years of the pixel are unknown and have no z. Otherwise a year with `index` x has the real number

      z = (n x - S) / √D            with `spread` 0
      z = (n x - S) √(n - 1) / √(n D)     with `spread` 1

  This is (x - mean) / standard deviation, dividing by n or by n - 1. The year is an event if 1000 z > `edge`, normal if -`edge` < 1000 z < `edge`, else neither. It is decided on the exact z. No root is needed: both sides can be squared.

  The z that is returned is R(1000 z), in thousandths, and `M` where there is none. For `way` 1 to 3 it is `M` for all years.

> **CHOICE, does the baseline use the event?** For the z-score yes: a year is measured against a mean and a spread that it is part of. A single event in 21 years can then have a z of √20 = 4.47 at most. For the greenness (step 4) no.
>
> **CHOICE, `edge` = 1000.** About one year in six is above one standard deviation if the values are normal. Fire is not: most years have none. See fault 2.
>
> **CHOICE, normal has two sides for rain and fire, and one side for wind and drought.** With `way` 0 a very dry year is not normal for rain, which is plausible. For fire it can throw out the years without fire. A z of exactly ±`edge` is neither.
>
> **CHOICE, no spread.** Where nothing burnt from 2004 to 2024 there is no z in later years either. A first fire in 2025 is never an event. Alternative: any fire is an event there.
>
> **CHOICE, a frozen baseline.** 2004 to 2024 stays when later years are added. The code says why: old figures should not move.
>
> **CHOICE, `spread`.** The reducer of Earth Engine divides by n, from memory. With 21 years the z are 2.4% smaller with `spread` 1.

**Step 2. Forest of a year.** For the years 1 to `end`. A missing `tree` counts as 0. A year with `tree` = 1 is forest. Another year is filled, and is forest too, if

- `fill` 0: some year at most `reach` before or after it has `tree` = 1.
- `fill` 1: some year at most `reach` before it has, and some year at most `reach` after it.

Only years from 1 to `end` are looked at, and always `tree` as given, never a filled year.

> **CHOICE, `fill`.** With 0 forest only grows. Gaps of up to four years close. A plantation is forest two years before it is planted, and a forest two years after it is cut. One year in five is enough for a forest without a break (fault 6). With 1 only gaps of up to two years between years with trees close, and in a gap of three only the middle year is filled.

**Step 3. The forest period.** Let e be `end` with `latest` 0, or the last year that is forest with `latest` 1. If year e is not forest, or there is none, the period is empty: length 0, first year 0, last year 0. Otherwise it goes back from e as long as each year is forest.

> **CHOICE, `latest`.** The description in the code asks for the most recent period without a break, which is 1. The code does 0. A forest that was lost has no figures then, also for the years when it stood ([#282](https://github.com/fplaunchpad/core-stack-backend/issues/282)).

**Step 4. The greenness of normal years.** Take the years from `start` to `stop` that are normal, have a `green`, and lie in the forest period. With `always` 1 the last condition falls away. They are c years with sum S. If c < `least` or S = 0 there is no baseline. Otherwise the baseline is the exact fraction S / c. It is returned as R(S, c), with c. Later steps use the fraction. Without a baseline `M` is returned in its place, and c is still the number of years found. Years after `end` count as well if `stop` is later: with `always` 1 they can be in the baseline, with `always` 0 they cannot, as the forest period ends at `end` or before.

> **CHOICE, `always`.** We propose 0 for all four. With 1 forest that grew on farmland is compared with the farmland ([#264](https://github.com/fplaunchpad/core-stack-backend/issues/264)).
>
> **CHOICE, `least` = 1.** One normal year makes a baseline. Three or five would be safer.
>
> **CHOICE, which years are normal.** The year after an event counts as normal, although the forest may not have recovered. A year with another hazard counts too: a drought year is normal for fire. Years after the event count as much as those before.
>
> **CHOICE, S = 0** is no baseline. Earth Engine gives 0 for a division by 0, from memory, and so class 1.

**Step 5. The state of a year** from 1 to `end`:

| State | When, the first that holds |
|---|---|
| 0 | not in the forest period |
| 1 | unknown |
| 2 | normal or neither |
| 3 | an event, but there is no baseline, or `green` of the year or of the next year is missing |
| 4 | an event with a score |

Only state 4 has the four figures of step 6. In the others all four are `M`.

> **CHOICE, state 3.** The code gives resistance class 1, the worst, if the greenness of the event year or the baseline is missing ([#192](https://github.com/fplaunchpad/core-stack-backend/issues/192)). Here there is no class. The states say how much was not judged.
>
> **CHOICE, no next year, no score**, also not for resistance, which does not need it. The code says so.

**Step 6. The figures of an event.** Let g be `green` of the year and h of the next one. Let d = g c - S and u = h c - S. Then d / c and u / c are the distances to the baseline, in millionths. Write |d| for the size, and s(d) = 1 for d ≥ 0, else -1.

- *resistance* = s(d) · R(1000 S, max(|d|, c)), in thousandths. The baseline over the change, with a minus sign for a loss. A change below one millionth counts as one millionth.
- *resistance class*: 1 if 100 g c < 95 S, else 2 if g c < S, else 3 if 100 g c < 105 S, else 4. So below 95% of the baseline, below 100%, below 105%, and the rest. A value at a limit is in the higher class.
- For class 1:
  - *resilience* = s(u) · R(1000 max(|d|, c), max(|u|, c)), in thousandths. The change of the year over what is left of it a year later.
  - *resilience class*, from h: below 95% it is 1 if h ≤ g and 2 if h > g. Below 100% 3, below 105% 4, else 5, with the limits as above.
- For classes 2, 3 and 4: resilience `M`, resilience class 0, which means no loss to recover from.

> **CHOICE, the sign.** Without it the formulas are those of Isbell and others (2015), from memory. With it the figures do not go in order: for a baseline of 500,000 the smallest loss gives about -500,000,000 and the smallest gain as much with a plus. They should not be averaged or drawn on one scale. The classes are free of this.
>
> **CHOICE, 95% and 105%** are the same for all hazards, zones and forests. Leaves come at another time each year, and nobody has checked how much greenness changes in years without an event.
>
> **CHOICE, the next year may be an event too.** Then it says little about recovery.
>
> **CHOICE, the year of a fire.** The greenness is the median from July to June. A fire in March changes only the last third of the year (fault 1).

**Step 7. The mean classes** over all years with state 4. The resistance is R(sum of the classes, number of years). The resilience is the same over those years whose resilience class is not 0. If there are none, it is 0. If no year has state 4, both are `M`.

> **CHOICE, a mean of classes.** A class is an order and not a measure. A forest that lost much once (1) and gained once (4) is a 3 (2.5, rounded up): it looks unhurt. Alternatives: the lowest class, or how many years are in each.

## 4. The areas of a watershed

Input: `W` watersheds, 1 to 1,000,000. For each pixel its watershed (1 to W, or 0 for none), its area in cm² (1 to 100,000,000,000, at most 10¹⁸ in all), and its results of step 5 and 6. All pixels have the same `end`. A pixel in no watershed counts for the limit of 10¹⁸. A state and classes that steps 5 and 6 cannot give together, such as state 3 with class 2, are refused.

**Step 8.** A watershed without pixels has only `M`. Otherwise, for each year, add up the areas and give R(sum, 10,000), in m²:

- for each resistance class 1 to 4, and each resilience class 1 to 5, over the pixels with state 4,
- for each state 0 to 4.

Before rounding, the four resistance classes add up to state 4, and the five resilience classes to resistance class 1.

> **CHOICE, the areas by state** are not in the code. Without them 0 ha in all classes can be no forest, no event, or no data. State 3 is what could not be judged.
>
> **CHOICE, a watershed without pixels** gets 0 in the code, and a test there asks for it.
>
> **CHOICE, a pixel is in the watershed** that has its centre. Which one that is, and its area, are inputs.

## 5. What a pixel returns

z of each of the Y years, also after `end`; forest or not, for the years 1 to `end`; the forest period; the baseline and c; for each year to `end` the state, resistance, resilience and both classes; the two mean classes.

> **CHOICE, one cell of rain or fire for a pixel.** The code works out z on the cells of the source, 5.5 km for rain and 1 km for fire, and interpolates it to 30 m. With `way` 0 a pixel has the z of its own cell. For the interpolated z take `way` 3.

## 6. Examples of the main rule

All are checked by [runs/examples.py](runs/examples.py). Arguments not named are those of the code for fire, with `stop` = Y where Y is below 21, and `end` = Y.

1. *z.* `index` 0, 0, 0, 10, all in the baseline: z -577, -577, -577, 1732. Normal three times, then an event. With `spread` 1: -500, -500, -500, 1500.
2. *At the limit.* 0, 10, 0, 10: z is exactly -1 and 1. All four are neither, so there is no event and no baseline.
3. *After the baseline.* 0, 0, 0, 10, 100, `M` with `stop` 4: the last two have z 22,517 and `M`, event and unknown.
4. *No spread.* 7, 7, 7, 7, 900 with `stop` 4: no z, all unknown. `M`, `M`, `M`, 4: the same.
5. *Other ways.* Wind 15,000 is normal and 15,001 an event. SPEI -1,000,000 is normal and -1,000,001 an event. `way` 3, `edge` 1,000,000: 1,000,001 event, 1,000,000 neither, 999,999 and -999,999 normal, -1,000,000 neither.
6. *Forest.* `tree` 1,0,0,0,0,1: length 6, from 1 to 6. 1,0,0,0,0,0,1: length 3, from 5 to 7. With `fill` 1 the first has length 1, from 6 to 6, and 1,0,0,1 has length 4.
7. *Lost forest.* 1,1,1,0,0: length 5, from 1 to 5. 1,1,1,0,0,0: empty, and with `latest` 1 length 5, from 1 to 5. 1,`M`,1: length 3.
8. *An event.* From here on `way` is 1, `edge` 10, `always` 0. `index` 0, 0, 20, all years forest, `green` 400,000, 600,000, g, h. The baseline is 500,000 from two years.

| g | h | resistance | resilience | classes |
|---|---|---|---|---|
| 400,000 | 450,000 | -5,000 | -2,000 | 1, 2 |
| 400,000 | 400,000 | -5,000 | -1,000 | 1, 1 |
| 400,000 | 500,000 | -5,000 | 100,000,000 | 1, 4 |
| 474,999 | 475,000 | -19,999 | -1,000 | 1, 3 |
| 0 | 525,000 | -1,000 | 20,000 | 1, 5 |
| 475,000 | 1 | -20,000 | `M` | 2, 0 |
| 500,000 | 0 | 500,000,000 | `M` | 3, 0 |
| 525,000 | 0 | 20,000 | `M` | 4, 0 |
| 400,000 | `M` | state 3, all `M` | | |
| `M` | 400,000 | state 3, all `M` | | |

9. *A baseline that is no whole number.* `index` 0, 0, 0, 20, `green` 500,000, 500,001, 500,001, 500,000, 500,000. The baseline is 500,000 2/3, returned as 500,001. d = -2 and c = 3, so the change is below a millionth: resistance -500,000,667, class 2.
10. *Farmland before.* `index` 0, 0, 0, 0, 20, `tree` 0, 0, 0, 1, 1, `reach` 0, `green` 200,000, 200,000, 500,000, 500,000, 450,000, 500,000. The baseline is year 4 only: 500,000, resistance -10,000, class 1, resilience 50,000,000, class 4. With `always` 1 it is 350,000: resistance 3,500, class 4.
11. *No baseline.* `index` 20, 20: both years are events, state 3. `green` 0 in the only normal year: S = 0, state 3. Example 8 with `least` 3: state 3.
12. *Several events.* `index` 0, 20, 20, 20, `M`, 0, all forest, `green` 500,000, 400,000, 400,000, 490,000, 500,000, 500,000, 500,000. States 2, 4, 4, 4, 1, 2. Classes 1 and 1, 1 and 3, 2 and 0. Means: R(4, 3) = 1 and R(4, 2) = 2.
13. *Half goes up.* Classes 1 and 4, then 2 and 0: means 2 and 4. A single event of class 3 and 0: means 3 and 0. No event: `M` and `M`.
14. *Areas.* Two watersheds. The first has pixels of 9,000,000 cm² with classes 1 and 2, 9,000,000 with 2 and 0, 9,004,999 with state 3, 9,000,000 with state 0. Resistance 900, 900, 0, 0. Resilience 0, 900, 0, 0, 0. States 900, 0, 0, 900, 1,800. The second has no pixels: `M` everywhere.
15. *Refused.* Y = 0. `green` with Y values. `stop` above Y. A negative `index` with `way` 0.

## 7. Rain minus evapotranspiration

For `N` years, 1 to 60, the months go from January of the first year to June of the year after the last: 12 N + 6. Month m of year y stands at place 12 (y - first) + m. For each month: rain, 0 to 10,000,000 µm, and potential evapotranspiration (PET), 0 to 10,000,000 µm, or `M`. The balance is rain - PET, or `M` if either is missing.

*Example, four months of a longer list.* Rain 12,500, 0, `M`, 100,000 and PET 140,000, 96,000, 50,000, `M` give -127,500, -96,000, `M`, `M`.

The drought index SPEI is fitted to these by a library of statistics. Its value for July to September is the `index` of `way` 2.

## 8. The fire figures of a pixel

For the years of a period, 1 to 60 of them: FRP, summed over the fire days, 0 to 10,000,000 tenths of a MW, and the number of fire days, 0 to 366, or `M`. The argument `blank` is 1 in the code. Let n be the number of all years with `blank` 1. With 0 it is the number of years that are present, counted apart for each of the two lists.

- *mean* = R(100 · sum of FRP, n), in thousandths of a MW, a yearly total.
- *largest* = the largest FRP of a year, in tenths of a MW.
- *days* = R(1000 · sum of the days, n), in thousandths of a day per year.

Each is `M` if all its years are missing.

*Example.* FRP 0, 1000, `M`, 351 and days 0, 3, `M`, 1: mean 33,775, largest 1,000, days 1,000. With `blank` 0: 45,033, 1,000, 1,333.

> **CHOICE, `blank`.** With 1 a year without data counts as a year without fire. In the code the index has a value for every year, so it makes no difference today.
>
> **CHOICE, what they are called.** The largest is a year and not a fire ([#268](https://github.com/fplaunchpad/core-stack-backend/issues/268)), and the mean is a yearly total ([#235](https://github.com/fplaunchpad/core-stack-backend/issues/235)).
