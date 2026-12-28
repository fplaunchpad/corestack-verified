# Pipeline 2: water use and drought of a pixel of 30 m

The rule in words, for revision `d5cdc25d` of CoRE Stack. Draft of 28 December 2026. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible, it is an argument. The files are in `computing/et_downscale/`.

It takes the values of one pixel, month by month: actual and potential evapotranspiration (AET, PET), the vegetation index NDVI, weather, and the class of land. It gives annual totals, gross primary production (GPP, the carbon that plants take up), moisture adequacy (MAI), relative water deficit (RWDI), water use efficiency (WUE), and over several years how often drought comes and how strong it is. Pixels do not affect each other.

## 1. Numbers

- Every input and result is a whole number. **`M` = -1,000,000,000,000 means missing**, in inputs and results. The code uses -9999.
- `R(a, b)`, for b > 0, is a / b rounded to the nearest whole number, a half up: the largest whole number that is at most a / b + 1/2. R(1, 2) = 1.
- `clamp(x)` is 0 for x < 0, 1 for x > 1, and x otherwise.
- **A crop year** y goes from July of y to June of y + 1. The place of a calendar month m, 1 to 12, is ((m - 7) mod 12) + 1, where mod is from 0 to 11. So July is 1 and June 12.

## 2. Inputs

`Y` crop years in a row, 1 to 100, the first between 1900 and 2100. For each:

| Input | Unit | Number | Range, or `M` |
|---|---|---|---|
| `aet`, `pet`, mean rate of the month | µm per day | 12 each, from July | 0 to 100,000 |
| `ndvi`, mean of the month | millionths | 14, from June before to July after | -1,000,000 to 1,000,000 |
| `sun`, shortwave radiation, mean of the month | thousandths of W per m² | 14 | -100,000 to 2,000,000 |
| `warm`, `cold`, mean and lowest air temperature of the month | thousandths of K | 14 each | 180,000 to 340,000 |
| `damp`, specific humidity, mean | 10⁻⁸ kg per kg | 14 | 0 to 10,000,000 |
| `press`, air pressure, mean | Pa | 14 | 40,000 to 110,000 |
| `kind`, land cover class of IGBP | | 1 | 0 to 255 |

Nothing checks that `cold` is at most `warm`. A value outside its range, or a list with the wrong length, is refused, and there are no figures. `aet` and `pet` are the stored products, where short gaps are filled already. `ndvi` is as measured.

**Arguments.**

| | Range | Meaning | The code |
|---|---|---|---|
| `again` | 0, 1 | 1: gaps in GPP, MAI and WUE are filled from the months next to them | 1 |
| `land` | 0, 1 | classes without plants: 0 count as grassland, 1 have no GPP | 0 |
| `months` | 1 to 12 | months that must be present for an annual total | 1 |
| `least` | 1 to 12 | the same for an annual mean | 1 |
| `season` | set of calendar months, not empty, none twice | months of the drought test | 7, 8, 9, 10 |
| `limit` | 0 to 10⁹ | MAI at or below this is dry, in millionths | 500,000 |
| `dry` | 1 to 12 | dry months that make a drought year | 1 |
| `need` | 1 to 12 | months of the season that must be present | 1 |
| `blank` | 0, 1 | years without enough data: 1 count as years, 0 do not | 1 |

A `dry` or `need` larger than the number of months in `season` is refused.

## 3. The tools

**Fill.** Each present value stays. A missing one becomes the mean of the present values just before and just after it: R(s, c) with their sum s and number c, 1 or 2. If both are missing or do not exist, it stays missing. All values are taken from the list before the fill, so one fill never reaches further than one month.

The code asks for images from 45 days before to 45 days after, each dated the 16th. That is always the month before and the month after: these are 28 to 31 days away, the next ones 59 to 62.

**Annual mean** of 12 values: R(s, c) of the present ones, or `M` if c < `least`. Months count the same, whatever their length.

**Annual total** of 12 rates in crop year y. If all are present, the sum of rate × days of the month, where February has 29 days if y + 1 is a leap year (divisible by 4, and not by 100 unless by 400). Otherwise, with sum s and number c of the present ones, R(365 × s, c), or `M` if c < `months`.

> **CHOICE, `months`.** With 1, half a year is told as a year (issue 67). If the wet months are missing, the total is too low, and the other way round. With 12 the total is given only when it is one. The 365 also holds in a leap year.

## 4. The rule for one year

**Step 1. Totals.** The annual totals of `aet` and `pet`, in µm.

**Step 2. Parameters of the land.** From `kind`:

| Class | e, thousandths of g C per MJ | cold limits, hundredths of °C | dry limits, Pa |
|---|---|---|---|
| 1 evergreen needleleaf | 962 | -800, 831 | 650, 4600 |
| 2 evergreen broadleaf | 1268 | -800, 909 | 800, 3100 |
| 3 deciduous needleleaf | 1086 | -800, 1044 | 650, 2300 |
| 4 deciduous broadleaf | 1165 | -600, 994 | 650, 1650 |
| 5 mixed forest | 1051 | -700, 950 | 650, 2400 |
| 6 closed shrub | 1281 | -800, 861 | 650, 4700 |
| 7 open shrub | 841 | -800, 880 | 650, 4800 |
| 8 woody savanna | 1239 | -800, 1139 | 650, 3200 |
| 9 savanna | 1206 | -800, 1139 | 650, 3100 |
| 10 grassland | 860 | -800, 1202 | 650, 5300 |
| 12, 14 cropland, cropland with other plants | 1044 | -800, 1202 | 650, 4300 |
| all others | as 10 | | |

If `kind` is missing, or `land` = 1 and it is not 1 to 10, 12 or 14, there are no parameters.

> **CHOICE, `land`.** The code gives water, towns, bare land, snow, wetland and unclassified pixels the values of grassland (`gpp.py:36-44`). The product MOD17 has no GPP for them (from memory).
>
> **CHOICE, no class.** Without a map for the year there is no GPP, as in the code (issue 792). Alternative: the latest map.

**Step 3. GPP of each of the 14 months.** Fill `ndvi` once. A month has no GPP if its filled NDVI, one of its five weather values or the parameters are missing. Otherwise it is this **real number**, in millionths of g C per m² and day:

    G = 10^6 · light · leaf · e · fT · fV

- light = max(`sun`, 0) / 1000 · 0.0864 · 0.45, in MJ per m² and day. 0.0864 turns W into MJ per day, and 0.45 is the part that plants can use.
- leaf = clamp(1.24 · `ndvi` / 10⁶ - 0.168), the part that leaves take in.
- e in g C per MJ, from step 2.
- c = `warm` / 1000 - 273.15, and es = 611.2 · exp(17.67 · c / (c + 243.5)), in Pa. **exp is the exponential of real numbers**, base 2.71828...
- q = `damp` / 10⁸, and ea = `press` · q / (0.622 + 0.378 q), in Pa. V = max(es - ea, 0), the dryness of the air.
- fT = clamp((`cold` / 1000 - 273.15 - Tlow) / (Thigh - Tlow)), with the cold limits in °C.
- fV = clamp((Vhigh - V) / (Vhigh - Vlow)), with the dry limits.

All decimals are exact fractions. Only exp is not.

**How close.** The result is a whole number g with |g - G| ≤ 1, so within a millionth of a gram. G is between 0 and 99,610,560. If any factor is 0, g is 0. It is enough to have es to within 10⁻⁶ Pa, calculate the rest exactly and round once: 1 Pa moves G by at most 90,591 units, so the error is at most 0.5 + 0.1. Two right programs can differ by 2. A test should compare each with G, and give the later steps the same g. The code stores 32-bit numbers, whose steps are about 8 units at a GPP of 100 g and smaller below. For 20,000 random inputs, plain 64-bit arithmetic was within 0.0000003 of G. This is a test, not a bound.

With `again` = 1, fill the 14 values. Then keep places 2 to 13, July to June.

> **CHOICE, the lowest temperature.** `cold` is the coldest of all three-hourly values of the month. The method was made for the lowest of each day. One cold night then sets the month. Alternative: the mean of the daily lowest.
>
> **CHOICE, dryness.** es is taken at the mean temperature of day and night, for the month. The method uses the mean of the daytime. As exp is convex, this makes the air look more humid and GPP larger.

**Does it agree with its source?** `gpp.py:24` names Running and Zhao (2015), the guide to MOD17 Collection 6, Table 2.2. We could not open it. From memory:

| Part | |
|---|---|
| product of light, leaf, e, fT, fV, and the two ramps | agrees |
| 0.45 | agrees |
| table | agrees as far as we remember, with e there in kg |
| leaf from 1.24 NDVI - 0.168 | not from MOD17, which takes the MODIS leaf product. We think it is from Sims and others (2005 or 2006), and did not check |
| es | the form of Bolton (1980), agrees |
| temperature and dryness of a month | differ, see the two choices |

**Step 4. MAI.** For each of the 12 months R(10⁶ × `aet`, `pet`), in millionths, or `M` if either is missing or `pet` = 0. It can be above 1,000,000. With `again` = 1, fill the 12 values.

**Step 5. RWDI.** max(0, 1,000,000 - MAI), in ten-thousandths of a percent, `M` where MAI is.

**Step 6. WUE.** For each month R(1000 × g, `aet`), in millionths of g C per kg of water, with g from step 3. `M` if either is missing or `aet` = 0. With `again` = 1, fill the 12 values.

**Step 7. Annual means** of GPP, MAI, RWDI and WUE.

> **CHOICE, `again`.** The code says that gaps are filled within 45 days. But NDVI is filled, then GPP, then WUE, so a GPP can come from NDVI two months away and a WUE from three. AET is filled before this pipeline and MAI again in it. With 0 a value is at most one month old.
>
> **CHOICE, a month without PET or AET** is a gap, and with `again` = 1 gets its neighbours' ratio. The code describes the result as calculated only where both are valid (`mai.py:46`).
>
> **CHOICE, mean of ratios.** The annual MAI and WUE are means of monthly ratios. A month with little AET weighs as much as any other. Alternative: the ratio of the annual totals.

## 5. The rule for all years

**Step 8. Drought.** For each year take the MAI of step 4 at the places of the months in `season`, and leave out the missing ones. Let c be their number.

- If c < `need`, the year is *unknown*.
- Otherwise it is a *drought year* if at least `dry` of them are at or below `limit`. Its mean is R(s, c) over all c months, also those that are not dry.

Let D be the number of drought years, and N = Y with `blank` = 1, or the number of years that are not unknown with `blank` = 0. If D = 0, both results are `M`. Otherwise

- **return period** = R(1000 × N, D), in thousandths of a year,
- **intensity** = R(sum of the means of the drought years, D), in millionths. A lower figure is a stronger drought.

> **CHOICE, `blank`.** With 1, a year without data makes drought look rarer (issue 53). We propose 0.
>
> **CHOICE, `dry` and `need`.** One dry month of four makes a drought, also a late July. One wet month and three gaps make a year without drought.
>
> **CHOICE, no drought** has no return period. It could also be given as "more than N years", to tell it from no data. The code gives -9999 for both.
>
> **CHOICE, `limit`.** Equal to it is dry. MAI is compared as rounded, so a true ratio of up to 0.5000005 is dry.

## 6. Examples

All were worked out by [runs/examples_2.py](runs/examples_2.py), with the arguments of the code unless said. The usual weather is `sun` 230,000, `warm` 297,500, `cold` 289,500, `damp` 1,200,000, `press` 92,000, with NDVI 600,000 on cropland.

1. *Place.* July 1, December 6, January 7, June 12.
2. *Fill.* 5, M, 8, M, M, M, 4 gives 5, 7, 8, 8, M, 4, 4: 6.5 goes up. M, M stays. M, 3 gives 3, 3.
3. *Mean.* 1, 2, M gives 2, and `M` with `least` 3. All missing: `M`.
4. *Total.* 3,000 each month: 1,095,000 for 2022 and 1,098,000 for 2023, which has a 29 February. Only July to December of 2023: 1,095,000, and `M` with `months` 12. All missing: `M`. For 2022, 4,000 from July to December and 1,000 from April to June, others missing: 1,095,000. If the missing ones were 1,000 too, it would be 917,000.
5. *GPP.* The usual weather: es = 3046.6194 Pa, ea = 1762.0695 Pa, G = 4,442,591.239, so g = 4,442,591.
6. *NDVI.* 135,000: 0. 135,484: 1. 135,485: 11. 941,935: 7,712,827. 941,936 and 1,000,000: 7,712,832. Missing: `M`.
7. *Cold.* `warm` 272,150, `damp` 300,000. `cold` 265,150, which is -8 °C: 0. 265,160: 2,686. In the usual weather `cold` 285,170, which is 12.02 °C, changes nothing: 4,442,591. `sun` -5,000: 0.
8. *Air.* `warm` 312,150, `cold` 298,150, `damp` 300,000: too dry, 0. The usual weather with `damp` 1,900,000: 5,377,459. `warm` 273,150, `cold` 270,150, `damp` 200,000: es is exactly 611.2, 1,343,022.
9. *Class.* 17 (water) or 255: 3,825,219, as for 10. With `land` 1: `M` for 17 and 255, unchanged for 10. No class: `M`.
10. *MAI and RWDI.* 2,500 / 5,000: 500,000. 2 / 3: 666,667, RWDI 333,333. 6,000 / 5,000: 1,200,000, RWDI 0. PET 0: `M`. AET 0: 0.
11. *WUE.* g 5,000,000 and AET 2,500: 2,000,000, that is 2 g per kg. AET 0: `M`. g 0: 0.
12. *Drought.* July to October of year A: 800,000, 700,000, 600,000, 700,000. B is the same with 500,000 in July, and C with 500,001. E is all missing. F is M, 300,000, M, 400,001.
    - A, B, C: 3,000 and 625,000. A, C: `M`, `M`. E alone: `M`, `M`.
    - A, B, E: 3,000 and 625,000, with `blank` 0 2,000 and 625,000.
    - B, F: 1,000 and 487,501. With `dry` 2: 2,000 and 350,001. Here 350,000.5 goes up.
    - A, B, F with `need` 3 and `blank` 0: 2,000 and 625,000.
13. *Filled drought.* `aet` 1,500, M, M, then 2,500 each month, `pet` 5,000. MAI from July: 300,000, 300,000, 500,000, 500,000, annual mean 466,667. With `again` 0: 300,000, M, M, 500,000, mean 480,000.
14. *Filled GPP.* The usual weather, NDVI 300,000 in June, missing from July to October, 700,000 in November. GPP from July to November: 1,573,418, 1,573,418, then 5,398,982 three times. With `again` 0, August and September are missing.

## 7. Points that were left open

Found by the author of the second program, and settled on 28 December 2026. They are part of the rule.

1. **The months that two years share.** June and July stand in the lists of two years. They need not be equal, and nothing compares them. Each year uses its own list.
2. **The figure g of step 3** is one number for each month, and WUE and the annual mean use this number. Two right programs can have a g that differs by at most 2. A test compares the later steps from the same g.
