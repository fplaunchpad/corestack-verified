# Suitability for plantations: the rule in words

For each pixel of 30 m: 24 facts about climate, soil, distances, vegetation and terrain each get a label. The labels are averaged with weights, first within five themes and then over the themes. The score gives a class. Land cover decides where a class is shown. For a site, the classes of its pixels give one answer.

The rule follows CoRE Stack at revision d5cdc25d. A line with **CHOICE** is a decision that the team should confirm. Where two answers are plausible it is an argument of the program. *Code* marks what CoRE Stack does. [boundary.md](boundary.md) says what is taken as given, [faults.md](faults.md) what looks wrong.

## 1. Numbers

All arithmetic is in whole numbers.

| Quantity | Unit |
|---|---|
| Measured value, limit of an interval | one ten-thousandth of the unit in the table of section 3: a slope of 5° is 50,000 |
| Code (soil class, land cover) | the code itself |
| Label | 1 (best) to 5 (worst) in the default profile; 1 (wanted) and 0 (not wanted) in a project's own profile |
| Weight | one hundredth: 0.35 is 35 |
| Score of a group | hundredths of a label |
| Score of a theme | ten-thousandths of a label |
| Final score | millionths of a label: class limit 1.5 is 1,500,000 |
| Area of a pixel | whole square centimetres, one number for each row of a map |
| Distance | never computed: the squared distance in pixels is kept, and compared as in section 4 |

**CHOICE, rounding of input.** A measured value is rounded to the nearest ten-thousandth, halves away from 0, before anything else. *Code*: compares the stored number as it is. The soil maps hold 32-bit numbers: 0.40 is stored as 0.4000000059604645 and is above the limit 0.4, while 1.4 is stored as 1.399999976 and is below the limit 1.4. Rounding removes this noise.

**Ranges.** A measured value is from -1,000,000,000 to 1,000,000,000 ten-thousandths. A code is from 0 to 255. The area of a pixel is from 1 to 100,000,000 cm². A map has at most 1,000,000 places in a row and 1,000,000 rows. Input outside these is refused.

**Missing.** A value can be missing. In files a missing measured value is -2,000,000,000 and a missing code is -1. Both are different from 0: code 0 in the soil maps means "no soil here" and has a line in some tables. Rain of 0 is rain of 0.

## 2. Inputs

For each pixel of 30 m of an area:

- whether it is inside the area (the watersheds of a tehsil, or the sites of a project);
- 13 measured values from maps: annual rain (mm a year), mean annual temperature (°C), aridity index (its map holds index × 10,000), reference evapotranspiration (mm a year); pH, organic carbon (% of weight), cation exchange capacity, "CEC" (cmol/kg) and bulk density (kg/dm³), each for topsoil and subsoil, which is 8; and elevation (m);
- slope (degrees, 0 to 90), aspect (degrees, 0 to 360, where 0 and 360 are north and 90 is east), and mean NDVI (-1 to 1) over the years of the run;
- four soil codes: texture of the topsoil and of the subsoil, drainage, and available water, "AWC";
- three years of land cover, codes 1 to 13, on pixels of 10 m. The 30 m pixel has the value of the 10 m pixel at its centre;
- two maps of yes and no at 30 m: roads and drainage lines. A drainage line is a stream of order 3 to 7. Order 1, 2, 8 and above, and 255, are "no";
- the areas of the pixels.

A soil or climate map with larger pixels gives each 30 m pixel the value of the large pixel that holds its centre.

The other inputs are the profile (section 3) and the choices:

| Argument | Values | *Code* |
|---|---|---|
| `missing` | `best`, `worst`, `none` | `best` |
| `unlisted` | `best`, `worst`, `none` | `best` |
| `tie`, for three years of land cover | `lowest`, `latest`, `none` | `lowest`, as we believe Earth Engine's mode works |
| `total`, for weights that do not add up to 100 | `accept`, `refuse` | `accept` |
| `scale`, how the final score becomes a class | `five`, `site`, `own` | by the kind of run |
| `other`, land of a site that has no class | `leave`, `count` | `leave` |

## 3. Labels

### 3a. A table

A table for a variable is a list of tests in order. The **first** test that holds gives the label. For a measured value `x`:

| Variable | Tests in order | Otherwise |
|---|---|---|
| annual rain | ≤ 1000: 5; ≤ 1300: 4; ≤ 1500: 3; ≤ 2000: 2 | 1 |
| mean annual temperature | ≤ 5: 5; ≤ 10: 4; ≤ 15: 3; ≤ 20: 2 | 1 |
| aridity index × 10,000 | ≤ 5000: 5; ≤ 10000: 4; ≤ 15000: 3; ≤ 35000: 2 | 1 |
| reference evapotranspiration | ≤ 1000: 5; ≤ 1100: 4; ≤ 1250: 3; ≤ 1450: 2 | 1 |
| pH, topsoil and subsoil | ≤ 4.6: 5; ≤ 5.5: 2; < 7.2: 1; < 7.4: 2; < 7.6: 3 | 5 |
| organic carbon, topsoil | ≤ 0.6: 4; ≤ 1: 3; ≤ 2: 2; < 3.71: 1 | 5 |
| organic carbon, subsoil | ≤ 0.2: 4; ≤ 0.4: 3; ≤ 0.6: 2; < 1.03: 1 | 5 |
| CEC, topsoil | ≤ 5: 4; ≤ 10: 3; ≤ 13: 2; < 26: 1 | 5 |
| CEC, subsoil | ≤ 1: 4; ≤ 5: 3; ≤ 10: 2 | 1 |
| bulk density, topsoil | < 1.4: 1; < 1.44: 2; < 1.48: 3 | 4 |
| bulk density, subsoil | < 1.2: 1; < 1.4: 2; < 1.58: 3; < 1.66: 4 | 5 |
| elevation | < 1500: 1; < 2200: 2; < 3500: 3; < 4500: 4 | 5 |
| slope | < 0: unlisted; < 5: 1; < 10: 2; < 15: 3; < 20: 4 | 5 |
| aspect | < 0: unlisted; < 67.5: 3; < 292.5: 1; ≤ 360: 3 | unlisted |
| NDVI | ≤ 0.1: 5; ≤ 0.2: 4; ≤ 0.4: 3; ≤ 0.6: 2; ≤ 0.9: 1 | unlisted |
| distance to road, to drainage line, to settlement (m) | < 60: 1; < 120: 2; < 180: 3; < 240: 4 | 5 |

For the program each limit is a whole number of ten-thousandths, and has a mark that says whether a value equal to it is still in the piece before it (≤) or already in the piece after it (<).

Codes, with the label of each:

| Variable | Label by code |
|---|---|
| texture of topsoil | 0: 5, 1: 3, 2: 2, 3: 1 |
| texture of subsoil | 0: 5, 1: 3, 2: 5, 3: 3, 4: 2, 5: 1, 6: 5, 7: 1, 8: 5, 9: 1, 10: 3, 11: 5, 12: 2, 13: 5 |
| drainage | 0: 4, 1: 4, 2: 3, 3: 2, 4: 1, 5: 2, 6: 2 |
| AWC | 0: 5, 1: 1, 2: 1, 3: 2, 4: 2, 5: 3, 6: 4, 7: 5 |
| land cover | 0 to 6: 5, 7: 1, 8 to 11: 5, 12: 1 |

A code that is not in the line is unlisted.

**CHOICE, the numbers in the tables and which are best.** They are data. *Code*: the table that is seeded for the default profile. The table in the project's database may differ, since it can be edited.

**CHOICE, a value equal to a limit.** Every interval in the *code* includes both its ends, so a limit is in two intervals, and the one that is written later in the profile wins. In the default profile this is always the worse of the two labels, with one exception: an aspect of exactly 67.5° gets 1, the better one. The tables above say this for each limit. The alternative is one side for all.

**CHOICE, gaps.** The default tables have no gap between their intervals. What is outside all of them is: slope and aspect below 0, aspect above 360, NDVI above 0.9, drainage code 7 and above, texture and AWC codes above those listed, and land cover 13 and above.

### 3b. No label from the table

- The value is **missing**: `best` gives label 1. `worst` gives the worst label of the table of this variable: the largest number in the default profile (3 for aspect, 4 for topsoil bulk density, subsoil CEC and drainage, 5 for the others), 0 in a table of a project's own profile. `none` gives no label.
- The value is **unlisted**: the same three, by the argument `unlisted`.

**CHOICE** for both. *Code*: `best`, since each variable starts at 1 and is only overwritten where a test holds. A test on a missing value never holds. With `none`, the pixel has no score. A further alternative, to leave the variable out and share its weight among the others, is not offered.

Land cover without a class (section 5) counts as missing here. Its label does not matter for what is shown, because section 7 shows no class there.

### 3c. A project's own profile

For a measured variable the project gives one or more wanted ranges: from `a` to `b`, below `b`, or above `a`, in ten-thousandths, with `a < b`. For a code it gives the wanted codes. The label is

- for a measured value, 1 when the value is in at least one wanted range, 0 when it is in none, so a measured value is never unlisted here. **CHOICE**: a range holds `a` and not `b`: `a ≤ x < b`. So "above 100" holds 100, and "below 50" does not hold 50. *Code*: the same, as a result of the order in which it writes the pieces. The alternative is to include both ends, which is how people read "5.5-7.2". Ranges may overlap or touch; `5-7` and `7-9` together hold 7;
- for a code, 1 when it is wanted and 0 when it is another code of the project's list for this variable. A code in neither is unlisted.

The list of codes is texture of topsoil 1 to 3; subsoil 1 to 13; drainage 1 to 7; AWC 1 to 7; land cover 5 to 12. Code 0 is on none of them.

Aspect is a measured value here too. A direction is one or two ranges: north `0 ≤ x < 22.5` and `337.5 ≤ x`, up to and with 360; north-east from 22.5 to 67.5; and so on in steps of 45. *Code*: exactly 337.5 is north-west and not north, and all other limits belong to the next direction. **CHOICE**: the rule makes 337.5 north.

**CHOICE, a variable without a wanted range or code** in an own profile. *Code*: takes the default table for it, so labels 1 to 5 enter an average of labels 0 and 1. The rule refuses such a profile (section 9). The alternatives are to treat the variable as wanted everywhere, or to turn default labels 1 and 2 into 1 and the others into 0.

## 4. Distances

For a map of yes and no, let `n` be the smallest value of `dx² + dy²` over all "yes" pixels of the map, with `dx` and `dy` the differences in columns and rows from the pixel. `n` is 0 on a "yes" pixel. Let `A` be the area in cm² of the pixel **at which the distance is wanted**. The distance in metres is taken to be √(n × A) / 100. So for a limit of `c` whole metres:

> the distance is less than `c` exactly when `n × A < c² × 10,000`, and equal when they are equal.

This is exact. No root is taken. Limits for distances have to be whole metres.

- Roads and drainage lines: on the 30 m map.
- Settlements: on the 10 m map. A pixel of 10 m is "yes" when its class over three years (section 5) is 1, built-up. The distance is from the 10 m pixel at the centre of the 30 m pixel, with the area of that 10 m pixel.
- **CHOICE, no "yes" pixel on the map**: farther than every limit, so label 5 in the default table. *Code*: not known. Earth Engine looks up to 256 pixels far, and we have not seen what it gives beyond.
- **CHOICE, the area that is searched**: the map that is given. *Code*: for settlements the map is cut to the area first, so a village just outside is not seen. For roads and drainage lines it is not cut. A map has to reach at least the largest limit (240 m) beyond the area, or labels near its edge can be too high. The program cannot tell, so whoever makes the map has to see to it.
- A pixel is taken as square with the side √A. A pixel of 30 m in degrees is 29.2 m by 29.8 m in Chintamani and narrower further north, so distances along rows and columns are slightly off. *Code*: the same.

## 5. Land cover over three years

The class that occurs in at least two of the three years. A year that is missing, 0 or above 13 has no vote. When no class occurs twice:

- one year has a class: that class;
- two or three years with different classes: the lowest number, the latest year with a class, or no class, by `tie`;
- no year has one: no class.

**CHOICE, years.** The three years that end with the last year of the run. *Code*: the same. It uses version 3 of the land cover, which has classes 1 to 12. Version 4 also has 13, plantation.

## 6. Score

Weights are in hundredths. Each group is the sum of weight × label.

| Group | Weights of the default profile |
|---|---|
| climate | rain 35, temperature 35, aridity 15, evapotranspiration 15 |
| topsoil nutrients | pH, organic carbon, CEC and texture of the topsoil, 25 each |
| subsoil nutrients | the same four of the subsoil, 25 each |
| rooting | pH and bulk density of topsoil and of subsoil, 25 each |
| soil | topsoil nutrients, subsoil nutrients, rooting, drainage, AWC, 20 each |
| topography | elevation 40, slope 40, aspect 20 |
| ecology | NDVI 50, land cover 50 |
| distances | road 34, drainage line 33, settlement 33 |
| **final** | climate 35, soil 20, topography 25, ecology 10, distances 10 |

- Climate, topography, ecology and distances: 100 × (sum of weight × label), which is in ten-thousandths.
- Soil: the sum over its first three parts of weight × the score of the part in hundredths, plus 100 × (weight × label) for drainage and AWC. Also in ten-thousandths.
- Final: the sum of weight × theme, in millionths.

pH enters twice, in nutrients and in rooting. No step rounds.

When a label is absent (section 3b with `none`), its group, its theme and the final score are absent, even if its weight is 0. The other themes keep their scores.

**CHOICE, weights that do not add up to 100.** `accept`: the sums are taken as they are, and the class limits stay where they are. *Code*: this, with a warning in the log for the five themes of an own profile. `refuse`: each of the nine groups has to add up to exactly 100. The alternative of dividing by the total is not offered.

**Weights of an own profile.** The project gives whole percentages for the five themes. The weights inside the themes are those of the default profile. **CHOICE**: a percentage that is not whole is refused. *Code*: rounds to a whole percent, a half to the even one or as binary numbers fall: 12.5 gives 12. **CHOICE**: all five have to be given, 0 is allowed. *Code*: a theme that is not given keeps its default weight, so Climate 50 and Soil 50 alone add up to 145.

## 7. Class of a pixel

By `scale`, with `f` the final score in millionths:

| `scale` | Used for | Class |
|---|---|---|
| `five` | default profile, a tehsil | 1 if f < 1,500,000; 2 if f < 2,500,000; 3 if f < 3,500,000; 4 if f < 4,500,000; else 5. 1 is very good, 5 unsuitable |
| `site` | default profile, sites of a project | 1 (suitable) if f < 3,000,000, else 0 |
| `own` | own profile | 1 (suitable) if f > 500,000, else 0 |

A small score is good in the first two and bad in the third. An own profile goes with `own` and only with it.

The class is shown only on some land, by the class of section 5: with the default profile on 5 and on 7 and above; with an own profile on 5 and above, which adds forest (6). Elsewhere, and where there is no class of land, no suitability is shown.

Each pixel has one **state**, the first that applies:

1. outside the area;
2. land cover not among those shown;
3. no score, because a label is absent;
4. has a class.

In states 1 to 3 the class is -1. **CHOICE**: *code* leaves such pixels without a value and does not say why. The five theme scores and the final score are given for all pixels inside, whatever the land cover, and are -1 where absent. *Code*: the same for the themes; it does not store the final score, only the class.

## 8. Answer for a site

Only for `site` and `own`, where the class is 0 or 1. A site is a set of 30 m pixels. `K` is the number of them in state 4, `S` the number with class 1, `N` the number inside the site.

- The divisor `D` is `K` with `leave` and `N` with `count`. **CHOICE**. *Code*: `leave`, so a site that is almost all forest can be suitable because of the few other pixels.
- `D = 0`: no answer. The result is -1 and the confidence -1. **CHOICE**. *Code*: "Unsuitable" with confidence 1.
- Otherwise the site is suitable (1) when `2 × S ≥ D`, and unsuitable (0) when not. Exactly half is suitable. *Code*: the same, by rounding the mean.
- The confidence is the share of the pixels that agree with the answer: `S / D` when suitable, `(D - S) / D` when not, in ten-thousandths, rounded down. It is from 5,000 to 10,000. *Code*: the same number, not rounded.

*Code* weighs the pixels at the edge by the part that is inside the site and reads the 30 m map at 10 m. The rule counts whole pixels.

## 9. What is refused

The whole input is refused, and every result is -1, when

- maps of 30 m do not have the same number of columns and rows, or the 10 m map does not have three times as many of each, or a list of areas does not have one number for each row;
- a number is outside the ranges of section 1, and is not the number for missing;
- a table has limits that are not strictly increasing, a label that is not from 1 to 5 (default) or 0 to 1 (own), a code twice, or a limit for a distance that is not a whole number of metres from 0 to 10,000;
- a weight is not from 0 to 100, or, with `refuse`, a group does not add up to 100;
- an own profile lacks a variable or one of the five percentages, has a range with `a ≥ b`, or a wanted code that is not on the list;
- `scale` does not fit the profile.

A pixel with a missing or unlisted value is not a reason to refuse. An area without pixels is accepted and gives empty results.

The result says which of the two happened: accepted, or refused. When it is refused, nothing else in it has a meaning.

## 10. Names for a site

Two small tables name a number that is given for a site. The number is the mean of the site, taken as given.

- **Aridity**, from the index × 10,000: below 300 hyper-arid, below 2000 arid, below 5000 semi-arid, below 6500 dry sub-humid, else humid.
- **Direction**, from the aspect in degrees: below 22.5 or from 337.5 north, then below 67.5 north-east, 112.5 east, 157.5 south-east, 202.5 south, 247.5 south-west, 292.5 west, 337.5 north-west.

A limit belongs to the class after it. A missing number has no name. **CHOICE**: 0 is a number, so an aspect of 0 is north. *Code*: a mean of exactly 0 is likely to be given as "None", see [faults.md](faults.md). A negative index, and an aspect outside 0 to 360, has no name.

## 11. Examples

Pixel **P**, close to what Chintamani has: rain 600, temperature 24, aridity 3000, evapotranspiration 2000; topsoil pH 6.4, CEC 12, organic carbon 0.86, texture 2, bulk density 1.54; subsoil pH 6.3, CEC 15, organic carbon 0.38, texture 5, bulk density 1.52; drainage 4, AWC 1; road 130 m, drainage line 250 m, settlement 70 m; NDVI 0.3, land cover 8, 8, 8; elevation 850, slope 3, aspect 180. Default profile.

1. **P.** Labels: climate 5, 1, 5, 1; topsoil pH 1, carbon 3, CEC 2, texture 2, density 4; subsoil 1, 3, 1, 1, 3; drainage 1, AWC 1; distances 3, 5, 2; NDVI 3, land cover 5; elevation 1, slope 1, aspect 1.
   Climate 35×5 + 35×1 + 15×5 + 15×1 = 300, so 30,000. Topsoil nutrients 25×(1+3+2+2) = 200, subsoil nutrients 25×(1+3+1+1) = 150, rooting 25×(1+4+1+3) = 225. Soil 20×200 + 20×150 + 20×225 + 100×(20 + 20) = 15,500. Topography 10,000. Ecology 100×(50×3 + 50×5) = 40,000. Distances 100×(34×3 + 33×5 + 33×2) = 33,300.
   Final 35×30,000 + 20×15,500 + 25×10,000 + 10×40,000 + 10×33,300 = **2,343,000**. With `five`: class 2, good. With `site`: 1, suitable.
2. **At a limit.** P with a slope of exactly 5: the label is 2 and not 1. Topography 14,000, final 2,443,000, class 2. A slope of 4.9999 gives 1.
3. **At a limit, from below.** P with rain of exactly 1000: label 5. Rain 1000.0001: label 4.
4. **Stored numbers.** Organic carbon of the subsoil, stored as 0.4000000059604645: rounded to 4,000 ten-thousandths, label 3, final 2,343,000. Without rounding it is above the limit: label 2, final 2,333,000.
5. **At a class limit.** P with slope 12 (label 3), drainage line at 200 m (label 4) and topsoil carbon 1.5 (label 2): topography 18,000, distances 30,000, soil 15,000. Final 1,050,000 + 300,000 + 450,000 + 400,000 + 300,000 = **2,500,000**, exactly the limit: class 3 with `five`.
6. **Missing.** P without NDVI. `best`: label 1, ecology 30,000, final 2,243,000. `worst`: label 5, ecology 50,000, final 2,443,000. `none`: no label, ecology and final score -1, state 3; climate stays 30,000.
7. **Missing rain** in P. `best`: label 1, climate 16,000, final 1,853,000, which is better than the 2,343,000 with the real rain. `worst`: label 5, as with the real rain.
8. **Unlisted.** P with land cover 13, 13, 13. `best`: label 1, final 2,143,000. `worst`: label 5, 2,343,000. The class is shown in both, as 13 is above 7. P with drainage code 7: `best` gives label 1, `worst` gives 4.
9. **Code 0 is not missing.** P with topsoil texture 0: label 5, whatever `missing` is. The final score is 2,343,000 + 20×20×25×3 = 2,373,000.
10. **Land cover.** 8, 8, 10 gives 8. 0, 12, 12 gives 12. 6, 8, 10 gives 6 with `lowest`, 10 with `latest`, no class with `none`. 0, 0, 9 gives 9 with every tie. 0, 0, 0 gives no class. With a class of 6 the default profile gives state 2, and an own profile shows the pixel.
11. **Distance.** A pixel of 8,700,000 cm². The nearest road is 2 columns away: n = 4, 34,800,000 < 36,000,000, so below 60 m: label 1. 2 columns and 1 row away: n = 5, 43,500,000: label 2. With 9,000,000 cm² and n = 4 the distance is exactly 60 m: label 2. On the road, n = 0: label 1. No road on the map: label 5.
12. **Wanted range** 5.5 to 7.2 for pH: 5.5 gives 1, 7.1999 gives 1, 7.2 gives 0, missing gives 1 with `best` and 0 with `worst`. Ranges "below 50" and "above 100": 49 gives 1, 50 gives 0, 99 gives 0, 100 gives 1. The range 7.5 to 5.5 is refused.
13. **Own profile** with themes 35, 20, 25, 10, 10. Everything is wanted except the rain: climate 100×(35 + 15 + 15) = 6,500, final 35×6,500 + 65×10,000 = 877,500: suitable. Only climate and distances wanted, as 40 and 10 of 100: final 500,000, not above the limit: unsuitable.
14. **Weights.** Five themes of 10 each add up to 50. `refuse`: refused. `accept`: a pixel with all labels 1 has 500,000 and is unsuitable.
15. **Site** of 100 pixels, 97 of them forest and 3 suitable, default profile. `leave`: K = 3, S = 3, suitable, confidence 10,000. `count`: D = 100, S = 3, unsuitable, confidence 9,700.
16. **Tie in a site.** K = 4, S = 2: suitable, confidence 5,000. K = 3, S = 1: unsuitable, confidence 6,666.
17. **Empty.** A site with K = 0: `leave` gives answer -1 and confidence -1; `count` with N = 5 gives unsuitable, 10,000. With N = 0: -1 for both. An area with no pixel inside: accepted, every state is 1.
18. **Names.** Aridity 2000: semi-arid. 1999.9999: arid. Aspect 337.5: north. 337.4999: north-west. 0: north.

## 12. Points that were left open

The second program was written from the words alone, and its author listed where they left room. These readings are part of the rule. They were settled on 27 December 2026, before any proof of this pipeline.

1. A map of yes and no holds 0 and 1. Any other number is refused.
2. A number out of range is refused outside the area too.
3. Outside the area every result is -1: the class, all scores and the class of land. The state is 1.
4. A slope above 90 is not refused, as it is within the ranges of section 1. It gets the last label.
5. A table in which no test and no "otherwise" gives a label has no worst label. It is refused.
6. The ranges of an own profile are within the limits of section 1, and whole metres for distances. A wanted code given twice is refused.
7. With `refuse`, all nine groups are checked, also in an own profile.
8. `N` counts every pixel of the site, also one outside the area.
9. An answer for a site needs the scale `site` or `own`. With `five` there is none: the answer and the confidence are -1.
10. The class of three years is never above 13.
