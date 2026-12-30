# Whole chains, 2: figures from shapes. The rule in words

For `dpr`, `stats_generator` and `computing` of CoRE Stack at revision `800ff992`. Draft of 30 December 2026. Each section takes the inputs of one entry of the catalogue and gives its final figures. The steps are proved already, one by one. What is asked for here is one program for each section in which every hand-over between the steps is inside the proof. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* says what CoRE Stack does. [boundary.md](boundary.md) says what is covered and [faults.md](faults.md) what looks wrong. Chains that start from tables are in [rule_1.md](rule_1.md), and nothing of it is needed here.

| Section | Entry | Final figures | Definition |
|---|---|---|---|
| 2 | 341 | watersheds of more than 400 ha, with their areas | only the code |
| 3 | 325 | watershed of each settlement and well, centre of the village | only the code |
| 4 | 289 | works by region, year and kind | only the code |
| 5 | 334 | largest stream order and catchment at a water body | only the code |
| 6 | 294 | length of the rivers and area of the waters and forests in an outline | only the code |

The order is that of the work we expect, the least first. Each section is one question and can be proved alone. All use sections 1 and 7.

## 1. Numbers, shapes and steps

A step that names a section of another rule is that section, unchanged but for two things. Its input can be an exact fraction, and it can be outside the range that the section gives to an input. A step refuses nothing by itself. The rules are

| | | |
|---|---|---|
| **places** | [places/rule_1.md](../places/rule_1.md) | sections 2 and 4 |
| **overlaps** | [overlaps/rule.md](../overlaps/rule.md) | sections 2 and 3, always with `steps` |
| **shapes** | [shapes/rule_1.md](../shapes/rule_1.md) | sections 3 and 4 |
| **zones** | [zones/rule_1.md](../zones/rule_1.md) | sections 2 and 4 |
| **sites** | [sites/rule_1.md](../sites/rule_1.md) | section 2, steps 1 and 2 |
| **texts** | [report_texts/rule_2.md](../report_texts/rule_2.md) | sections 1, 3 and 10 |
| **pipeline C** | [rule.md](../../pipelines/C/rule.md) | steps 6 to 8 |

- **Exact numbers are handed on.** A figure goes from one step to the next as an exact fraction. It is rounded once, when it is given out: *nearest* is the largest whole number that is at most v + 1/2. All comparisons use the exact numbers. Three roundings belong to the definition of a step and stay: the area K of a cell in overlaps section 3, `kx` and `ky` with the centre they are taken at in zones section 4, and the length of an edge in sites section 2.
- **Missing** is `M`, a mark and no number. *No answer* is `M` too, for a figure that does not exist.
- **Positions** are longitude and latitude on WGS 84 in units of 10^-15 degree, longitude from -180 to 180 and latitude from -60 to 60 degrees. A centre is given out in 10^-9 degree.
- **Centre and area** do not go by one definition. The area is that of the points that are in, so land in two parts counts once. In the centre each ring counts for itself, so that land counts twice, and a piece of a hole outside its part is taken away.
- **Outlines** are those of places section 2, with rings, parts and holes, and so is **in**: the west and the south side of a rectangle are in, the east and the north side out. An empty outline and a ring of one or two corners are allowed. All lines with one number are one region.
- **The centre of an outline** is that of zones section 4: `X / 3A`, `Y / 3A`, each to the nearest 10^-9 degree. It has no answer when `A` ≤ 0. A ring whose own `A` is 0, such as a figure of eight with equal halves, adds nothing. When rings nearly cancel, the centre can lie far away, even where no position is: section 3 gives it out as it is.
- **The scales of an outline** are `kx` and `ky` by the formulas of zones section 2, at the latitude of this rounded centre. An outline has no scales when it has no centre, when the centre is no position by the ranges above, or when it is more than 2 degrees wide or high, over all its corners, those of holes and of short rings too. Then the question is refused as *Centre*. Exactly 2 degrees are allowed.

> **CHOICE, exact numbers between the steps**, in all sections. *Code*: floating point.

## 2. Watersheds that are large enough (entry 341)

**Arguments.** `source` = `column`, `each` or `drawn`; `least`, an area from 0 to 10^17 cm². In the code `column` and 40,000,000,000, which is 400 ha.

**Input.** A list of 0 to 1,000,000 watersheds, each an outline or `M`, and a stored area in cm², 0 to 10^17, or `M`.

**Steps.**

1. The *drawn* area of each outline is its area by overlaps section 3, exact. For `M` it is missing. An outline that holds no point has 0.
2. Shapes section 3 with the exact drawn areas, the stored ones, `source` and `least`.

**Answer.** The numbers of the watersheds that remain, from 1, in the order of the list. For each watershed its reason, 0 to 4, and its area, nearest.

*Code*, `computing/local_compute_helper.py:1530-1547`: the areas are those of the map EPSG:6933, when no stored area is known at all. A blank one among known ones is dropped ([#1019](https://github.com/fplaunchpad/core-stack-backend/issues/1019)). An invalid outline goes through `buffer(0)` before (`:104-112`), which can leave a part of it: in example 2.6 one half. The function gives the area on in m², and both callers drop it. That is the local route. The route on Earth Engine always measures the outline, on the ellipsoid, and keeps those above 4,000,000 m² (`computing/lulc_X_terrain/utils.py:996-1009`), which is `drawn`. Both are in use, so near the limit they can keep different watersheds.

> **CHOICE, `source`.** *Code*: `column` in the local route and `drawn` on Earth Engine. We recommend `each`.

**Examples.** The strip from 13.5 to 13.51 degrees north has K = 1,197,746,466. A rectangle over its whole height and u units wide has 1,197.746466 · u / 10^6 cm². With u = 33,396,049,277,093 this is 400 ha less 0.0000045 cm², and one unit more is 400 ha and 0.0012 cm². These are L and G. T is 2u wide.

| | Outlines; stored | Remain; reason and area |
|---|---|---|
| 2.1 | L, G, T; none; `drawn` | 2, 3; 4, 0, 0. L and G both show 40,000,000,000. If the area were rounded first, G would be out |
| 2.2 | L, T, T; 401 ha, 400 ha, `M` | `column` 1, with the reasons 0 4 3; `each` 1, 3; `drawn` 2, 3 |
| 2.3 | `M`, an empty outline, T; 900 ha, 900 ha, `M`; `column` | 3; the reasons 1 2 0. No stored area counts, as both belong to watersheds that are out |
| 2.4 | T, T; `M`, `M`; `column` | 1, 2 |
| 2.5 | none | none |
| 2.6 | the figure of eight (78, 13.5), (78.02, 13.51), (78.02, 13.5), (78, 13.51) | both halves: 11,977,464,660 cm², reason 4 |
| 2.7 | one outline of twice the part T; `least` 0 | 80,000,000,000 less 0.00001, given as 80,000,000,000: the land counts once |

## 3. Watershed of a settlement and of a well, and the centre of the village (entry 325)

**Arguments.** `pick` = `largest` or `first`; `among` = `chosen` or `all`.

**Input.** *Watersheds*: numbered outlines, the numbers from 1 to 10^9. *Settlements* and *wells*: two lists of positions, each can be `M`. Water structures go with the wells. Each list has at most 10,000,000 lines.

**Steps.**

1. For each settlement places section 4 with `pick`: state 1 and a watershed, state 2 in none, or state 3 without a position.
2. The *chosen* watersheds are those that a settlement of state 1 has, each once.
3. For each well places section 4 with `pick`, among the lines of the chosen watersheds in the order of the list, or among all.
   The place of a region is that of its first line, also among the chosen.
4. For each chosen watershed the centre of its region.
5. The *centre of the village* is the centre of the outline with the parts of all chosen watersheds.

**Answer.** For each settlement its state and number, 0 without one. The chosen watersheds by growing number, each with its centre. The centre of the village, no answer when none is chosen. For each well its state and number.

*Code*, `dpr/gen_dpr.py:168-176`, `296-321`, `607-668`, `dpr/get_dpr_sectionwise_data.py:56-110`, `230-257`: `first` with sides for settlements, `first` without any side for wells, `chosen`. A settlement without a position stops the report ([#417](https://github.com/fplaunchpad/core-stack-backend/issues/417)). The centres have 8 decimals. Rejected and deleted settlements, wells and water structures are left out before (`dpr/gen_dpr.py:151-157`), and here the caller leaves them out. `first` is that of the lines: when a number has several lines and another number stands between them, the code can give the other one. The centre of a chosen watershed is that of its first line alone (`get_mws_table_data`), so 3.7 has (5, 5) in the table of the code; the centre of the village is that of all lines. No outline is repaired there: one that crosses itself beside another chosen one can stop the report with a `TopologyException` (seen with made-up outlines). The chosen stand in the order of their names as texts, `100_1` before `10_2`. The document passes the numbers through a text, see [faults.md](faults.md).

> **CHOICE, `pick`.** We recommend `largest`: then a settlement and a well at one place are in one watershed. *Code*: on a side the settlement is in the first and the well in none. As one `pick` is for both, no setting gives the answers of the code for wells on a side.
>
> **CHOICE, `among`.** *Code*: `chosen`, so a well elsewhere has no watershed ([#112](https://github.com/fplaunchpad/core-stack-backend/issues/112)). We recommend `all`.
>
> **CHOICE, watersheds that overlap.** A place in two parts counts twice in step 5. *Code*: once, in the centre of the union. Watersheds of one layer do not overlap but for slivers.
>
> **CHOICE, a centre for a village.** The centre is that of the watersheds and not of the settlements. *Code*: the same, under the words "Latitude and Longitude of the Village" ([#430](https://github.com/fplaunchpad/core-stack-backend/issues/430)).

**Examples.** Degrees. Watersheds 1 = (0, 0, 10, 10), 2 = (10, 0, 20, 10), 3 = (20, 0, 30, 10), as west, south, east, north. Each answer is state and number.

| | Input | Answer |
|---|---|---|
| 3.1 | settlements (5, 5), (25, 5), `M`, (50, 50); wells (15, 5), (5, 5), (25, 1), `M`; `largest`, `chosen` | 1 1, 1 3, 3 0, 2 0. Chosen 1 at (5, 5) and 3 at (25, 5). Centre (15, 5), which is in neither. Wells 2 0, 1 1, 1 3, 3 0. With `all` the first is 1 2 |
| 3.2 | settlements (10, 5), 1,000 units west of it, (30, 5) | `largest` 1 2, 1 1, 2 0. `first` 1 1, 1 1, 1 3. If positions were rounded to 8 decimals first, the second would be in 2 |
| 3.3 | watersheds 1 and 4 = (0, 0, 5, 10); settlement (2, 5) | 1 1 with both `pick`. 4 is not chosen, so the centre is (5, 5) |
| 3.4 | watersheds 1 and 4 = (5, 0, 11, 10); settlements (1, 5), (10.5, 5) | both chosen. Centre (6.125, 5), from areas 100 and 60. Of the union it would be (5.5, 5) |
| 3.5 | settlements `M`, (50, 50); a well (5, 5) | none chosen, no centre, well 2 0 with `chosen` |
| 3.6 | 7 = a ring of the two corners (40, 0), (42, 0), and 1; settlements (41, 0), (5, 5); a well (41, 0); `first` | 1 7, 1 1. 7 has no centre, and the village has (5, 5). Well 1 7 |
| 3.7 | 1 in two lines, (0, 0, 10, 10) and (20, 0, 30, 20); settlement (5, 5) | centre (18.333333333, 8.333333333) |

## 4. Employment works by region, year and kind (entry 289)

**Arguments.** `first` and `last`, years from 1900 to 2200, `first` ≤ `last`, at most 100 years; `unknown` = 0, 1 or 2; `shared` = 0 or 1; `least`, 0 to 1,000,000.

**Input.** *Regions*: numbered outlines, watersheds or villages, the numbers from 1 to 10^9, at most 10,000,000 lines. *Works*: at most 1,000,000, each a position or `M`, a stamp and a kind, both a text or `M`.

**Steps.**

1. The *regions of a work* are all numbered regions that it is in (places section 2). With `shared` = 0 only the one with the lowest number. A work without a position has none.
2. The year and the kind of a work: texts section 3. A missing year is no year, whatever its reason.
3. Pipeline C step 7, with the questions in its order: no year, *undated*; before `first` or after `last`, *other years*; kind 0 and `unknown` = 2, *left out*; no region, *outside*; else *counted*, 1 for each of its regions, in its year and kind. With `unknown` = 1 kind 0 becomes 7.
4. The *total* of a region is the sum of its counts. It is *low*, 1, when the total is below `least`, else 0.

**Answer.** For each region, year and kind, by growing kind from 0 to 7, the count, 0 when there is none; for each region total and low, by growing number; the five numbers of works, which add up to all works; and how many works have no position.

No step rounds.

*Code*, `stats_generator/utils.py:2807-2908` for watersheds, `2911-3112` for villages: points on a side are in no region. A work that two outlines hold counts in both. For watersheds the last year is left out ([#82](https://github.com/fplaunchpad/core-stack-backend/issues/82)), and a stamp needs a clock. Kind 0 is lost for both ([#80](https://github.com/fplaunchpad/core-stack-backend/issues/80), [#83](https://github.com/fplaunchpad/core-stack-backend/issues/83)). Kind 2 is lost for watersheds if it is written with two blanks, `HH,  Community`, and for villages if it is written with one. For watersheds, a work inside one of them whose stamp is missing stops the function ([#1035](https://github.com/fplaunchpad/core-stack-backend/issues/1035)); one outside all watersheds does not, and the villages leave such a work out. Here it is undated. A watershed without a dated work in the years has no line, and one whose works all have a lost kind has a line of zeros ([#447](https://github.com/fplaunchpad/core-stack-backend/issues/447)). For villages the rows of the result are matched by number and name, and no outlines are joined. So a work in two equal lines of one number counts twice there, and for watersheds too. Here it counts once, as the lines are one region. One number with two names is two rows in the code and one region here (read, not run). A village with number 0 gets a row in the code. Here 0 is no number of a region, so the caller leaves such villages out, and their works are outside, or gives them other numbers.

> **CHOICE, a work on a side** is in the region to its east, also on a slanting side, and on a side along a latitude in that to its north. So it is in exactly one when regions cover the land.
>
> **CHOICE, `unknown`, `shared`, the years**: pipeline C. *Code*: 2 and 1.
>
> **CHOICE, a work without a position** is outside. The last number says how many these are.

**Examples.** Regions 1 = (0, 0, 10, 10), 2 = (10, 0, 20, 10), 3 = (15, 0, 25, 10). Years 2019 to 2021. `unknown` 2, `shared` 1, `least` 1, unless said. The ten works:

| Position | Stamp | Kind |
|---|---|---|
| (5, 5) | `2019-07-05` | `Plantation` |
| (10, 5) | `05-Jul-19 12:04:33` | `PLANTATION ` |
| (16, 5) | `2020/1/1` | `Household Livelihood` |
| (5, 5) | `M` | `Plantation` |
| (5, 5) | `soon` | `Plantation` |
| (5, 5) | `2018-12-31` | `Plantation` |
| (5, 5) | `2022-01-01` | `Plantation` |
| (5, 5) | `2021-1-1` | `Un Identified` |
| (50, 5) | `2019-1-1` | `Plantation` |
| `M` | `2019-1-1` | `M` |

4.1: region 1, 2019, kind 3: 1. Region 2, 2019, 3: 1, and 2020, 6: 1. Region 3, 2020, 6: 1. Totals 1 2 1, low 0 0 0. Undated 2, other years 2, left out 2, outside 1, counted 3. One without a position. 4.2, `shared` 0: the same without region 3, whose total is 0 and low 1. 4.3, `unknown` 1: also region 1, 2021, 7: 1; left out 0, outside 2, counted 4. With 0 it is kind 0. 4.4, `least` 2: low 1 0 1. 4.5: a work 1,000 units west of (10, 5) is in 1. With the position rounded to 8 decimals it would be in 2. 4.6: region 1 in two equal lines: a work in it counts once. 4.7: no region: a dated work is outside. 4.8: no work, `least` 100: all totals 0, all low.

## 5. Largest stream order and catchment at a water body (entry 334)

**Arguments.** `grow`, 0 to 1,000,000 mm; `small`, 0 to 10^17 cm²; `take` = `centre` or `touched`. On Earth Engine the code has 15,000, 9,000,000 and, as we read it, `centre`. In its local route it has no margin, so `grow` 0, and `touched`.

**Input.** The outline of one body, and two maps, of stream order and of catchment, each with `x0`, `y0`, `dx`, `dy` and its rows, as in shapes section 4.

**Steps.**

1. The scales `kx` and `ky` of the outline (section 1).
2. The *area* of the body in cm² is the area in square degrees of the points that are in it, times `kx` · `ky` / 100, exact. It is the `area` of shapes section 2 with `odd`, before that is rounded.
3. Shapes section 4 with `kx`, `ky` and this exact area. So the margin is `grow` when the exact area is below `small`, and else 0.

**Answer.** For each map the largest value, `M` without one, the number of pixels taken, and how many of them have a value. Then the area, nearest, the margin of step 3, also with `touched`, where it has no effect, the centre, `kx` and `ky`.

*Code*, `computing/utils.py:819-842`, `867-916`, on Earth Engine. The same two figures come from local files in `computing/surface_water_bodies/swb3_local.py:69-93`, which is entry 137: without a margin and a simpler outline, with every pixel that is touched, and with -999 read as no value. So the two routes can give a body different figures. On Earth Engine, before the margin it draws a simpler outline, "within 1 m". How it chooses the corners is not written down, so it cannot be a rule, and it is not here. A pixel without a value counts as 0, also beside values below 0, and a body without a pixel gives 0. The pixels are of 30 m, but for a very large body Earth Engine may take larger ones (`bestEffort`). Here they are those of the map.

> **CHOICE, the simpler outline** is left out. It can matter only for centres of pixels within 1 m of the line that decides, and for a body whose area is so near to `small` that a border moved by up to 1 m decides. In Chintamani it hardly matters: of the 90,985 corners of the 2,676 published bodies it removes 8, with shapely in the place of Earth Engine. No body changes sides of 900 m², and none takes another pixel at 21 places of a made-up grid of 30 m.
>
> **CHOICE, `take`, nothing found, `small`**: shapes section 4.
>
> **CHOICE, one centre for a body in several parts.** The scales are those of the common centre. They do not change by more than 0.45% for a degree of latitude at 13.5°.

**Examples.** The centre is at 13.5°, so `kx` = 108,263,475 and `ky` = 110,634,813. Both maps have `x0` = 78, `y0` = 13.50045 and pixels of 0.0003 degree, three rows and two columns. A pixel of the first column has its centre 0.00015 degree east of 78, those of the second 0.00045. Orders 1 2, 3 4, 5 6. Catchments 9 9, 7 9, `M` 9. The body is (78, 13.49965, 78.0001, 13.50035). Its east side is 5,413.17 mm from the first centres. `grow` 15,000, `small` 9,000,000, `centre`.

| | Change | Answer |
|---|---|---|
| 5.1 | none | order 5, 3 pixels, 3 with a value; catchment 9, 3, 2. Area 8,384,397, margin 15,000, centre (78.00005, 13.5) |
| 5.2 | `grow` 5,413; 5,414 | order `M`, 0, 0; 5, 3, 3 |
| 5.3 | `small` 8,384,396; 8,384,397 | the exact area 8,384,396.5... is not below the first and below the second: margin 0; 15,000 |
| 5.4 | `touched` | 5, 3, 3 and 9, 3, 2 |
| 5.5 | the body from 13.4996 to 13.5004, 93,924,470,093 units wide; one unit wider | both areas show 9,000,000. The first is below it: margin 15,000, order 5. The second is not: margin 0, order `M`. If the area were rounded first, both would be `M` |
| 5.6 | the square (77, 12.5, 79, 14.5); `small` 479,108,372,454,207; one more | its area is exactly 4 · `kx` · `ky` / 100 = 479,108,372,454,207 cm², so on the limit: margin 0. Then 15,000 |
| 5.7 | orders `M` 1, `M` 1, `M` 1; the second map without rows | `M`, 3, 0; `M`, 0, 0 |
| 5.8 | a line of two corners; the square of 5.6 a millionth of a degree wider; the figure of eight of example 2.6 | *Centre* each time |

## 6. Rivers, waters and forests in an outline (entry 294)

**Input.** The *outline* of a watershed or tehsil. *Lines*: a list of rivers, each a name, a text or `M`, and a list of parts, each a list of corners that are joined one to the next. *Polygons*: a list of lakes, reservoirs, forests or river areas, each a name and an outline. At most 1,000,000 lines and as many polygons. There is no argument.

**Steps.**

1. The scales `kx` and `ky` of the outline (section 1).
2. The *length of a line* is the sum over its edges of share times length, by sites section 2, steps 1 and 2, in thousandths of a mm, exact. There is no order and no weight.
3. The *rivers* are the groups of lines with one name: texts section 10, with every type `M`. The length of a river is the sum of the exact lengths of its lines.
4. The *area* of a polygon is the area of the points that are in it and in the outline, by overlaps section 3, exact. Polygons are not grouped.

**Answer.** For each river in the order of texts section 10, without a name last, its first line, counted from 1, and its length in whole mm, nearest. For each polygon in the order of the list its area in cm², nearest. Then the centre, `kx` and `ky`.

*Code*, `dpr/gen_mws_report.py:61-125`, `649-680`, `744-755`, `783-960`, and the same in `gen_tehsil_report.py`: lengths and areas are taken on the map EPSG:3857, where a length at 13.5° is 3% and an area 6% too large ([#35](https://github.com/fplaunchpad/core-stack-backend/issues/35)). Names are taken as they are written. A line along a side counts for the watersheds on both sides. For a tehsil the outline is first made 0.005 degree wider. When the wider outline has several parts its holes are filled, and when it has one part they stay (`gen_tehsil_report.py:516-526`). A line that runs over one stretch twice counts it once there, and twice here; two equal lines count twice in both. A lake in an outline of several pieces is in the list once for each piece, and here it has one sum. Here the outline is taken as it is given: the wider one and the choice of what is named are entry 296.

> **CHOICE, a river that is a polygon** has an area here and no length. *Code*: its length is that of the whole edge of the piece in the outline, so both banks, and the cut along the side of the outline ([#429](https://github.com/fplaunchpad/core-stack-backend/issues/429)). A river that is there as a line and as a polygon is named twice.
>
> **CHOICE, the names** are cleaned, so `Asha Nadi` and `asha-nadi` are one river, and lines without a name are one group. *Code*: those are not read at all.
>
> **CHOICE, a river that is not in the outline** has the length 0, and a polygon the area 0. *Code*: neither is in the list.
>
> **CHOICE, one scale for the outline.** At 13.5° a length to the east is off by 0.1% for each quarter of a degree from the centre. For a tehsil that is enough to change the first decimal of a km of a river of 50 km or more.

**Examples.** The outline is (78, 13.495, 78.01, 13.505), with its centre at 13.5°. A line to the east from 77.99 to 78.03 is 0.04 · `kx` = 4,330,539 mm long, and a quarter of it is in. One to the north from 13.49 to 13.51 is 2,212,696.26 mm long, and half of it is in.

6.1. Seven lines: `Asha Nadi` at 13.5; without a name at 13.5; `asha-nadi` at 13.501; `Asha Nadi` at 13.499; `Kala` along the west side; `Bela` along the east side; `NA` at 13.6. Rivers, as first line and length: 1, 3,247,904 (three times 1,082,634.75 is 3,247,904.25); 6, 0; 5, 1,106,348; and without a name 2, 1,082,635. If the length of each line were rounded first, the first would be 3,247,905. 6.2. Polygons: (78.005, 13.5, 78.015, 13.505); one far away; the first again; an empty outline: 2,994,366,165, 0, 2,994,366,165, 0. This is 0.005 · 0.005 · 100,000 · K, with K = 1,197,746,466. 6.3. No line: no river. 6.4. `Asha` with a part of one corner, and `Asha` without a part: 1, 0. 6.5. One line with the part of 6.1 twice: 2,165,269.5, given as 2,165,270. 6.6. An empty outline: *Centre*.

## 7. What is refused

A question is refused as a whole, with the first reason that holds, and gives no figures. All its inputs are looked at, also those that play no part in the answer.

1. *Argument*: an argument that is not one of the words or numbers named, or not in its range; `first` above `last`, or more than 100 years.
2. *Size*: a list that is longer than its section says; the parts, rings and corners of all outlines and lines of the question, each counted as one, more than 100,000,000 (an outline without a part counts 0, and the positions of settlements, wells and works do not count here); in section 5 more than 1,000,000,000 pixels in both maps together, or two rows of one map with different lengths; a text of more than 1,000 characters before cleaning.
3. *Range*: a position or a corner of a grid out of range; a number of a region not from 1 to 10^9; a stored area out of range (a drawn one can be larger, and is not asked); `dx` or `dy` not from 1 to 10^15; a value of a map not from -10^15 to 10^15.
4. *Centre*, only in sections 5 and 6: the outline has no scales. There is then no place to take a scale at, which is a fault of the data. An outline that has scales is not refused when no point is in it, as a ring that goes round twice: its area is 0.

A list of stored areas that is not as long as that of the outlines is *Size*. A value that is not whole, or `M` where it is not named, is no input.

**Examples.** 7.1: `least` = -1 and a corner at 60.001°: *Argument*. 7.2: the corner alone: *Range*. 7.3: one outline and no stored area: *Size*. 7.4: section 3 with the number 0 and an empty outline: *Range*. 7.5: `first` 2020, `last` 2019: *Argument*. 7.6: 1900 to 2000: *Argument*, as these are 101 years. 7.7: section 5 with rows of one and two values: *Size*. 7.8: an empty body and `dx` = 0: *Range*, before *Centre*. 7.9: a stamp of 1,001 characters: *Size*.

## 8. What a reader of the figures has to look at

- **The area of a watershed that decides** in section 2 can be a stored one of another measure. With `each` a list has two measures side by side.
- **The centre of a village** can lie outside all its watersheds, and far from every settlement. Example 3.1.
- **A settlement on a side** goes to the east or north. Its place is often known to some metres only.
- **Outside, undated and left out** are works too. The table alone does not say how many were lost.
- **A count of works by watershed and one by village** do not have to agree: villages overlap, and do not cover all of a watershed.
- **A body without a pixel** has no order. It is not a body without a stream.
- **The length of a river is that inside the outline**, and that of the lines on the map. A river that is drawn with few corners is shorter.
- **Length 0** can be a river along the east or north side.
