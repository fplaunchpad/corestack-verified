# Whole chains, 3: the entries that count in part. The rule in words

For `dpr` and `computing` of CoRE Stack at revision `800ff992`. Draft of 30 December 2026. The form is that of [rule_1.md](rule_1.md) and [rule_2.md](rule_2.md): each section takes the inputs of one entry of the catalogue and gives its final figures, with every hand-over inside. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* says what CoRE Stack does, and whether that was *run* or only *read*. The runs are in [compare_3.py](runs/compare_3.py). [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong.

## The six entries on one page

| Entry | Final figure | Proved already | Missing step | Is the code called? | One question? | Judgement |
|---|---|---|---|---|---|---|
| 295 position-in-region | one of four sides, or "centre", for each town and hill | the side, from a given centre; the centre of an outline | none, only the hand-over | yes, in both reports. **The side is then dropped**: the texts name the places only | exact | **write**, section 2. The smallest |
| 296 osm-buffer-and-top-waterbodies | the waters, forests, towns, hills and ridges that are named, with areas | areas shared with an outline; the largest of a list | the outline made wider by 0.005 degree | yes, in both reports. Lakes, forests and rivers are often lost before ([#413](https://github.com/fplaunchpad/core-stack-backend/issues/413)) | exact. The margin is a polygon with whole corners, so the wider outline is one more outline | **write**, section 4 |
| 309 compactness | perimeter over that of a circle with the same area, two decimals | the quotient, from a given P and A; the length of an edge; `kx`, `ky` | the sum of the edges | yes. The page shows the perimeter and **not the compactness** | exact, with π to 85 places. "Not decided" cannot happen | **write**, section 3 |
| 315 pattern-rule-engine | the patterns of each watershed, their number, the patterns of the tehsil | the table of conditions; totals, means, shares, trends; codes of names; lists of villages | none, only the hand-overs | yes, by the reports of the tehsil and of the village | exact. It is one calculation: eight ways to reduce a row, then one table | **write**, section 5. The largest |
| 333 waterbody-geometry-cleanup | a cleaned outline | the pixels of the body with its margin; 334 in full | the simpler outline "within 1 m" | only by the function of 334, which gives out two numbers and no outline | no. The corners of the simpler outline are in no document, and bounds would leave open every pixel near the line | **leave in part**, section 7 |
| 335 invalid-geometry-repair | repaired outlines, and which remain | which points are in; the area; which remain | the edges | yes, by many of the local pipelines | exact. The set of points determines the edges and corners, as fractions | **write**, section 6. It needs a new proof and no hand-over |

Two answers to the hard points. **An outline as an answer** can be stated without naming a method: the edges that part the points inside from those outside, no two of which cross. There is exactly one such list. The answer joins them to rings and parts, by conditions that name no method either. **A perimeter** is a sum of roots, but each edge is rounded to a thousandth of a millimetre by the definition of its step, so the sum is a whole number, and only π is left.

The order that we suggest is 295, 309, 296, 315, 335.

## 1. Numbers, shapes and steps

Section 1 of [rule_2.md](rule_2.md) holds for sections 2, 3, 4 and 6: units of 10^-15 degree, outlines, **in**, exact fractions between the steps, *nearest*, the centre and the scales `kx`, `ky` of an outline. Sections 1 and 2 of [rule_1.md](rule_1.md) hold for section 5: cells with a reason, `gaps`, areas in cm². In both, `M` is a mark and no number. The reasons are 0 known, 1 no layer, 2 no line, 3 differ, 4 blank, 5 no answer. T1 is [report_texts/rule_1.md](../report_texts/rule_1.md), T2 is [rule_2.md](../report_texts/rule_2.md) beside it.

One more rounding belongs to the definition of a step: in section 3 a drawn area is a whole number of cm².

## 2. On which side of the middle a place lies (entry 295)

**Argument.** `axis` = `centre` or `single`. In the code `centre`.

**Input.** The *region*: a list of 1 to 1,000,000 watersheds, each with its outline, all those of a tehsil or a single one. The outline of the region has the parts of all of them, one after the other. *Places*: at most 1,000,000, each a position or `M`. They do not count among the parts, rings and corners of section 8.

**Steps.**

1. The *exact centre* of the outline is X / 3A and Y / 3A of zones section 4, before it is rounded. There is none when A ≤ 0.
2. For each place T1 section 5 with this centre and `axis`: 0 centre, 1 north, 2 north east, 3 east, 4 south east, 5 south, 6 south west, 7 west, 8 north west.

**Answer.** For each place its side: `M`, no answer, when there is no centre; else `M`, blank, for a place that is `M`. Then the centre, to the nearest 10^-9 degree, or `M` twice when there is none. A side that is `M` has its reason beside it, 5 for no answer and 4 for blank. A centre far north, or a region wider than 2 degrees, is not refused here, as no scale is used.

A place east of the centre has 3A · x > X. So no root, no scale and no rounding is needed.

*Code*, `dpr/gen_tehsil_report.py:126-146`, `553-583`, `dpr/gen_mws_report.py:125-145`, `678-724`: `centre`. The region is the tehsil, also in the text about one watershed. It is made 0.005 degree wider first, which moves its centre a little. When it is in several pieces, the centre is that of the first piece alone, with its holes filled; a single piece keeps its holes. Only places inside are looked at, in any of the pieces. *Run*: both functions work out the side of a made-up town, and neither text has it. A place at the very latitude of the centre was "south east" there, by the last digit of a floating number.

> **CHOICE, `axis`.** We recommend `single`: "north" is more use than "centre" for a town that is 20 km due north.
>
> **CHOICE, the centre** is that of the whole outline without a margin. *Code*: of the first piece with it. Watersheds that overlap count twice in the centre, and those of one layer do not overlap but for slivers.

**Examples.** Degrees. The outline is (0, 0, 10, 10) and (10, 0, 20, 10), as west, south, east, north. Its centre is (10, 5). `single` unless said.

| | Input | Answer |
|---|---|---|
| 2.1 | (12, 7), (12, 3), (8, 3), (8, 7), (10, 9), (12, 5), (10, 5), `M` | 2 4 6 8 1 3 0 `M` blank. With `centre` 2 4 6 8 0 0 0 `M` |
| 2.2 | the triangle (0, 0), (1, 0), (0, 1); (0.3333333332, 0.5) | 8. The centre is at 1/3. Rounded it is 0.333333333, and the place would be in the north east |
| 2.3 | a line of two corners; (5, 5), `M` | `M` no answer twice |
| 2.4 | (0, 0, 10, 10) and (5, 0, 11, 10); (6, 7) | 8: the centre is at 6.125. That of the union is at 5.5 and would give 2 |
| 2.5 | (0, 0, 10, 10) and (20, 0, 30, 20); (15, 15) | 8. The centre (18.333333333, 8.333333333) is in neither |
| 2.6 | 9,999 places `M`, then (12, 7) | `M` blank 9,999 times, then 2 |
| 2.7 | only the first part of the outline; (8, 7) | 2, where the whole gives 8 |

## 3. Compactness (entry 309)

**Argument.** `area` = `stored` or `drawn`. In the code `stored`.

**Input.** The outline of one watershed, and its stored area in cm², 0 to 10^14, or `M`.

**Steps.**

1. The scales `kx` and `ky` of the outline.
2. The *length* of each edge of each ring, those of holes too, and the edge from the last corner to the first: sites section 2, step 1, a whole number of thousandths of a mm. A ring of two corners counts there and back, and one of a single corner is 0. P is their sum.
3. The area A is the stored one, or with `drawn` that of the points that are in the outline, by overlaps section 3, to the nearest cm². It has no limit of its own.
4. The *compactness* in hundredths is the largest whole k from 1 on with (2k - 1)² · π · A · 10^6 ≤ 100 · P², and 0 when there is none. This is T1 section 4 with P in thousandths of a mm.

**Answer.** k with its reason: `M` blank, 4, when A is `M`, and `M` no answer, 5, when A is 0, also when a drawn area is 0 only after its rounding. A k of 0 is a figure and is given as 0. In all these cases the rest of the answer is given too. Then P in mm, nearest, A, the centre, `kx` and `ky`.

**It is always decided.** P and A are whole. By the limits of section 8, 100 · P² is below 1.2 · 10^41. No fraction p / q with such a p is nearer to π than 3 · 10^-81, by the continued fraction of π. So bounds of π with 85 places decide every question, and there is no tie.

*Code*, `dpr/gen_mws_report.py:3398-3453`: the stored area with two decimals of a hectare; the outline is fetched from GeoServer, and its length is taken in EPSG:3857, so that perimeter and compactness are too large ([#411](https://github.com/fplaunchpad/core-stack-backend/issues/411)). Of several lines with one `uid` only the first is taken. When the stored area is missing or 0, the perimeter is not given either. *Read*: `compactness` goes to the page (`dpr/api.py:466`), and no template has it. The formula was *run*, not the function: for the 114 watersheds of Chintamani it gives 5 to 9 hundredths more than the rule.

> **CHOICE, `area`.** We recommend `drawn`, so that P and A are of one outline.
>
> **CHOICE, all edges count.** *Code*: the same. A side that two parts share counts twice (3.3), and the edge of a hole counts (3.4). In Chintamani 14 of 114 watersheds have several parts or a hole.
>
> **CHOICE, the outline as it is drawn.** *Code*: the same. It follows the pixels of the map of heights, so a slanting border is drawn as a staircase, up to 41% too long (3.5).
>
> **CHOICE, one scale for the outline.** For the 114 watersheds the perimeter is within 6 · 10^-6 of that on the ellipsoid.

**Examples.** The square (78, 13.495, 78.01, 13.505) has its centre at 13.5°, so `kx` = 108,263,475 and `ky` = 110,634,813. Its sides are 1,082,634.75 and 1,106,348.13 mm. A is 5 · (1,197,795,383 + 1,197,746,466) cm². `drawn` unless said.

| | Input | k; P in mm; A |
|---|---|---|
| 3.1 | the square | 113; 4,377,966; 11,977,709,245 |
| 3.2 | the square, `stored` 12,051,186,634; one more; 0; `M`; 10^14 | 113; 112; `M` no answer; `M` blank; 1 |
| 3.3 | the square cut in two parts at 78.005 | 170; 6,590,662; the same A |
| 3.4 | the square with the hole (78.004, 13.498, 78.006, 13.502) | 153; 5,696,098; 11,019,492,505 |
| 3.5 | the half below the slanting line, as a triangle; as ten steps of 0.001° | 136; 3,736,931; 5,988,915,769. 152; 4,377,979; 6,587,801,231. The steps are as long as the whole square is around |
| 3.6 | a line of two corners | refused, *Centre* |

## 4. Waters, forests and places that are named (entry 296)

**Arguments.** `margin`, 0 to 10^13 units, which is 0.01 degree; `round`, 1 to 64; `order` = `area` or `list`; `least`, 1 to 10^17 cm²; `top`, 0 to 1,000,000; `unit`, 1 to 10^9 cm². In the code, for the waters of the watershed report: 5 · 10^12, 16, `area`, 1 ha, 5, and a tenth of a hectare.

**Input.** The *outline* of the region. *Polygons*: a list of outlines, all waters or all forests. *Lines*: a list of ridges, each a list of parts, each a list of corners joined one to the next. *Places*: towns or hills, each a position or `M`. Each list has at most 1,000,000 entries. Names are the caller's: the answer has places in the lists.

**The margin.** Let m be `margin` and n be `round`. D is the smallest convex shape that holds these 4n corners: for j from 0 to n - 1 the corner (nearest m · (n² - j²) / (n² + j²), nearest 2 · m · n · j / (n² + j²)), and what comes of it by one, two and three turns of 90 degrees, each from (x, y) to (-y, x). All corners are on a circle with the radius m, but for the rounding. The *wide outline* is the outline, and with m > 0 also all points p for which a point s on one of its edges has p - s in D or on its border.

So for each edge the wide outline has one more piece: the convex hull of D moved to its two ends. Its corners are whole units. A piece has its whole border, also the north and the east side, which a part of an outline has not: what lies exactly `margin` away is in. For areas this makes no difference, and overlaps section 3 takes the pieces as further parts. For a line in step 3 and a place in step 4 it does: a line along the outer border of a piece is inside.

**Steps.**

1. The *area* of each polygon is that of the points that are in it and in the wide outline, by overlaps section 3, exact.
2. A polygon is *large* when its exact area is at least `least`. T1 section 6 with the exact areas: the first `top` of the large ones, the largest first and of equal ones the earlier in the list. With `order` = `list` the answer has the first `top` of the large ones in the order of the list, whatever their sizes, and in that order.
3. A line is *inside* when a piece of one of its edges with a length above 0 is in the wide outline.
4. A place is *inside* when it is in the wide outline.

**Answer.** For each chosen polygon its place in the list from 1, its area in cm², nearest, and in `unit`, nearest, both from the exact one. The number of large ones. `cut`, 1 when `order` is `area` and the first one left out has exactly the area of the last chosen one, else 0. With `top` 0 none is chosen, and `cut` is 0. The area of every polygon, nearest. 1 or 0 for each line and each place; a place `M` is `M`, blank.

*Code*, `dpr/gen_mws_report.py:61-125`, `628-960`, `dpr/gen_tehsil_report.py:512-645`. *Run* with stand-ins for GeoServer, the sheet and the database:

- The text about the tehsil uses the margin, for areas too. So a lake 100 m outside is said to lie "within the Tehsil". For Chintamani the margin adds 11.8% of land.
- The part of the text about one watershed uses no margin for polygons and lines. Its towns and hills are those of the wide tehsil ([#415](https://github.com/fplaunchpad/core-stack-backend/issues/415)).
- A lake that lies in two pieces of the region is named twice, with an area each. Here it is one, with the sum.
- Waters: `area` and 5 in the watershed report, `list` and all in that of the tehsil. Lakes come before reservoirs. Forests: `list` and 1 in both, so a small forest can stand for a large one.
- Areas are in EPSG:3857 ([#35](https://github.com/fplaunchpad/core-stack-backend/issues/35)). `least` is included.

*Read*: a region in several pieces loses its holes for the areas and keeps them for the places.

> **CHOICE, `margin`.** *Code*: 0.005 degree, about 550 m, for the tehsil. We recommend 0 where the text says "within".
>
> **CHOICE, `round`.** The arcs of the code are polygons too, with 16 corners in a quarter of a circle, and where these lie depends on each edge. The rule fixes them. With 16, D misses the circle by at most 0.2% of the margin, about 1 m, and the wide outlines of 60 made-up triangles differ from those of the code by at most 0.09% of their area.
>
> **CHOICE, forests.** We recommend `area`.
>
> **CHOICE, rivers.** Their lengths are entry 294. With a margin the caller of 294 would have to give the wide outline, so ask it with the outline alone.

**Examples.** The outline is o = (78, 13.5, 78.01, 13.51). K = 1,197,746,466 cm² is the area of 0.001 by 0.01 degree there. Polygons: 1 (78.009, 13.5, 78.011, 13.51), half of it outside; 2 (78.01, 13.51, 78.02, 13.52), which touches a corner; 3 (78.0042, 13.5, 78.0052, 13.51). `least` 1 ha, `top` 5, `unit` a tenth of a hectare. "Wide" is a margin of 0.005 degree.

| | Change | Answer |
|---|---|---|
| 4.1 | margin 0 | 1 and 3, each K, 120 tenths; 2 large; areas K, 0, K. With `top` 1: 1, and `cut` 1. With `list` too, but `cut` 0 |
| 4.2 | wide | areas 2K, 2,347,431,776, K; chosen 1, 2, 3. With `round` 1 the second is a triangle: 0.0000125 square degrees, 1,497,121,891 |
| 4.3 | margin 0; a second part (78.03, 13.5, 78.04, 13.51); one lake (78.004, 13.5, 78.036, 13.51) | 12K: 6K in each part |
| 4.4 | margin 0; two polygons over the whole height from 78 on, 83,490,123,192 units wide and one unit wider | both show 100,000,000. Only the second is large |
| 4.5 | places (78, 13.505), (78.01, 13.505), (78.015, 13.505), one unit east of this, (78.0135, 13.5135), `M` | margin 0: 1 0 0 0 0 `M`. Wide: 1 1 1 0 1 `M`. With `round` 1: 1 1 1 0 0 `M` |
| 4.6 | ridges: from (77.99, 13.505) to (78.02, 13.505); along the east side; along 78.012, with a second part of one corner; from (78.015, 13.505) to the east | margin 0: 1 0 0 0. Wide: 1 1 1 0, as the last has one point in common only |
| 4.7 | margin 0; 9,999 times polygon 2, then polygon 1 | 10,000; one large |
| 4.8 | an outline without a part, wide; no polygon | none chosen, 0 large, each time |
| 4.9 | `round` 2 | D has the corners (5, 0), (3, 4), (0, 5), (-4, 3), (-5, 0), (-3, -4), (0, -5), (4, -3), in thousandths of a degree |

## 5. The patterns of a tehsil, from its layers (entry 315)

**Is it one calculation?** Yes. The code reads a table and reduces each row of a sheet in one of a few ways, whatever the pattern. T1 section 12 is its second half, and T1 sections 15 and 16 are its first. A question with the table as data stays right when somebody adds a pattern.

**Arguments.** `W`, 0 to 100,000. The *figures* and the *table* below. `unknown` = `open` or `fails`. `unrated` = `stressed` or `blank`: with `blank` the code 4 of the table `groundwater`, not assessed, is a blank cell, as in T1 section 17. `crit`, 0 to 10^9. In the code `fails`, `stressed` and 384,145,882.

**Input.**

- *Columns*: each gives for each of the `W` watersheds a row of 1 to 1,000 cells, one for each year, equally many for all watersheds. The unit of a column is the caller's: an amount from -10^14 to 10^14.
- *Names*: columns with one text for each watershed, or a missing cell.
- *Lists*: the layer of villages by watershed, as in [rule_1.md](rule_1.md) section 8. A list has at most 10,000 entries, and one below 1 is no village.
- *Values*: layers by village with one amount or `M`.

**A figure** has a `kind`, columns, and its own `gaps`, also where that has no effect. `years` has a `limit` too, a whole number from -10^16 to 10^16, and `name` has a `table`. There are 0 to 1,000 figures.

| `kind` | Columns | Figure of a watershed |
|---|---|---|
| `mean` | one | `mean` of its cells |
| `trend` | one | `trend` with `crit`: -1, 0, 1, no answer below 5 known years |
| `part` | two, with the same years | `ratios`: the mean over the years of first / second, where the second is above 0 |
| `total` | 1 to 20 | `total` over all cells, column by column |
| `years` | 1 to 20, with the same years; `limit` | `total` over the years of the test whether the sum of the year is at least `limit`. The sum of a year is `strict` |
| `there` | one, with one cell | 1 when there is a line: reasons 0, 3, 4. 0 for no line. Else `M` with its reason |
| `name` | one of the names; `table` | the code of T1 section 16 |
| `village` | one of the values | for each different village of the list, in the order in which they first come, its cell. A missing list is absent with its reason |

`mean`, `trend`, `ratios`, `total` are T1 section 15, exact. `village` is of the kind `any` of T1 section 12, all others `one`. A value that stands once is the `mean` of a column with one year.

**The table** has 0 to 100 patterns, each with `counted`, 0 or 1, and 1 to 20 conditions: a figure, one of =, ≠, >, <, ≥, ≤, and a limit, a fraction with the ranges of T1 section 12: above from -10^300 to 10^300, below from 1 to 10^300.

**Steps.** 1. All figures. 2. T1 section 12 with the exact figures, the table and `unknown`. With `fails` an absent list fails too. 3. For each pattern, how many watersheds it holds in, and in how many it is unknown.

**Answer.** For each watershed: each pattern as 1, 0 or `M` with a reason, and how many of its conditions hold; the *intensity*, the number of patterns with `counted` 1 that hold, and how many of these are unknown. For each pattern the two numbers of step 3, and 1 when it is a pattern of the tehsil, that is when the first number is above 0, else 0.

**The published table** is that of T1 section 12, with these kinds: `name` and `trend`; `years` of moderate and severe drought with 5 weeks and `mean` of the dry spells; `part` of rabi and whole and `trend` of the whole; `total` of the two losses of farmland, `total` of the change of crops, `total` of the trees lost, all three `strict`; `there` for mines; `village` twice; `total` of the works. The rest is `skip`.

*Code*, `dpr/gen_tehsil_report.py:718-1410`, `dpr/utils/block_patterns.json`. *Run* beside the rule with this table on 606 made-up tehsils of 1 to 90 watersheds with 5 to 8 years, some with 7 of 10 values blank: 27,493 figures. On these they differ in two ways.

- A blank class of extraction is under stress in the code ([#224](https://github.com/fplaunchpad/core-stack-backend/issues/224)). Here it is blank.
- The code lists "few works" for the tehsil only if a marked watershed has a village, and "castes" only if people live in the marked villages. Here the marks decide.

They also differ on tables that the 606 tehsils do not contain. Each was *run* on a small table.

- A watershed whose works are all blank has the total 0 in the code, which then lists "few works". Here the figure is blank.
- `Saline`, and `safe` with a space behind it, are under stress in the code. Here the first has no answer and the second is safe.
- Of two lines of a village that differ, the code takes the first. Of two lines of a watershed, one that meets the condition is enough. Here lines that differ are a missing cell with its reason.
- A village with the number 0 is a village in the code.
- For a trend the code takes the years in the order of the columns of the sheet and does not sort them. For the means it sorts them.
- The code computes with floating-point numbers. Of 1,319 made-up means of shares that are exactly 30 percent, 12 come out below it there, and a mean below 30 meets the condition.

In the code the watersheds that get an intensity are those of the sheet of cropping intensity. A watershed that stands only in another sheet can still make a pattern one of the tehsil (run). If another sheet is missing, its patterns fail, and the report does not say so (run). Without the sheet of cropping intensity nothing is returned (read). *Read*: for the class of a text column, "not equal" to a number is taken as "equal" ([#924](https://github.com/fplaunchpad/core-stack-backend/issues/924)), and =, ≥ and ≤ hold for nothing. The published table uses neither.

> **CHOICE, `unknown`.** We recommend `open`, with the number of the unknown ones shown.
>
> **CHOICE, `gaps` for each figure.** *Code*: a sum of two columns needs both, and works leave a blank out.
>
> **CHOICE, no line in the layer of mines** means no mine. If the layer covers only some of the watersheds, give the others as no layer.
>
> **CHOICE, `unrated`.** We recommend `blank`, as the state is then unknown.
>
> **CHOICE, one village for each of the two shares, and few years**: T1 section 12.
>
> **CHOICE, words of the page.** The names that are shown for the patterns follow from their numbers and are outside.

**Examples.** The published table, five years, `open`, lists 1: 11, 12 and 2: `M`. Castes 11: 10, 12: 18 percent; tribes 11: 34, 12: 5. Areas in hectares.

| Watershed | 1 | 2 |
|---|---|---|
| Class; change of the groundwater | `Critical`; 5 4 3 2 1 | `No Data`; 5 `M` 3 `M` 1 |
| Moderate; severe; dry spells | 3 5 0 0 0; 2 0 0 0 0; 2 each year | 9, then `M`; 0 each year; 3, then `M` |
| Water in rabi; whole | 1495 1196 897 598 299; 5000 4000 3000 2000 1000 | 0, then `M`; 0, then `M` |
| Farmland to barren, to scrub; crops changed; trees | 15, 16; 30; 51 | `M`, 16; 31; `M` |
| Mines; works | no line; 60, 39 | a line with `M`; `M`, `M` |

Watershed 3 has no line in any layer.

| | Input | Patterns in the order of the table; conditions that hold; intensity, unknown |
|---|---|---|
| 5.1 | 1 | 1 1 1 0 1 0 1 1; 2 2 2 1 1 0 2 1; 4, 0. The share of rabi is 299/1000 |
| | 2 | blank, 0, no answer, blank, blank, 1, blank, blank; 0 1 0 1 0 1 0 0; 1, 4. One known year cannot have two droughts, so the second fails |
| | 3 | no line but for mines, which is 0; all 0; 0, 5 |
| | the tehsil | holds in 1 1 1 0 1 1 1 1, unknown in 2 1 2 2 2 0 2 2 |
| 5.2 | with `fails` | 2 has only mines, 3 nothing. No pattern is unknown |
| 5.3 | 1 and 999 watersheds like 3 | stress holds in 1 and is unknown in 999. Mines: 0 and 0 |

Single conditions:

5.4. `part` < 3/10: 3 of 10 fails. 2,999,999 of 10^7, and a year without water, holds. 1 of 10 and 2 of 5 has the mean 1/4 and holds; 3 of 15 would be 1/5. 5.5. A list of 5,000 villages of which one has a value: 18 holds with > 17. With 17 it is unknown, blank, and with `fails` 0. 5.6. `mean` over 100 years of which two are known, 1 and 3: 2. With `strict` blank. 5.7. `there` for the reasons 0, 4, 3, 2, 1, 5: 1 1 1 0, no layer, no answer. 5.8. `years`: 3 5 `M` 4 and 2 `M` 9 0 with 5 weeks: one year; the second and third are left out, and with `strict` it is blank. 5.9. `trend` of 4 3 2 1: no answer. 5.10. `village` > 17 with 11: 18 only: the lists (), (0), (12, 11), (12), an absent layer, an empty layer give 0, 0, 1, no line, no layer, no line. 5.11. `W` = 0: no watershed, each pattern 0 and 0. 5.12. With `stressed`, `Not Accessed` is under stress in watershed 1, `safe` is not, and `Saline` has no answer.

## 6. Outlines that are repaired (entry 335)

**Argument.** `fill` = `odd`, `round` or `side`, as in shapes section 2. In the code `side` where it uses `buffer(0)`. Four files use `make_valid`, which is none of the three.

**Input.** At most 1,000,000 outlines or `M`.

**Rule.** S is the set of points of the repaired outline by shapes section 2. The *lines* are the edges of the outline that is given. The repaired outline has a list of **edges**, each from one corner to another, so that

1. for a point on no line and on no edge of the answer, take the edges of the answer that count for it, by the words of places section 2: those that go north, less those that go south, are 1 when it is in S and 0 when it is not;
2. at each corner as many edges begin as end;
3. two edges have no point in common but an end of both, and no edge has length 0;
4. where exactly one edge ends and one begins, they are not in one line. Where more edges meet, a straight way through the corner is cut there.

It follows that S lies to the left of each edge, seen from its first corner to its second. The second condition is needed: a count that looks to the east does not see an edge that is level, so the square without its bottom and its top meets the other three.

These four leave exactly one list: the border between S and the rest has one form, and its corners are where it is not straight or where more than two pieces meet. A corner is a corner of the outline or a point where two of its edges cross. So it is a pair of fractions, and it is given as such.

**Answer.** For each outline its reason: 1 for `M`, 2 when it has no edge, and so no area, else 0. The outlines with reason 0 remain, and the answer for each is a list of **parts**, as said below. The edges are not given on their own. Their order, by the latitude and then the longitude of the first corner, and then of the second, serves to order the parts.

A program may give reason 3 to an outline with edges for which it has not found the parts. Such an outline has an area. It is not among those that remain, and it is not answered: that is a gap of the program and says nothing about the shape. The program has to say so where its reader sees it first, and whether a case is known. This 3 has nothing to do with the 3 for "differ" in section 1.

A coordinate is a fraction in lowest terms. The number below the line is above 0, the sign is with the number above it, and a whole number has 1 below the line.

**Parts.** A *ring* is a list of at least one edge in which each one begins where the one before it ends, and the first where the last one ends. A ring *goes round* a point on none of its edges n times, where n is the number of its edges that count for the point and go north, less those that go south, by the words of condition 1. A *part* is an outer ring and a list of holes, which are rings too. A point on no edge is *in* the part when the outer ring goes round it and none of its holes does. The parts of an outline are such that

5. the edges of all rings of all parts are the edges of conditions 1 to 4, each once;
6. no ring passes a corner twice;
7. an outer ring goes round each point once or not at all, and a hole goes round it -1 times or not at all;
8. a point that a hole goes round is one that the outer ring of its part goes round, and no other hole of this part. No point is in two parts;
9. the rings of a part can be put in an order in which each ring has at most one corner in common with all those before it together. This need not be the order of the answer, and not each order with the outer ring first will do: when a hole B touches the outer ring in one corner and a hole A in another, and A touches nothing else, then outer, B, A is such an order and outer, A, B is not, as B then has two corners in common with those before it.

So a point on no edge is in S when it is in one of the parts: by 5 and condition 1 the turns of all rings together are 1 or 0, and by 7 and 8 those of each part are 1 or 0 too, 1 where the point is in it.

*The inside of a part hangs together.* This is not one of the conditions, and it follows from them only by an argument on paper. The inside of an outer ring that passes no corner twice is in one piece. More than that: when a part meets 5 to 8, its inside is in 1 + k pieces, where k is the number of independent circles in which its rings touch, and condition 9 says that there is none ([one_answer.md](one_answer.md), C). Without condition 9 it is not so: see example 6.11.

*Order.* A ring begins with its corner of lowest latitude, and among those of the lowest longitude. The holes of a part, and the parts by their outer rings, are in the order of their first edges, by the order of the edges.

*One answer?* For 907,423 small shapes, with those counted that are others turned or mirrored, all possible answers were searched, and each shape has exactly one. There is an argument on paper that it is always so. One reviewer has checked it and written it out, [one_answer.md](one_answer.md), and no prover has. That a walk along the edges always finds the parts is argued in [walk_never_fails.md](walk_never_fails.md). The points are the same with each answer that meets the conditions.

*Code*, `computing/local_compute_helper.py:105-113`: drops blank shapes, repairs those that are not valid with `buffer(0)`, drops empty ones. `computing/utils.py:338-346` repairs only: a blank shape stops it with an error, and an outline without area stays in the table as an empty polygon. *Run*: for 318 made-up rings that are not valid `validate_geometry` has the same points as the rule with `side`, and so has `buffer(0)` for 5,527 invalid outlines, also with holes and several parts. It is not always so: where a side passes a corner by a hair, `buffer(0)` gave 0.9% too much area for one single ring and 0.19% too little for another ([hair_crossings.json](../reviews/repaired_outlines_4/hair_crossings.json)). The outline of a region that water bodies are cut to (`computing/surface_water_bodies/clip_swb_local.py:35`), the farm boundaries (`computing/farm_boundaries/convert.py:178`) and two scripts in `utilities/scripts/admin_assets` use `make_valid` instead. For single rings it is close to `odd`: the area differs for 54 of 1,227. It is not close where a stretch is run twice: there the area differs for 1,191 of 1,654 outlines, by up to 97%, and a square run round twice has reason 2 with `odd` while the library keeps it. Nor is it for outlines of several parts, where it leaves out places that lie in two parts: 1,351 of 1,494 differ. For 3,091 of 8,786 outlines `make_valid` gives lines beside the polygons, and `clip_swb_local.py:35` cuts with them. The same repair functions run on layers of lines (canals, drainage, rivers), and this section is for areas alone. The code gives corners as 64-bit numbers, and leaves a valid outline as it is, with corners in the middle of a side. Of the 2,676 published water bodies of Chintamani one is not valid. It has 97 corners and gets 94 edges in one ring, with all three `fill`.

> **CHOICE, `fill`.** Shapes section 2: `side` drops one half of a figure of eight. We recommend `odd`, with the warning of that section: look at each shape for which `same` is false. What is run round twice is out with `odd`, so a square run round twice is gone. All our programs read an outline this way, so for them no repair is needed: this section is for whoever hands the outline to a program that wants a valid one.
>
> **CHOICE, corners as fractions.** Who stores them as 64-bit numbers moves them by about 10^-14 degree, a millionth of a mm. Two edges that nearly touch can then cross again. A part that is right with fractions can be one that a library calls not valid when its corners are rounded. With `odd` that came for 285 of 12,808 outlines made of published ones by moving corners, and for none of the published ones.

**Examples.** Corners in units. An edge is written from → to.

| | Outline | Edges |
|---|---|---|
| 6.1 | the square (0,0) (2,0) (2,2) (0,2); its corners in the other direction; with (1,0), (2,1) and (0,0) once more | (0,0)→(2,0), (2,0)→(2,2), (0,2)→(0,0), (2,2)→(0,2), each time |
| 6.2 | the figure of eight (0,0) (1,2) (1,0) (0,1) | with c = (1/3, 2/3): (1,0)→(1,2), (1,2)→c, c→(1,0) for the east half and (0,0)→c, c→(0,1), (0,1)→(0,0) for the west one. `side` has the east half only |
| 6.3 | two parts with a common side, (0,0) to (2,2) and (2,0) to (4,2) | the four edges of (0,0) to (4,2). The common side is gone |
| 6.4 | two parts that meet at a corner, (0,0) to (1,1) and (1,1) to (2,2) | 8 edges, two rings |
| 6.5 | a track over its start: (0,0) (4,0) (4,4) (1,4) (1,1) (3,1) (3,3) (0,3) | `odd` 10 edges, a ring of 6 and a hole of 4. `side` 6 edges, no hole |
| 6.6 | 999 times `M`, the square, a line, no part, a line run to and fro | the reasons 1 999 times, 0, 2, 2, 2 |
| 6.7 | a square of side 30 with 61 corners on two of its sides | 4 edges |
| 6.8 | the square with a spike to (2,3) and back | 4 edges: a spike has no area |
| 6.9 | a square with a hole | 8 edges, those of the hole with the clock |

The parts. The corners are in the order of the ring, the last joined to the first, and c is (1/3, 2/3).

| | Outline | Parts |
|---|---|---|
| 6.2 | the figure of eight | `odd` two parts, (0,0) c (0,1) and (1,0) (1,2) c. `side` the second one only |
| 6.4 | two parts that meet at a corner | two parts of 4 edges: (0,0) (1,0) (1,1) (0,1) and (1,1) (2,1) (2,2) (1,2) |
| 6.5 | a track over its start | `odd` one part, whose hole touches the outer ring at (1,3): (0,0) (4,0) (4,4) (1,4) (1,3) (0,3) with the hole (1,1) (1,3) (3,3) (3,1). `side` one part of 6 edges, without a hole |
| 6.9 | a square with a hole | one part with a hole |
| 6.10 | the square (0,0) to (4,4) with the hole (0,0) (2,1) (1,2), which touches it in a corner | one part: (0,0) (4,0) (4,4) (0,4) with the hole (0,0) (1,2) (2,1) |
| 6.11 | the square (0,0) to (5,5) with four holes of side 1, with their lowest corners at (2,1), (1,2), (3,2) and (2,3). Each touches two others in a corner, and they lie around the square (2,2) to (3,3) | two parts. The first has the outer ring (0,0) (5,0) (5,5) (0,5) and one hole of 12 edges, (2,1) (2,2) (1,2) (1,3) (2,3) (2,4) (3,4) (3,3) (4,3) (4,2) (3,2) (3,1). The second is (2,2) (3,2) (3,3) (2,3), without a hole. One part with four holes would meet 5 to 8, but not 9: its inside is in two pieces |
| 6.12 | the square (0,0) to (4,4) with the hole (0,0) (3,1) (4,4) (1,3), which touches it in two corners | two parts without a hole: (0,0) (4,0) (4,4) (3,1) and (0,0) (1,3) (4,4) (0,4) |
| 6.13 | the square (0,0) to (5,5) with the holes (1,1) to (2,2) and (2,2) to (3,3) | one part with two holes: they touch in one corner, so nothing is cut off |
| 6.14 | the square (0,0) to (9,9) with the hole (1,1) to (8,8), and a second part (2,2) to (7,7) | two parts: the second lies in the hole of the first |
| 6.15 | the square (0,0) to (6,6) with the hole (2,2) to (3,3) and the hole (3,3) (6,6) (4,5), which touches the first one and the outer ring | one part: (0,0) (6,0) (6,6) (0,6) with the holes (2,2) (2,3) (3,3) (3,2) and (3,3) (4,5) (6,6), in this order. For condition 9 the second hole has to come before the first |

## 7. The cleaned outline of a water body (entry 333) stays in part

`clean_geometry` in `computing/utils.py:819-842` runs on Earth Engine. It joins the parts, draws a simpler outline "within 1 m", and adds 15 m to a body below 900 m². *Read*: only the function of entry 334 calls it, and that gives out a stream order and a catchment. No layer and no report has the cleaned outline.

- The joining is section 6 with `odd`, up to where Earth Engine reads an odd shape in another way, which is not known.
- The margin can be a wide outline as in section 4, with a D for `kx` and `ky`.
- The simpler outline is the hard part. Its method is not published, so its corners are no figure that a rule can give. "Some outline within 1 m" is true of the outline as it is, so such a rule would say nothing.

We suggest to count 333 with 334, which goes from the outline to the two numbers and leaves the simpler outline out, and not to write a question that nobody asks.

## 8. What is refused

A question is refused as a whole, with the first reason that holds, and gives no figures. All its inputs are looked at, also those that play no part in the answer.

1. *Argument*: an argument that is not one of the words or numbers named, or not in its range. In section 5 also `W`, a figure with a wrong number of columns, a column that does not exist or comes twice (but in `part`), different years where the same are asked, `there` with more than one cell, and a condition with an unknown figure or sign.
2. *Size*: a list longer than its section says, and in section 2 a region without a watershed; in sections 2, 3, 4 and 6 more than 100,000,000 parts, rings and corners in all, those of the input alone and not the pieces of a margin; in section 5 more than 1,000 figures, more than 100 patterns, not 1 to 20 conditions, not 1 to 1,000 cells in a row, a list of more than 10,000 villages, a name of more than 1,000 characters.
3. *Range*: a position or corner out of range, in section 4 also one of the wide outline; a stored area; an amount; a reason that is not 0 to 5 or does not fit to its value; a key below 1; in section 5 a known second number of `part` below 0.
4. *Centre*, only in section 3: the outline has no scales. It comes before every `M` of the answer.

Where a program writes the words of an argument as numbers, another whole number is *Argument*, and what is no number is no question.

In section 5 lines of different length for the watersheds of one column are no question. The number of its columns has no limit. Also in section 5:

- The number of cells in a row belongs to the column, also when `W` is 0. So two columns of `part` with different years are *Argument* without any watershed, and a column of 0 or of 1,001 cells is *Size*. Under `there` 1,001 cells are *Argument*, and 0 cells are *Size*.
- `W` out of its range is *Argument*, whatever stands beside it, also when the rest cannot be read. An `M` in the place of an argument is *Argument*, and as a key, a reason or a sign of a name it is *Range*. A count or a length below 0 is no question. A limit or a `counted` out of its range is *Argument*.
- *Range* is also a sign of a name outside 0 to 1,114,111. The second number of `part` is looked at also when no pattern uses the figure, or the first number of that year is missing. A column that no `part` has as its second may be below 0.
- The entries of a list of villages are counted as they stand, with those below 1 and those that come twice. An `M` in it is no village, like an entry below 1. A line whose key is above `W`, or for which nobody asks, is looked at as well.
- A row of up to 1,000 cells is taken by each kind, also by `part`, where T1 section 15 has at most 100.

**Examples.** 7.1: a corner at 60.001° and `axis` = `north`: *Argument*. 7.2: the corner alone: *Range*. 7.3: a place at 60.001°: *Range*. 7.4: a stored area of 10^14 + 1, `drawn`, with a line of two corners: *Range*, before *Centre*. 7.5: a margin of 10^13 + 1: *Argument*. 7.6: `least` 0: *Argument*, as a lake with nothing inside would be large. 7.7: an outline up to 60° with a margin: *Range*; without a margin it is taken. 7.8: a figure with column 13 of 12: *Argument*. 7.9: `part` of five years and one: *Argument*. 7.10: a pattern without a condition: *Size*. 7.11: `part` with -1 as the whole: *Range*. 7.12: `fill` = `even` and the corner of 7.1: *Argument*. 7.13: the corner alone: *Range*. 7.14: a village 0 in a layer of values: *Range*. 7.15: a condition with the sign `~`: *Argument*.

## 9. What a reader of the figures has to look at

- **"North east" is a side of the middle**, not a distance. A place 10 m from the centre has a side too.
- **The compactness is that of a drawing.** In Chintamani it is 161 to 280, with 201 in the middle. Much of this comes from the steps of the pixels, so it can compare watersheds of one map and not of two.
- **A lake "within" a region** can be a small piece of it, and with a margin it can be outside.
- **An area of 100,000,000 cm² that is not large** is one that was rounded up to it. Example 4.4.
- **A lake that nobody named** in the map is not in the list of the code, however large. The rule takes what it is given.
- **An intensity without the number of unknown patterns** is a lower bound.
- **Few works** is also the state of a watershed whose works are blank but for one year.
- **A repaired outline** with `side` can have lost land. Shapes section 2 says how much.
