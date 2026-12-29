# Grids and tables: the rule in words

For CoRE Stack at revision `d5cdc25d`. Draft of 29 December 2026. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* says what CoRE Stack does. Water bodies and shapes are in [rule_1.md](rule_1.md), of which nothing is needed here. [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong.

| Section | Question | Entry | Where the definition comes from |
|---|---|---|---|
| 2 | cells of a square grid over a tehsil | 119 | only the code |
| 3 | share of crops in a cell | 120 | only the code |
| 4 | tables joined by a key | 332 | only the code |
| 5 | area of a pixel of a projected map | 336, the second half | plane geometry |
| 6 | most frequent class over years | 343, 215, 224, 239 | only the code |
| 7 | soil values on wanted land | 239 | only the code |
| 8 | greenness without its bad dates, and its mean | 83, 224 | only the code |
| 9 | fire figures of a watershed | 205 | README of `computing/forest_fire` |
| 10 | ranges of a profile as intervals | 235 | only the code |
| 11 | curve number of dry soil | 11 | only the code, which cites nothing |
| 12 | slope as a gradient | 12 | the tangent of the slope |

Each section is a question of its own, with its own input, answer and refusals.

## 1. Numbers

- Inputs are whole numbers, texts or marks, and in section 12 a fraction. Sums, products and quotients are exact fractions. Rounding happens only where it is said.
- **Nearest** is the largest whole number that is at most v + 1/2. A half goes up, and -2.5 gives -2.
- **Missing** is a mark of its own and not a number. 0 and an empty text are known.
- **Classes** of land cover are 1 to 13, or missing: 6 trees, 7 barren, 8 one crop in kharif, 9 one crop in another season, 10 two crops, 11 three crops, 12 shrubs, 13 plantation. Whoever reads a map makes 0 and "no data" missing.
- **What is no input.** A number that is not whole where a whole one is asked for, a mark that is not one of those named, or a list that is longer or shorter than the one it belongs to where no refusal names this: nothing is said about these. Missing is allowed only where it is named.
- **Refusals.** The reasons of a section are looked at in the order of its list. The first that holds is the answer, and there are no figures then. All inputs are looked at, also those that play no part in the answer.

## 2. Cells of a grid over a tehsil (entry 119)

**Positions** are degrees on WGS 84, longitude `x` to the east and latitude `y` to the north, in *units* of 10^-15 degree. `x` is from -180 to 180 degrees and `y` from -60 to 60. A **ring** is a list of corners. An edge joins each corner to the next and the last to the first. A **part** is a list of rings, the first its outer one and the others holes. An **outline** is a list of parts. All edges are straight in degrees. An empty list and a ring of one or two corners are allowed.

A point that is on no edge is in a ring when a ray from it to the east crosses an odd number of its edges, where the ray points slightly further north so that it meets no corner. It is in a part when it is in an odd number of its rings, and in the outline when it is in at least one part. Areas in this section are plain ones in square degrees, so points on an edge do not matter.

**Input.** The outline. `side` of a cell, from 1 to 10^15 units, in the code 4,000,000,000,000, which is 0.004 degree. `least`, from 1 to 1,000 thousandths, in the code 300. `by` = `whole` or `parts`. `holes` = `keep` or `fill`.

**Rule.**

1. With `fill` only the first ring of each part is used from here on, and the others are as if they were not there.
2. With `whole` there is one *shape*, the outline. With `parts` each part is a shape.
3. For each shape, `west`, `east`, `south` and `north` are the smallest and largest `x` and `y` of its corners, of holes too. A shape without a corner has no cells.
4. Its cells are (i, j), with i from 0 to (`east` - `west`) / `side` and j from 0 to (`north` - `south`) / `side`, both rounded down. Cell (i, j) is the square from `west` + i · `side` to `west` + (i + 1) · `side` and from `south` + j · `side` to `south` + (j + 1) · `side`.
5. A cell is kept when 1,000 times the area that it shares with the shape is at least `least` · `side`².

**Answer.** For each shape its kept cells, by i and then by j, each with i, j and its *share*, the shared area over `side`², in millionths, nearest. And `left`: of the area of the shape, the part that is in none of its kept cells, in millionths, nearest, and missing when the shape has no area.

**Refused:** 1. *Long*: more than 100,000,000 outlines, parts, rings and corners, each counted as one. 2. *Side*. 3. *Least*. 4. *Corner*: a corner out of range, also of a hole that is filled. 5. *Large*: more than 10,000,000 cells of all shapes together, before any is left out.

> **CHOICE, `by`.** *Code*: `parts`. Each part has its own grid, so cells of two parts can lie across each other, and land then counts twice. A cell with 20% in each of two parts is in neither. We recommend `whole`. The numbers of the cells begin again in each part ([#242](https://github.com/fplaunchpad/core-stack-backend/issues/242)); i and j with the number of the shape are different for all.
>
> **CHOICE, `holes`.** *Code*: `fill`, as only the outer rings are read. We recommend `keep`.
>
> **CHOICE, `least`.** *Code*: 30%, exactly 30% is enough. It adds up the sides in rounded numbers, so a cell with exactly 30% can fall out: it did in each of three runs of example 2.2.
>
> **CHOICE, a ring that crosses itself.** *Code*: the library raises an error for the cells near it, and they are left out with a message in the log. Here every ring has its points.
>
> **CHOICE, a cell is square in degrees.** *Code*: the same. In its names it is of 16 ha, but it has 19.5 ha at 8°, 19.2 at 13.5° and 17.3 at 28.6°.

**Examples.** `side` = 10, `least` = 300. A rectangle is written as west, south, east, north.

| | Outline | Kept cells (i, j) with share in percent | `left` |
|---|---|---|---|
| 2.1 | (0, 0, 20, 20) | (0,0) (0,1) (1,0) (1,1), 100 each. Of its 9 cells five share only a side or a corner | 0 |
| 2.2 | (0, 0, 13, 10) | (0,0) 100, (1,0) 30: just enough | 0 |
| 2.3 | (0, 0, 129, 100) with `side` = 100 | (0,0) 100. The next has 29 | 224,806 |
| 2.4 | (0, 0, 5, 5) | none: 25 | 1,000,000 |
| 2.5 | (0, 0, 12, 10) and (18, 0, 30, 10) | `parts`: each (0,0) 100. `whole`: (0,0) 100, (1,0) 40, (2,0) 100 | `parts` 166,667 each, `whole` 0 |
| 2.6 | (0, 0, 10, 10) with a hole (1, 1, 9, 10), so 28 are left | `keep` none. `fill`: (0,0) 100 | 1,000,000; 0 |
| 2.7 | figure of eight (0,0) (20,20) (20,0) (0,20) | (0,0) (0,1) (1,0) (1,1), 50 each | 0 |
| 2.8 | no part | `whole`: no cell. `parts`: no shape | missing |
| 2.9 | a ring (0, 0) (30, 0) | none, of 4 cells | missing |

2.10. `side` = 0 and `least` = 0: *Side*. `least` = 0 and a corner at 60.001°: *Least*. A `side` of 1 and the outline (0, 0, 4,000, 2,500): 4,001 · 2,501 cells, *Large*.

## 3. Share of crops in a cell (entry 120)

**Input.** For each cell the classes of its pixels, those whose centre lies in it. `crops`, a list of classes, where a class that comes twice counts once. `over`, from 0 to 1,000 thousandths, in the code 400.

**Rule.** For each cell let b be the number of its pixels with a known class and a the number of those with a class in `crops`. The share is a / b. The cell is kept when b > 0 and 1,000 · a > `over` · b. Exactly `over` is not enough.

**Answer.** For each cell the number of its pixels, b, the share in millionths, nearest, missing when b = 0, and whether it is kept.

**Refused:** 1. *Long*: more than 10,000,000 cells or 10^9 pixels. 2. *Over*. 3. *Crops*: a number in the list that is not from 1 to 13. 4. *Code*: a class that is not from 1 to 13.

> **CHOICE, `crops`.** *Code*: 9 to 12, which leaves single kharif out and takes shrubs in ([#48](https://github.com/fplaunchpad/core-stack-backend/issues/48)). We recommend 8 to 11.
>
> **CHOICE, pixels without a class** are in no number. *Code*: the same. A cell of which one pixel is known can be kept. b says so.

**Examples.** `crops` = 8, 9, 10, 11 and `over` = 400. 3.1: 8 8 6 6 6 gives 5, 5, 400,000, not kept. 3.2: 8 8 6 6 missing gives 5, 4, 500,000, kept. 3.3: twice missing gives 2, 0, missing, not kept, and no pixel 0, 0, missing, not kept, also with `over` = 0. 3.4: 12 12 12 gives a share of 0, and 1,000,000 with `crops` 9 to 12. 3.5: `over` = 0: 6 is not kept, 6 8 is. 3.6: `crops` empty: 0. `crops` = 14 and a class 0: *Crops*. The class 0 alone: *Code*. 3.7: 8 6 6 gives 333,333.

## 4. Tables joined by a key (entry 332)

**Input.** A first table and a list of 0 to 100 further ones, each of which can be *absent*. A table has a list of names of its columns, and lines. A line has a key, a text or missing, and a value, a text or missing, for each column. The key is no column. `join` = `inner` or `left`. `twice` = `refuse` or `all`. `clash` = `last` or `first`.

**Rule.**

1. Begin with the lines of the first table in their order. An absent table is passed over. For each other further table, in order, every line that there is so far is replaced by one line for each line of the table with the same key, in the order of the table. If there is none, or the line has no key, it goes with `inner`, and stays as it is with `left`. Keys are the same when all their characters are. A missing key is the same as none.
2. The columns of the answer are those of the first table and then, table by table, those that are not there yet.
3. The value in a column is that of the last (`last`) or the first (`first`) of the tables with this column whose joined line has a known value there. It is missing when none has.
4. A column is *in doubt* in a line when two of these tables have different known values there.

**Answer.** The columns. The lines, each with its key, its values and the names of its columns in doubt, in the order of the columns. The numbers of the absent tables, from 1.

**Refused:** 1. *Long*: more than 100 further tables, or a table with more than 1,000 columns or 1,000,000 lines. 2. *Names*: two columns of one table with the same name. 3. *Fields*: a line that has not one value for each column. 4. *Twice*, with `twice` = `refuse`: a key that is on two lines of one of the further tables. The first such table is named by its place among the further tables, where absent ones are counted: an absent table and then one with a key twice give *Twice* 2. Missing keys do not count. 5. *Large*: more than 10,000,000 lines after any of the tables.

The first table can have a key twice. Each of its lines is joined for itself.

> **CHOICE, `join`.** *Code*: `inner`. A water body whose zone has no greenness is then gone from the layer. We recommend `left`.
>
> **CHOICE, `twice`.** *Code*: `all`. We recommend `refuse`.
>
> **CHOICE, `clash`.** *Code*: `last`, so of two columns with one name, such as an area, that of the last table is given. What it does with a missing value there we could not see. The columns in doubt say where it matters.
>
> **CHOICE, the key.** *Code*: one of three functions joins by the identifier. The two others join by place: every zone with every line whose shape touches it. Zones of tanks that are close to each other overlap, so a zone then gets a second line with the figures of its neighbour. This is not offered.

**Examples.** First table: columns `area`, `name`; lines A: 5, Hire; B: 7, Kere; missing: 1, Tota. Table 1: columns `ci`, `area`; lines B: 1.2, 8; A: 0.9, 5. Table 2: column `ndvi`; line A: 0.4.

| | Arguments | Answer |
|---|---|---|
| 4.1 | tables 1, 2, `inner`, `last` | columns `area`, `name`, `ci`, `ndvi`. One line, A: 5, Hire, 0.9, 0.4, none in doubt |
| 4.2 | `left`, `last` | A as above; B: 8, Kere, 1.2, missing, `area` in doubt; missing key: 1, Tota, missing, missing |
| 4.3 | `left`, `first` | the same but B: 7, and `area` still in doubt |
| 4.4 | table 1 and an absent one, `inner` | A and B, and 2 is absent |
| 4.5 | table 1 and one without lines, `inner` | no line; the columns are there |
| 4.6 | a table with `area`, line A: missing, `last` | A keeps 5, not in doubt |
| 4.7 | table 2 with a second line A: 0.6 | `refuse`: *Twice* 2. `all`, `inner`: two lines A, with 0.4 and 0.6 |
| 4.8 | no further table | the first table |

4.9. A line with too few values in table 1 and a name twice in table 2: *Names*. The keys `a` and `A` are two.

## 5. Area of a pixel of a projected map (entry 336)

**Input.** The four numbers a, b, d and e of the grid in nanometres: one column further moves by (a, d), one row further by (b, e). Each from -10^15 to 10^15, which is 1,000 km.

**Rule.** The area is |a · e - b · d| / 10^14 cm², nearest. **Refused:** 1. *Grid*: a number out of range. 2. *Flat*: a · e - b · d = 0.

For a map in degrees the area of each row is in [native/ground](../../../native/ground/README.md).

> **CHOICE, a turned grid.** *Code*: |a · e|, so a grid that is turned by a quarter has pixels without area. For a grid that is not turned, b = d = 0 and both agree.
>
> **CHOICE, the area on the map** is taken for that on the ground. *Code*: the same. In a projection that does not keep areas it is not: in EPSG:7755 a length is 1.8% too long at 8° and 1.9% too short at 24°, so an area is about twice that.

**Examples.** 5.1: a = 30 m, e = -30 m: 9,000,000 cm². 5.2: a = e = 0, b = d = 10 m: 1,000,000. 5.3: a = 6 m, b = 8 m, d = 8 m, e = -6 m: 1,000,000 (*Code*: 360,000). 5.4: a = 1 cm, e = 0.5 cm: 0.5 cm², so 1. One nanometre less in e gives 0. 5.5: a = b = d = e = 1: *Flat*. a = 0 and e = 10^15 + 1: *Grid*.

## 6. Most frequent class over years (entries 343, 215, 224 and 239)

**Input.** For each pixel its class, 1 to 13 or missing, in each of Y years, 1 to 100, oldest first. `gaps` = `skip` or `vote`. `tie` = `low`, `middle`, `late` or `none`.

**Rule**, for each pixel:

1. Each year with a class is a vote for it. With `vote`, a year without one is a vote for "missing", which is then treated as a class. With `skip` it is no vote.
2. Without a vote the class is missing.
3. The *leaders* are the classes with the most votes. If there is one, it is the class.
4. If there are several, by `tie`: `low`, the lowest of them, where "missing" comes after 13; `middle`, that of the year y, from 1 to Y, with the smallest |2y - (Y + 1)| among the years that voted for a leader, the earlier of two; `late`, that of the latest year that voted for a leader; `none`, missing.

**Answer.** For each pixel the class; the votes of a leader, 0 without a vote; the number of years with a class; and `tied`, true when there were several leaders.

**Refused:** 1. *Years*: Y not from 1 to 100. 2. *Code*: a class out of range.

| Entry | `gaps` | `tie` | Years |
|---|---|---|---|
| 343, and in 239 | `skip` | `low` | all that are given; for 239 the latest three |
| 215 | `vote` | `middle` | three |
| 224 | `skip` | not written down for Earth Engine | from the first to the last year |

For three years with `middle` a class that comes twice wins, and if all three differ it is that of the second year.

> **CHOICE, `tie`.** *Code*: three ways, as in the table. `low` favours no year but some classes: of trees 6 and one crop 8 it gives trees. We recommend `late` where the figure is to say how the land is today, `none` where a wrong class does harm, and the same everywhere else.
>
> **CHOICE, `gaps`.** *Code*: both. With `vote`, two cloudy years outvote one with trees. We recommend `skip`.

**Examples.**

| | Years | `skip`, `low` | `skip`, `middle` | `skip`, `late` | `skip`, `none` | `vote`, `middle` | `vote`, `low` |
|---|---|---|---|---|---|---|---|
| 6.1 | 6 8 8 | 8 | 8 | 8 | 8 | 8 | 8 |
| 6.2 | 10 12 8, three leaders | 8 | 12 | 8 | missing | 12 | 8 |
| 6.3 | 6 missing missing | 6 | 6 | 6 | 6 | missing | missing |
| 6.4 | 8 missing 6 | 6 | 8 | 6 | missing | missing | 6 |
| 6.5 | 8 6 6 8 | 6 | 6 | 8 | missing | 6 | 6 |
| 6.6 | 7 8 6 6 8 | 6 | 6 | 8 | missing | 6 | 6 |
| 6.7 | missing missing | missing | missing | missing | missing | missing | missing |

6.8. In 6.2 the votes are 1, the known years 3, and `tied` is true. In 6.3 with `skip` 1, 1, false, and with `vote` 2, 1, false. In 6.4 with `skip` 1, 2, true, and with `vote` 1, 2, true. In 6.7 with `skip` 0, 0, false, and with `vote` 2, 0, false. 6.9. One year, 13: 13. A class 0 or 14: *Code*. No year: *Years*.

## 7. Soil values on wanted land (entry 239)

**Input.** For each pixel of one grid a soil value from -10^12 to 10^12 in any one unit, or missing, and the class of section 6, or missing. `land`, a list of classes: 8, 9, 10, 11 for nitrogen, phosphorus, potassium and organic carbon, and 6, 12, 13 for the other map of organic carbon.

**Rule.** The answer for a pixel is its soil value when its class is known and in `land`, and else missing. So a value can be missing for two reasons, and five numbers of pixels are given: wanted land with a value; wanted land without one; other land with a value; no class, with a value; and neither a wanted class nor a value.

**Refused:** 1. *Long*: more than 10^9 values or more than 10^9 classes. 2. *Map*: not as many classes as values. 3. *Land*: a number in the list that is not from 1 to 13. 4. *Code*. 5. *Value*.

Both maps have to be on one grid before. [native/regrid](../../../native/regrid/README.md) moves the land cover of each year by its most frequent class; then comes section 6, and then this.

> **CHOICE, `land`.** *Code*: as above. Barren land, 7, is in neither list. The names of the figures then say "crops" and "trees", though the second has shrubs ([#1004](https://github.com/fplaunchpad/core-stack-backend/issues/1004)).
>
> **CHOICE, no class.** *Code*: the value is dropped, like that on other land. The fourth number says how many.

**Examples.** `land` = 8 to 11. Values 280, missing, 300, 310, missing, 0 with classes 8, 9, 6, missing, missing, 11: 280, missing, missing, missing, missing, 0, and 2, 1, 1, 1, 1. With `land` empty all are missing, and the numbers are 0, 0, 3, 1, 2. No pixel: 0, 0, 0, 0, 0. A class 14 and `land` = 0: *Land*.

## 8. Greenness without its bad dates, and its mean (entries 83 and 224)

**Input.** A series for one pixel: for each date a day, a whole number that grows by 1 a day, from -1,000,000 to 1,000,000; a value of NDVI in ten-thousandths, from -10,000 to 10,000 or missing; a weight in hundredths, from 0 to 100 or missing. The dates can stand in any order, and one can come twice. `drop`, a list of weights from 0 to 100, in the code 20 for entry 83, and empty for 224. `first` and `last`, two days in the same range. `end` = `with` or `without`.

**Rule.**

1. A value is *good* when it is known, and either `drop` is empty or its weight is known and not in `drop`.
2. The good series has the good values, and missing for the others.
3. A date is in the window when its day is at least `first` and below `last`, or equal to `last` with `end` = `with`.
4. The mean is the sum of the good values in the window over their number k, in ten-thousandths, nearest, and missing when k = 0.

**Answer.** The good series in the order of the input, the mean, k, and the number n of dates in the window.

**Refused:** 1. *Long*: more than 100,000 dates or 1,000 weights in `drop`. 2. *Window*: `first` or `last` out of range, or `first` after `last`. 3. *Day*. 4. *Value*. 5. *Weight*: one of a date or in `drop`.

A weight is 1 where a Landsat or Sentinel image had a value, and else 0.8, 0.5 or 0.2 for good, marginal and bad values of MODIS. In the code, dropped dates are filled again from the dates around them before a mean is taken. That is another entry, and lies between the two halves of this section.

> **CHOICE, `drop`.** *Code*: the weight is compared with 0.2 as a number with a fraction. If one of the two sides were stored with fewer digits, no date would be dropped. We cannot see that from here. In hundredths there is no such doubt.
>
> **CHOICE, `end`.** *Code*: `without`, for 1 July to 30 June, so an image of 30 June is not used. We recommend `with`.
>
> **CHOICE, years with few good dates.** *Code*: the mean of whatever is there. k and n say so.

**Examples.** Days 10, 20, 30, 40 with values 2,000, 3,000, missing, 6,001 and weights 100, 20, 80, 50.

8.1. `drop` = 20, 10 to 40, `with`: good 2,000, missing, missing, 6,001; mean 4,000.5, so 4,001; k = 2, n = 4. 8.2. `without`: mean 2,000, 1 of 3. 8.3. `drop` empty, `with`: 11,001 / 3 = 3,667, 3 of 4. 8.4. 20 to 30 with `drop` = 20: missing, 0 of 2. 8.5. `first` = `last` = 40: `with` 6,001, 1 of 1; `without` missing, 0 of 0. 8.6. A known value without a weight is good only when `drop` is empty. 8.7. Two values, -1 and 0: mean -0.5, so 0. 8.8. `first` = 41, `last` = 40 and a value of 10,001: *Window*. 8.9. `drop` = 101 and a value of 10,001: *Value*.

## 9. Fire figures of a watershed (entry 205)

**Input.** The number of years Y, 1 to 60. For each pixel of a watershed: `part`, the part of it that lies in the watershed, 1 to 1,000,000 millionths; `power`, its fire power summed over all fire days of all years, 0 to 600,000,000 tenths of a MW; `peak`, its largest power of one year, 0 to 10,000,000 tenths of a MW; `days`, its fire days in all years, 0 to 21,960. The last three can be missing, each for itself. `least`, 0 to 1,000,000 thousandths of a day, in the code 1,000.

**Rule.** Each figure is over the pixels where its own number is known, and is missing when there is none.

- *mean power* = the sum of `part` · `power` over Y times the sum of `part`, in thousandths of a MW, nearest. With `power` in tenths this is 100 times the quotient.
- *peak* = the largest `peak`, in tenths of a MW, whatever the `part` is.
- *days a year*: let s be the sum of `part` · `days`, in millionths of a day. If s < 1,000 · `least` it is 0, else s / (1,000 · Y), in thousandths of a day, nearest.

**Answer.** The three figures; the sum of all `part`; and the sum of `part` over the pixels with known `days`, both in millionths of a pixel. These two sums are never missing: over no pixel they are 0.

**Refused:** 1. *Long*: more than 1,000,000 pixels. 2. *Years*. 3. *Least*. 4. *Part*. 5. *Value*.

The figures of a pixel are section 8 of the [rule of the hazards](../hazards/rule.md), before they are divided by the years.

> **CHOICE, nothing known.** *Code*: 0, the same as no fire. Here it is missing.
>
> **CHOICE, `least`.** *Code*: 1 day, and its README says so. One fire in a pixel of which 6/10 lie inside is then no fire, while its power stays in the other two figures. We recommend 0, which changes nothing.
>
> **CHOICE, pixels at the border.** The peak here takes every pixel that is in the list. *Code*: Earth Engine decides which pixels at the border belong to a largest value, and leaves those with a very small part out of all figures. We could not run it. Who makes the list decides.
>
> **CHOICE, what they are called.** The mean is that of a yearly total ([#235](https://github.com/fplaunchpad/core-stack-backend/issues/235)), the peak that of a year and not of a fire ([#268](https://github.com/fplaunchpad/core-stack-backend/issues/268)), and the days count each pixel for itself: a fire over four pixels is four days.

**Examples.** Y = 21, `least` = 1,000, pixels as `part` in tenths, `power`, `peak`, `days`.

| | Pixels | Mean power | Peak | Days |
|---|---|---|---|---|
| 9.1 | 10: 800 800 1; 10: 0 0 0; 10: 0 0 0 | 80,000 / 63 = 1,270 | 800 | 1/21, so 48 |
| 9.2 | 6: 800 800 1; 10: 0 0 0; 10: 0 0 0 | 48,000 / 54.6 = 879 | 800 | 0. With `least` = 0: 0.6/21, so 29 |
| 9.3 | 5: 800 800 1; 5: 800 800 1 | 3,810 | 800 | exactly 1 day: 48 |
| 9.4 | 10: missing 7 missing | missing | 7 | missing |
| 9.5 | 10: missing 7 0; 5: 21 missing missing | 100 | 7 | 0 |
| 9.6 | none | missing | missing | missing |

9.7. In 9.5 the sums of `part` are 1,500,000 and 1,000,000. 9.8. Y = 0 and `part` = 0: *Years*. `part` = 0 and `days` = -1: *Part*.

## 10. Ranges of a profile as intervals (entry 235)

**Input.** A text of at most 10,000 characters of Unicode, such as `5.5-7.2, >9`.

**Reading.** The text is cut at each comma. A blank is the space, U+0020, and nothing else. Blanks at both ends of a piece are taken off. A *number* is an optional `-`, one or more digits 0 to 9, and optionally a `.` with 1 to 6 digits, without blanks. A piece is `<` and a number a: below a. Or `>` and a: from a on. Or two numbers a and b with a `-` between: from a up to b. Blanks can stand after `<` and `>` and on both sides of the `-` between. A piece that is one number alone is refused. Where a piece could be read in two ways, the first `-` after a digit is the one between.

Values are in millionths: `5.5` is 5,500,000.

**Rule.** A value x is *wanted* when a ≤ x < b for some piece with a and b, x < a for some `<`, or x ≥ a for some `>`. The answer is the shortest way to write this: *cuts* c1 < c2 < ... < cm and *labels* l0, l1, ..., lm, each 0 or 1, no two neighbours alike. Values below c1 have l0, those from c1 on and below c2 have l1, and so on. When all values are wanted there is no cut, and the only label is 1.

**Refused:** 1. *Long*. 2. The first piece that has a fault, with its place from 1. Its reason is the first of these: *Text*, it has none of the forms, so also an empty piece; *Number*, a number beyond 10^9 or below -10^9; *Single*, one number alone; *Order*, a ≥ b.

> **CHOICE, a limit** belongs to the interval that it begins: `5-7` holds 5 and not 7. *Code*: the pieces say nothing about it, and the next step takes them in this way ([rule E](../../pipelines/E/rule.md), section 3c, which has the label of a value).
>
> **CHOICE, a number alone** ([#339](https://github.com/fplaunchpad/core-stack-backend/issues/339)). *Code*: both sides of it become wanted, so all values are.
>
> **CHOICE, a range from high to low.** *Code*: `10-5` makes all values wanted. Here it is refused. It could be read as 5-10.
>
> **CHOICE, other texts.** *Code*: a piece that it cannot read is left out with a message in the log, such as one with a long dash. A `-` before a number raises an error ([#989](https://github.com/fplaunchpad/core-stack-backend/issues/989)), and so does a comma without a blank after it. It writes the answer as a text, `negInf-5.0,5.0-10.0,10.0-posInf` with `0,1,0`. Everything wanted becomes `negInf-posInf`, which the next step cannot read.

**Examples.** Cuts in whole numbers here.

| | Text | Cuts | Labels |
|---|---|---|---|
| 10.1 | `5-10` | 5, 10 | 0 1 0 |
| 10.2 | `5-10,10-15` | 5, 15 | 0 1 0 |
| 10.3 | `20-30, 5-10` | 5, 10, 20, 30 | 0 1 0 1 0 |
| 10.4 | `<5, > 7` | 5, 7 | 1 0 1 |
| 10.5 | `<5, >3` | none | 1 |
| 10.6 | `-3--1` and `-3 - -1` | -3, -1 | 0 1 0 |
| 10.7 | `5-10, 6-7, 8-12` | 5, 12 | 0 1 0 |
| 10.8 | `<5, >5` | none | 1 |

10.9. `7`: *Single* 1. `5-10, 10-5`: *Order* 2. `5-5`: *Order* 1. An empty text: *Text* 1. `5-10,`: *Text* 2. `5–10` with a long dash: *Text* 1. `7, x`: *Single* 1. `5 - 1.1234567`: *Text* 1. `1000000001-5`: *Number* 1. `-5`: *Single* 1.

## 11. Curve number of dry soil (entry 11)

**Input.** The curve number C for average wetness, in hundredths, 0 to 10,000, or missing. **Rule.** 7,500 · C / (17,500 - C) in hundredths, nearest. This is 75 c / (175 - c) for c = C / 100. Missing stays missing. **Refused:** *Number*, C out of range.

It grows with C, is never above it, and equals it at 0 and 100. The water that such soil holds back is 7/3 of that for average wetness: 25,400 / CN - 254 is 7/3 times as large. [native/join](../../../native/join/README.md) has the runoff.

> **CHOICE, the formula.** *Code*: the same, without a source. Its result is given to no later step. The runoff uses 4.2 CN / (10 - 0.058 CN) for dry soil, on a number that is first corrected for slope. At 75 that is 55.75, and this rule 56.25.

**Examples.** 0: 0. 50.00: 30.00. 75.00: 56.25. 100.00: 100.00. 60.00: 39.13. 0.01: 7,500 / 17,499, so 0. 0.02: 0.01. 100.01: *Number*.

## 12. Slope as a gradient (entry 12)

**Input.** T, the square of the tangent of the slope, a fraction from 0 to 242,000,000 with a denominator in lowest terms of at most 1.6 · 10^25, or missing. It comes from heights as in section 6 of the [rule of the sites](../sites/rule_1.md), *T from heights*.

**Rule.** The gradient is the root of T in millionths, nearest: the whole number d ≥ 0 with (2d - 1)² ≤ 4 · 10^12 · T < (2d + 1)², where for d = 0 only the second half is asked. Missing stays missing. **Refused:** *Slope*, T out of its range or with a larger denominator.

> **CHOICE, no angle.** *Code*: Earth Engine gives the slope in degrees, and this is turned back into a tangent with 3.141592 for π. That makes the gradient smaller by 2 parts in 10 million at gentle slopes.
>
> **CHOICE, the edge of the map.** Earth Engine asks for all four neighbours. *T from heights* takes one where the other is not there.

**Examples.** 0: 0. 1/100: 100,000. 1: 1,000,000. 2: 1,414,214. 1 / (4 · 10^12), the gradient 0.0000005: 1. 1 / (4 · 10^12 + 1): 0. 1/3: 577,350. 242,000,001: *Slope*.

## 13. What a reader of the figures has to look at

1. **A grid cell is not 16 ha.** An area that is worked out as cells times 16 is 17% too low at 13.5° and 8% at 28.6°. For Chintamani the kept cells times 16 ha are 15% too low, as the cells at the border add land from outside. And a kept cell can lie to 70% outside the tehsil: at a border it holds fields of the neighbour, and the neighbour has them again in its own grid.
2. **The share of crops in a cell** has as its base what was seen, and all its crops in one year. A cell at the border counts the land outside too. The threshold drops scattered farming: a hamlet with 40% fields is left out, and one with 41% is in with the whole cell.
3. **A joined table with `inner`** has only those water bodies for which everything was measured. Which are missing depends on the key, and the answer does not count them. In Chintamani, a join of the 2,676 water bodies with the layers of crops, drought or wells of their watershed loses 78, those that lie in several watersheds and have all of them in one key. These are the large ones: 10.3 ha in the mean where the others have 1.2, a fifth of the area of all water bodies, and 10 of the 20 largest. The layers of greenness have six other watersheds ([#982](https://github.com/fplaunchpad/core-stack-backend/issues/982)), and with them 218 are lost, a quarter of the area. Compare the number of lines and the area before and after a join.
4. **Columns with one name.** The `area` that remains can be that of the zone and not of the tank.
5. **The most frequent class of three years** hides change: a forest that was cut in the last year is still forest, and with `middle` land that was three different things has the class of the year in the middle. `tied` and the known years should stand beside it. With `low`, trees win a tie against crops, so with an even number of known years land that was half the time each counts as trees. With three known years the class of two years wins. The four classes of crops are votes against each other. On the published land cover of Chintamani for 2023 to 2025, 16% of the land has a tie, and nearly half of that was cropped in all three years; `none` leaves it without a class. Over the nine years from 2017, 7% of the land that was cropped in most years gets a class that is no crop. Whoever only asks for cropped or not should join the four classes first.
6. **Soil values on cropped land** come from a coarse map of soil and a mask of 10 m. The mask makes the map look finer than it is. Of a watershed with few crops the mean nitrogen is that of a few pixels of the coarse map, however many pixels of 10 m the mask has. The nitrogen map was not at hand. With the map of organic carbon in the topsoil in its place, 96 of the 114 watersheds of Chintamani have one single value under all their crops, though the least share of crops is 20%.
7. **The mean greenness** weighs seasons by the number of good dates. Clouds take dates away in the monsoon, and which way this moves the mean depends on the months. If all of July and August is taken out of the published series of the cropped land of Chintamani, the mean of a year from July to June is 0.366 and not 0.352, higher in each of the eight years from 2017. Without August to November it is 0.335, lower in six of the eight. The month in which cropped land is least green differs from year to year. That whole months are lost is assumed here.
8. **Fire figures of small watersheds.** `least` takes away single fires, and it does so more often in a small watershed, as more of its pixels are cut by its border. The days are a sum over pixels: a large watershed has more of them with the same density of fires. Divide the days by the sum of `part` over the pixels with known days, the last figure of the answer, before two watersheds are compared; the mean power is a mean already. In a mean over all pixels one large fire vanishes.
9. **A profile with one mistake** can, in the code, make far more land suitable than was meant: `5-10, 30-20` wants everything from 5 on. Read the cuts and labels back before a plantation is planned from them.
10. **The curve number of dry soil** is a value for one state of the soil. It is no yearly mean.
11. **A gradient at 30 m** is that of the hill, not of the field. A terraced slope of 20% has fields that are level.
