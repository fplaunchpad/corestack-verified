# Pipeline C: water bodies, villages and census

The rule in words, for revision `d5cdc25d` of CoRE Stack. Draft of 27 December 2026. A decision that the team or KC has to confirm is marked **CHOICE**. Where two answers are plausible, it is an argument. `utils.py` is `stats_generator/utils.py`, and the `swb` files are in `computing/surface_water_bodies/`.

The calculation joins tables. It has no pixels and no shapes. It gives the villages of each watershed, the people of a village and of a watershed, the employment works by region, year and category, and the census record of each water body.

## 1. Numbers

- Every input and result is a whole number. Areas are in square metres: 1 ha is 10,000.
- **-1 stands for a missing value**, in inputs and results. No real value is negative.
- **0 stands for no region** where a number of a watershed, village, water body or point is expected.
- `F(a, b)` is a / b rounded down, for a ≥ 0 and b > 0.
- `P(a, b)` is a share in hundredths of a percent: `F(10,000 × a, b)`. It is -1 if a is -1, or b is -1 or 0. So 10,000 is 100%, and P(1, 3) = 3,333.
- The formulas are meant in exact arithmetic. With the limits below every product fits in 63 bits.

**CHOICE, rounding.** Shares are rounded once, down. The code rounds percentages of area to two decimals and those of people to two or four, to the nearest, with floating point.

## 2. Inputs

A list "in strict order" has no two equal entries, and the entries grow by the first number and then by the second. So each pair occurs once.

| Table | Content |
|---|---|
| Watersheds | 1 to 10,000, numbered 1 to W. Each has an area, 1 to 10^9 |
| Villages | 0 to 10,000, numbered 1 to N **in growing order of their census number**. Each has an area, 1 to 10^9: the area of all its parts together, each place counted once |
| Village rows | 0 to 100,000. A village number (0 to N), and four counts: people, literate, SC, ST. Each count is -1 or 0 to 10^7. A village can have no row, one, or several |
| Overlaps | 0 to 1,000,000 triples (watershed, village, area) with both numbers from 1, in strict order of watershed and village. The area is at least 1, and at most the area of the watershed and that of the village |
| Works | 0 to 1,000,000. For each: a watershed (0 to W), a year (-1 or 1900 to 2200) and a category (0 to 7) |
| Works in villages | 0 to 1,000,000 pairs (work, village), both from 1, in strict order |
| Water bodies | 0 to 100,000, numbered 1 to B. Each has an area, 1 to 10^10 |
| Water bodies in watersheds, water bodies in villages | 0 to 1,000,000 pairs (body, watershed) and (body, village), all from 1, each list in strict order |
| Census points | 0 to 100,000. For each: spread area (-1 or 0 to 10^10, m²), capacity (-1 or 0 to 10^9, in units of `unit` m³) and depth (-1 or 0 to 1,000,000, millimetres) |
| Points near bodies | 0 to 1,000,000 pairs (point, body), both from 1, in strict order: the bodies that come within 90 m of the point |

In each village row:

- literate, SC and ST are each at most the people, where both are known;
- SC and ST together are at most the people, where all three are known.

Categories: 1 soil and water conservation, 2 land restoration, 3 plantations, 4 irrigation on farms, 5 other farm works, 6 off-farm livelihood, 7 community assets, 0 anything else. Appendix A has the texts.

**What the rule relies on about the areas of overlap.** They are taken as given.

1. A pair of watershed and village has one area, that of all parts of the village together. Rows of parts have to be merged first, also when two parts have the same shape.
2. Overlaps below half a square metre round to 0 and are left out. Such a pair does not meet.
3. Watersheds do not overlap each other. So the overlaps of one village add up to at most its area, plus `slack` for the rounding.
4. **Villages may overlap each other.** In Chintamani villages 621738 and 621739 have the same shape of 282 ha. So the overlaps of one watershed can add up to more than its area. The rule must not assume otherwise.
5. Not every part of a watershed lies in a village with a census number, and not every part of a village lies in a watershed.

**Arguments.**

| | Values | The code |
|---|---|---|
| `slack` | 0 to 1,000,000 m². 100 is enough for Chintamani, which needs 2 | none |
| `parts` | 0: the row with the most people stands for the village. 1: the rows are added | 1 |
| `carry` | 0: by area. 1: whole villages. 2: the village belongs to one watershed | lists whole villages, and adds nothing up |
| `first`, `last` | years, 1900 to 2200, `first` ≤ `last`, at most 100 years. Both count | villages: both count. Watersheds: the last is left out |
| `unknown` | 0: category 0 has its own column. 1: it counts as 7. 2: it is left out | 2 |
| `shared` | 0: a work in several villages counts in the one with the lowest number. 1: it counts in each | 1 |
| `have` | 0: there is no layer of works. 1: there is | a missing layer gives 0 works for each village |
| `least` | 0 to 1,000,000: below this many works a watershed is low | 100 |
| `unit` | 1 to 1,000 m³ in one unit of capacity | 1 |
| `noarea` | 0: a point without an area has area 0. 1: it is matched only when one body is near | 0 |
| `keep` | 0: a body keeps the point with the closest area. 1: the first point | local code: 0. Earth Engine: 1 |

## 3. The rule

### Part A. Villages of a watershed

**Step 1. Overlap.** A watershed *meets* a village if the pair is in the table of overlaps.

- The share of the watershed in the village is `P(overlap, area of the watershed)`. It can be 0 for a pair that meets. In Chintamani the code shows 0% for 21 of 877 pairs.
- The **main village** of a watershed is the one with the largest overlap. On a tie, the one with the lowest number. 0 if it meets none.
- The **home** of a village is the watershed with the largest overlap. On a tie, the one with the lowest number. 0 if it meets none.
- `open` is the area of the watershed minus the sum of its overlaps, or 0 if that is negative. `double` is the sum minus the area, or 0 if that is negative. At most one of the two is above 0.

> **CHOICE, tie.** The code names no main village, and no home. The tie is real: watershed `2_31468` has two villages of the same shape, 61.9 ha in each. Alternative: the village with more people.
>
> `open` is not the area outside all numbered villages, if villages overlap: a doubled place can hide an open one. That area cannot be had from this table.

### Part B. People

**Step 2. Counts of a village.** Rows with village 0 are ignored: they have no census number. In Chintamani these are 68 shapes with names of places and no people.

- `parts` = 0: of the rows whose people are known, take the one with the most people, and on a tie the first. All four counts are those of this row, also when one of them is -1. If there is no such row, all four are -1.
- `parts` = 1: each count is the sum over the rows. It is -1 if any row has -1 there, or if there is no row.

> **CHOICE, `parts`.** The code adds the rows, and so doubles most villages that have several (known, issue 603). In Chintamani six villages have two rows, each with the counts of the whole village. The town has 32 rows: one is the whole town, and 31 are its wards. With 0 the people are 298,289, with 1 they are 378,620. 1 is right only for a layer in which each row has the people of its own part. A village where each row has a part, and no row the whole, is counted too low with 0.

**Step 3. Shares of a village.** The literate, SC and ST shares are `P(count, people)`. The share of SC and ST together is `P(SC + ST, people)`, and -1 if one of the three counts is -1. It can be one more than the sum of the two rounded shares.

> **CHOICE, nobody lives there.** The share is -1. The code gives 0%, which looks like a village where nobody can read.

**Step 4. People of a watershed.** In hundredths of a person. Only villages with all four counts known take part. `gaps` is the number of villages that the watershed meets and that do not take part.

For a village with count `c`, area `S`, and overlaps that add up to `T` over all watersheds, let `D` be the larger of `S` and `T`. A watershed with the overlap `p` gets

| `carry` | hundredths of a person |
|---|---|
| 0 | `F(100 × c × p, D)` |
| 1 | `100 × c` |
| 2 | `100 × c` if the watershed is the home of the village, otherwise 0 |

The watershed has the sum of this over the villages that it meets and that take part, for each of the four counts. If there is no such village, all four are -1. The shares are `P` of these sums, for literate, SC and ST.

> **CHOICE, `carry`.** A percentage of a village is never averaged. Counts are carried, and the share is taken at the end. The code has no such total. The report of a watershed shows the figures of whole villages beside the share of its area. With 0 we assume that people live evenly over a village, and the share of the watershed is then still an estimate. With 1 a village counts in each watershed that it meets: 955,840 people in Chintamani, where 298,289 live.

**Step 5. Is the total kept?** With `carry` 0 or 2, the `rest` of a village is 100 × people minus what all watersheds got. It is at least 0. It holds the people in the part outside all watersheds, and with 0 also what was rounded away, less than one hundredth of a person for each pair. So for each village: rest + what the watersheds got = 100 × people. `rest` is -1 with `carry` = 1, where no total is kept, and for a village whose people are unknown. A village whose people are known, but another count is not, takes no part, so its rest is all its people.

### Part C. Employment works

If `have` = 0, the lists of works have to be empty, and every count, total, share and flag of this part is -1. Otherwise do steps 6 to 8 twice, for watersheds and for villages.

**Step 6. The regions of a work.** Its watershed, unless that is 0. Its villages are those in the pairs. With `shared` = 0 only the one with the lowest number counts.

**Step 7. Count.** Take each work through these questions, in this order. The first yes decides:

1. Is the year -1? It is *undated*.
2. Is the year before `first` or after `last`? It is *other years*.
3. Is the category 0, and `unknown` = 2? It is *left out*.
4. Has it no region? It is *outside*.
5. Otherwise it is *counted*: add 1 for each of its regions, in its year and category. With `unknown` = 1, category 0 becomes 7.

The five numbers of works add up to all works, for watersheds and for villages. For watersheds, and for villages with `shared` = 0, all entries of the table add up to *counted*. With `shared` = 1 they can add up to more.

**Every region has a count for each year and category**, 0 when there is none.

> **CHOICE, `unknown`.** The code means to count an unknown category as community assets in the watersheds, but the name it uses has no column, so the work is lost. For villages it is left out (issue 83). In Chintamani this is 2,056 of 23,923 works in watersheds.
>
> **CHOICE, years.** Calendar years, from the date in the record, as in the code. Whether that date is when the work began, or when it was photographed, is not stated.
>
> **CHOICE, `shared`.** With 1, a work in two villages of the same shape is counted twice. That is 8 works in Chintamani.

**Step 8. Totals and shares.** The total of a region is the sum over all years and the categories 0 to 7. The share of a category is `P(sum of the category over the years, total)`, so it is -1 when the total is 0. A watershed is `low`, 1, if its total is below `least`, and otherwise 0. A watershed without works is low.

> **CHOICE.** The code has no row for a watershed without works, so it is not low there (issue 447).

### Part D. Water bodies

**Step 9. Where a body lies.** For each body: the number of watersheds that it meets, and the number of villages. A shape without a census number does not count. No body is divided: areas are carried in pipeline A.

> **CHOICE.** Villages are counted by their number. The code counts different *names*, and also those of shapes without a census number. Two villages can share a name: 7 water bodies in Chintamani touch such a pair. Alternative: give the shapes without a number one of their own, and count them. They have names, and may be villages where nobody lives.
>
> **CHOICE, identifier.** A body keeps the identifier that its layer gives, and two bodies may not have the same. `swb2.py` makes one from the numbers of its watersheds and the place of the body in a list. That number changes when the list does. The caller holds the identifiers and passes only numbers.

**Step 10. Area of a census point.**

- If the spread area is at least 1, it is the area.
- Otherwise, if capacity and depth are both at least 1: `F(capacity × unit × 1000, depth)`. This is the volume over the depth, with 1000 for the millimetres. If this is 0, there is no area.
- Otherwise there is no area.

> **CHOICE, `unit`.** The code divides by 10,000 only, so it reads the capacity as cubic metres. The published values do not fit that (see faults.md). 1,000 is a guess.

**Step 11. A point chooses a body.** Of the bodies near it, the one with the smallest difference between its area and the area of the point. On a tie, the lowest number. 0 if no body is near.

If the point has no area:

- `noarea` = 0: its area is taken as 0, so it chooses the smallest body near it. This difference is a number like any other.
- `noarea` = 1: it chooses the body if exactly one is near, and otherwise 0. Its difference counts as larger than every number.

> **CHOICE, tie.** The local code sorts without a rule for ties, and Earth Engine takes the first of its list. Both depend on the order of the input.

**Step 12. A body keeps one point.** Of the points that chose it:

- `keep` = 0: the one with the smallest difference. On a tie, also among points without an area, the lowest number.
- `keep` = 1: the lowest number.

0 if no point chose it. A point that is not kept does not try another body. So a body has at most one point, and a point at most one body.

> **CHOICE.** Alternative: a point that loses tries its next body. The code does not.

## 4. What is refused

The input is checked in this order, and the first failure gives the status. Then **there are no other results at all**: each table of results is empty.

| Status | |
|---|---|
| 1 | an argument is outside its range |
| 2 | no watershed, more than 10,000, or an area outside its range |
| 3 | villages: too many, or an area outside its range |
| 4 | village rows: too many, a number or count outside its range, or counts that do not fit together. With `parts` = 1 also a village whose people add up to more than 10^7 |
| 5 | overlaps: too many, not in strict order, a number or an area outside its range, or a village whose overlaps add up to more than its area plus `slack` |
| 6 | works: too many, a value outside its range, pairs not in strict order, a pair with a work or village that does not exist, or a work when `have` = 0 |
| 7 | water bodies: the same for bodies and their two lists |
| 8 | census: the same for points and their list |

Status 0: everything is accepted. Overlaps of one *watershed* that add up to more than its area are accepted, and shown as `double`. All results are the same for every order of the village rows, with one exception: which of two rows with equally many people is taken. The order of the works changes nothing.

## 5. Results

For each watershed: main village, open, double, four sums of people and their three shares, gaps, works by year and category, total, eight shares, low. For each overlap: the share. For each village: home, four counts, four shares, rest, works by year and category, total, eight shares. The two lists of five numbers of works. For each body: two numbers of regions, and its point. For each point: its body.

## 6. Examples

Shares are in hundredths of a percent, people of a watershed in hundredths of a person.

**1. Rows of a village.** Counts are (people, literate, SC, ST).

| Village rows | `parts` = 0 | `parts` = 1 |
|---|---|---|
| two times (1000, 600, 200, 100) | the same. Shares 6,000, 2,000, 1,000, together 3,000 | (2000, 1200, 400, 200), the same shares |
| (900, 700, 90, 0), (500, 390, 60, 0), (400, 310, 30, 0) | (900, 700, 90, 0). Shares 7,777, 1,000, 0, together 1,000 | (1800, 1400, 180, 0), the same shares |
| (0, 0, 0, 0) | the same, all shares -1 | the same |
| none, or (-1, -1, -1, -1) | four times -1, all shares -1 | the same |
| (400, 300, -1, 20) | the same. Shares 7,500, -1, 500, together -1 | the same |

**2. Two rounded shares.** 3 people, 1 of them SC and 1 ST: 3,333 and 3,333, and together 6,666. With 7 people, 1 SC and 1 ST: 1,428 and 1,428, and together 2,857.

**3. Overlaps, a tie, and doubled villages.** Watersheds of 1000, 500 and 300 m². Villages of 800, 600, 600 and 200 m². Overlaps: (1, 1, 600), (1, 2, 250), (1, 3, 250), (2, 1, 200), (2, 2, 350), (2, 3, 350).

- Shares: 6,000, 2,500, 2,500, 4,000, 7,000, 7,000.
- Main villages: 1, 2, 0. Villages 2 and 3 tie in watershed 2.
- Homes: 1, 2, 2, 0. Watershed 1 has 600 + 250 + 250 = 1,100: open 0, double 100. Watershed 2 has 900: open 0, double 400. Watershed 3: open 300, double 0.

**4. People by area.** The same, with the counts (1000, 600, 200, 100), (300, 150, 100, 0), (300, 90, 0, 0), (50, 5, 5, 5), and `carry` = 0.

- Watershed 1: people 75,000 + 12,500 + 12,500 = 100,000. SC 15,000 + 4,166 = 19,166. All four: (100,000, 55,000, 19,166, 7,500), shares 5,500, 1,916, 750.
- Watershed 2: (60,000, 29,000, 10,833, 2,500), shares 4,833, 1,805, 416.
- Watershed 3 meets no village: four times -1.
- Rest: 0, 0, 0 and 5,000. Village 4 meets no watershed.

**5. The same with `carry` = 1.** Watersheds 1 and 2 both get (160,000, 84,000, 30,000, 10,000), shares 5,250, 1,875, 625. That is 3,200 people, where 1,650 live. Every rest is -1.

**6. The same with `carry` = 2.** Watershed 1: (100,000, 60,000, 20,000, 10,000), shares 6,000, 2,000, 1,000. Watershed 2: (60,000, 24,000, 10,000, 0), shares 4,000, 1,666, 0. Watershed 3: -1. Rest: 0, 0, 0, 5,000.

**7. Rounded away.** A village of 3 m² with 1 person has 1 m² in each of three watersheds. Each gets 33. The rest is 1.

**8. Slack.** A village of 9 m² with 10 people has 5 m² in each of two watersheds. With `slack` = 0 this is status 5. With `slack` = 1 the divisor is 10, each watershed gets 500, and the rest is 0.

**9. A village without figures.** A watershed of 10 m² meets two villages with 5 m² each, their whole area. One has (10, 5, 1, 0), the other four times -1. The watershed has (1,000, 500, 100, 0) and gaps 1. If only the second were there: four times -1, and gaps 1.

**10. Works.** `first` = 2020, `last` = 2022, two regions. As (regions, year, category): (1; 2020; 2), (1; 2020; 0), (1; 2022; 1), (1; 2023; 1), (1; -1; 1), (none; 2021; 3), (2; 2021; 0), (1 and 2; 2021; 4). The last can only be a work in two villages, and `shared` is 1.

| `unknown` | undated | other years | left out | outside | counted | sum of the table |
|---|---:|---:|---:|---:|---:|---:|
| 0 or 1 | 1 | 1 | 0 | 1 | 5 | 6 |
| 2 | 1 | 1 | 2 | 1 | 3 | 4 |

Region 1 has with `unknown` = 0 a total of 4, and 2,500 for each of the categories 0, 1, 2 and 4. The work of 2022 counts. With `shared` = 0 the last work counts in region 1 only, and the sums of the table are 5 and 3.

**11. Edge of `least`.** A total of 99 is low, 100 is not, and 0 is low. With `least` = 0 nothing is low.

**12. No layer, or no works.** With `have` = 0 every count is -1. With `have` = 1 and no work every count is 0, every share -1, and `low` is 1 for `least` = 100.

**13. A point without an area.** Bodies of 2,000 and 30,000 m² are near. With `noarea` = 0 it chooses the first, since 2,000 is closer to 0. With 1 it chooses none.

**14. Area from the capacity.** The same bodies. The point has no spread area, capacity 60 and depth 2,000 mm. With `unit` = 1 its area is 30 m², and it chooses the first body. With 1,000 it is 30,000 m², and it chooses the second.

**15. Tie of two bodies.** Two bodies of 10,000 m², and a point of 20,000: the first body.

**16. Two points for one body.** Bodies of 10,000 and 14,000 m², `noarea` = 1. Point 1 has 8,000 m² and is near both. Point 2 has 10,500 and is near the first. Point 3 has no area and is near the first. All three choose body 1, with the differences 2,000, 500 and none. With `keep` = 0 body 1 has point 2, with 1 it has point 1. Body 2 has none, though point 1 is near it.

**17. Refused.** The overlaps (1, 1, 600), (1, 1, 20) are two parts of one village: status 5. So are (2, 1, 5), (1, 1, 5), in the wrong order. A village row (100, 101, 0, 0) has more literate than people: status 4. SC 60 and ST 50 of 100: status 4.

**18. Empty tables.** One watershed of 10 m², and nothing else: main village 0, open 10, double 0, people -1, gaps 0, and with `have` = 1 a total of 0.

## Appendix A. Texts of the categories

Runs of spaces count as one space, and spaces at the ends are dropped. Then:

| Text | Category |
|---|---:|
| `SWC - Landscape level impact` | 1 |
| `Agri Impact - HH, Community` | 2 |
| `Plantation` | 3 |
| `Irrigation - Site level impact` | 4 |
| `Irrigation Site level - Non RWH` | 5 |
| `Household Livelihood` | 6 |
| `Others - HH, Community` | 7 |
| anything else, also `Un Identified`, an empty text and no text | 0 |

The published layer writes category 2 with two spaces before `Community`.

The year of a work is the calendar year of its date. In the layer of Chintamani dates look like `2019-07-05 12:04:33.44` or `05-Jul-19 12:04:33.44`, with 0 to 6 digits after the point. Two digits stand for 2000 to 2099. A date that cannot be read is -1. This reading is done by the caller.

## Points that were left open

The second program was written from the words alone, and its author listed where they left room. These readings are part of the rule. They were settled on 27 December 2026, before any proof of this pipeline.

1. Status 4 with `parts` = 1: if a count of one row is -1, the sum of that village is -1, and there is no total to refuse.
2. Status 4: rows with the village number 0 are checked like all rows. They do not count towards 10^7. With `parts` = 0 there is no sum, so no village is refused for it.
3. Step 1: the area of a village and each overlap are rounded to the nearest whole number, halves up. The caller does this.
4. Step 5: with `carry` = 2, the `rest` of a village that takes no part is all its people, as with 0.
5. Step 7: the column of category 0 is always there. With `unknown` 1 or 2 it is 0. Step 8 has eight shares, one for category 0.
6. Step 10: a spread area of 0 is a missing one.
7. Step 11: with `noarea` = 1, a point whose capacity gives 0 has no area.
8. Appendix A: the clock time is needed. Capitals in the name of the month do not matter.
9. A work in a shape without a village number counts as *outside*, like a work beyond the tehsil. In Chintamani these are 1,090 works, 1,008 of them with a known category. *Code*: shows them under the name of the shape.
