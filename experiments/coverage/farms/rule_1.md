# The outline of a tehsil, its farms and their crops: the rule in words

For the farm layer of CoRE Stack at revision `d5cdc25d`. Draft of 28 December 2026. A line with **CHOICE** is a decision that the team should confirm. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does. [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong. The water and the drought of a farm are in [rule_2.md](rule_2.md), and nothing of it is needed here.

| Section | Question | Entry |
|---|---|---|
| 2 | which points belong to a tehsil, when small gaps between its watersheds are closed | 243 |
| 3 | which of several records with one number is the farm | 244 |
| 4 | to which crop year a period belongs | 251 |
| 5 | which crop a farm has in a year | 252 |
| 6 | the windows and dates of a series of NDVI | 156 |

Each section is a question of its own. Section 5 uses section 4.

**Where the rules come from.** All five are only in the code. No publication or manual is named there.

**What is an input.** The outlines of farms, the crops with their periods and how sure they are come from a service of Google that applies trained models to satellite images. The rule takes them as they are. It does not say that a crop is right.

## 1. Numbers

- Every input and result is a whole number. **`M` = -10^18 means missing**, and no other number does.
- Times are in seconds since 1 January 1970, 00:00 UTC. Days are counted from 1 January 1970, which is day 0. The calendar is the Gregorian one, and every day has 86,400 seconds.
- **Down** is the largest whole number that is at most v.
- **Refusals**: the reasons of a section are looked at in the order of its list, each over the whole input, and the first that holds is the answer. There are no figures then.
- **Every number is checked, also one that has no effect** with the arguments that are given, or that belongs to something that is left out. A number that is not whole, where a whole one is asked for, is refused by the reason for this number. An argument that is a word, such as `blank`, has only the values that are named. Another word is a mistake of the caller, and the rule has no reason for it.
- An empty list is not refused unless that is said. The number of watersheds, corners, points, records and predictions has no limit.

## 2. The outline of a tehsil

**Input.** A list of watersheds. Each is a list of parts, each part a list of rings, and each ring a list of corners (`x`, `y`), longitude and latitude in units of 10^-15 degrees. A width `t` in the same unit. A list of points that are asked for.

**The land.** An edge joins each corner of a ring to the next, and the last to the first, and is straight in degrees. A point that is on no edge is in a ring when a ray from it to the east crosses an odd number of edges, where an edge counts when exactly one of its ends is strictly north of the ray and it meets the ray, so strictly east of the point. It is in a part when it is in an odd number of its rings. The *land* is every point that is in at least one part of at least one watershed, and every point on an edge. So the edge of a hole is land too.

Rings are taken as they stand. A corner can come twice, the first corner can come again at the end, sides can cross, and a ring can have no area: then its edges are land. A ring that is twice in one part leaves only its edges as land. In two parts, or in two watersheds, its inside is land.

**Squares.** A square has its sides along the two axes, a side of 2 · `t`, and its border belongs to it. A square is *free* when it has no point in common with the land. With `t` = 0 a square is a single point.

**Rule.** A point is *outside* when some free square contains it. All other points belong to the tehsil.

The square can lie anywhere, with the point inside or on its border. Its corners need not be whole numbers. It can reach beyond 180 and 90 degrees: the plane is flat, has no end, and is not joined at 180 degrees.

**Answer** for each point, in the order asked: 1 when it is on the land, 2 when it is not on the land and belongs to the tehsil (a gap that is closed), 0 when it is outside.

**What follows from this.** Land is never lost. A larger `t` never takes a point away. A gap that runs along an axis is closed when it is at most 2 · `t` wide, and exactly 2 · `t` is closed. The largest and smallest `x` and `y` of the tehsil are those of the land. With `t` = 0 nothing is added.

**Refused:** 1. *Width*: `t` not from 0 to 10^12. 2. *Empty*: no watershed. 3. *Shape*: a watershed without a part, a part without a ring, or a ring with fewer than 3 corners. 4. *Corner*: an `x` of a corner not from -180 · 10^15 to 180 · 10^15, or a `y` not from -90 · 10^15 to 90 · 10^15. 5. *Point*: the same for a point that is asked for.

> **CHOICE, `t`.** *Code*: 0.00001 degrees, so `t` = 10^10. Gaps of up to 2.2 m are closed.
>
> **CHOICE, squares.** *Code*: it moves the border out by `t`, with pointed corners, and back again. That is a way to calculate and not a statement about points. A circle in place of the square would be the same in all directions, but its border does not consist of straight lines. In Chintamani the code adds 14.0 m² to 1,408 km². The rule adds 14.8 m²: all that the code adds, and 0.76 m² more in sharp notches.
>
> **CHOICE, slanted gaps.** A gap at 45° is closed up to a width of 2.83 · `t`, and by the code up to 2 · `t`.
>
> **CHOICE, a broken result.** *Code*: if the result is empty or its rings cross, the land without closing is taken, and nothing says so. The rule has no such case.

**Examples.** Lengths are in units of `t` = 10^10. `A` is the square from (0, 0) to (100, 100).

1. `A` and the box from (102, 0) to (200, 100). The gap is exactly 2 wide. (101, 50): 2. (100, 50), on an edge: 1. (50, 50): 1. (101, 100), at the mouth of the gap: 2, since a square through it cannot avoid both corners. (101, 100.5): 0. (300, 50): 0. With `t` = 0, (101, 50): 0.
2. The box starts one unit of 10^-15 degrees further east: (101, 50) is 0. It starts at 103: (101.5, 50) is 0.
3. *Slanted.* The triangles (0, 0), (100, 0), (100, 100) and (0, h), (100, 100 + h), (0, 100 + h). With h = 4 the gap is 2.83 wide, and (50, 52) is 2. With h = 5, (50, 52.5) is 0.
4. *A notch.* The ring (0, 0), (20, 0), (20, 15), (10, 5), (0, 15). At height y the notch is 2 · (y - 5) wide, so the lower side of a free square is above 6. (10, 5): 1. (10, 5.5): 2. (10, 6): 2. (10, 6.5): 0.
5. *A hole.* `A'` from (0, 0) to (10, 10) with a square hole that starts at (4, 4). Hole of side 2: (5, 5) is 2. Hole of side 3: (5.5, 5.5) is 0, (4.01, 4.01) is 0, and (4, 5), on the edge of the hole, is 1.
6. *A ring twice.* The ring (0, 0), (10, 0), (10, 10), (0, 10), twice in one part: (5, 5) is 0 and (0, 5) is 1. In two parts: (5, 5) is 1.
7. *The end of the map.* A box from 100 to 1 west of 180 degrees, and from 0 to 100 in y. The point 0.5 west of 180 degrees, at y = 50, is 0: a free square through it reaches beyond 180.

## 3. Farms that are there twice

**Input.** A list of records. Each has:

| Field | Meaning | Range |
|---|---|---|
| `farm` | the number of the farm, 0 if the record has none | 0 to 10^9 |
| `inside` | 1 when some of its shape is in the tehsil, else 0 | 0, 1 |
| `when` | time of the image, in seconds | -10^12 to 10^12, or `M` |
| `sure` | how sure the model is that it is a field, in units of 10^-18 | 0 to 10^18, or `M` |
| `area` | area, in units of 10^-9 m² | 0 to 10^18, or `M` |

**Rule.**

1. With `cut` = 1 the records with `inside` 0 are left out. With `cut` = 0, `inside` has no effect.
2. With `blank` = `drop` the records with `farm` 0 are left out. With `blank` = `one` they are all records of one farm with the number 0, which is a farm like the others.
3. Of the records that are left, one is kept for each farm. Record a comes before record b when it has the larger `when`; if these are equal, the larger `sure`; if these are equal too, the larger `area`; and if all three are equal, the earlier place in the list. A missing number comes after every number, and two missing ones are equal. The record that comes before all others of its farm is kept.

**Answer.** For each record, in the order of the list, 1 if it is kept and else 0. Then the number of farms with more than one record after step 2. Then the number of records left out in step 2. A record that step 1 has left out is not among them, also when its `farm` is 0.

**Refused:** 1. *Farm*. 2. *Inside*. 3. *Value*: `when`, `sure` or `area` out of range.

> **CHOICE, one record for each number.** The number of a farm is made from the place of its centre. *Code*: two shapes with the same centre are one field, seen on two days. They can also be two things: see `cut`.
>
> **CHOICE, `blank`.** *Code*: `one`, where the shapes are read, so of all fields without a number one is left. Where the crops are read, such records are left out. We recommend `drop`. The answer says how many there were among the records that step 1 leaves.
>
> **CHOICE, `cut`.** *Code*: `cut` = 1 for the shapes, which are cut to the tehsil first, and only fields. For the crops all records are taken, `cut` = 0, with trees, wells and ponds among them. So the two can choose different records (fault 3). We recommend one choice for both, with fields only.
>
> **CHOICE, the newest wins**, also with a low `sure`. *Code*: the same.

The text of a number is compared outside this rule: two records have the same `farm` when their texts are the same, without blanks at the ends.

**Examples.** Records 1 to 10, as `farm`, `inside`, `when`, `sure`, `area`:

| | | | | |
|---|---|---|---|---|
| 1 | 5, 1, 100, 8, 50 | | 6 | 6, 1, M, M, 10 |
| 2 | 5, 1, 200, 6, 40 | | 7 | 6, 1, M, 5, 1 |
| 3 | 5, 1, 200, 7, 30 | | 8 | 6, 0, 300, 9, 20 |
| 4 | 5, 1, 200, 7, 30 | | 9 | 0, 1, 1, 1, 1 |
| 5 | 5, 1, M, 9, 90 | | 10 | 0, 1, 2, 1, 1 |

1. `cut` 1, `drop`: 3 and 7 are kept. 2 farms with more than one record, 2 records left out.
2. `cut` 0, `drop`: 3 and 8 are kept. 2 and 2.
3. `cut` 1, `one`: 3, 7 and 10 are kept. 3 and 0.
4. No record: nothing, 0 and 0.
5. *Outside and without a number.* A record 11 is added: 0, 0, 5, 1, 1. With `cut` 1 and `drop` still 2 records are left out in step 2. With `cut` 0 and `drop` they are 3. The other numbers are as before.
6. *Settled by the area.* 8, 1, 50, 5, 3 and 8, 1, 50, 5, 4: the second is kept. 1 farm with more than one record, 0 left out.
7. *No effect, and refused.* `cut` 0 and a record with `inside` 2: refused, *Inside*.

## 4. The crop year of a period

**Input.** `start` and `end`, times in seconds, and `shift`, in seconds.

**Crop year** y begins on 1 July of year y at 00:00 of the local clock, and ends where crop year y + 1 begins. The local clock is `shift` seconds ahead of UTC. So it begins at `day` · 86,400 - `shift`, where `day` is the day number of 1 July. The start belongs to the year and the end does not.

**Rule.** If `end` is at most `start`, there is no year. Otherwise the *overlap* with crop year y is the smaller of the two ends minus the larger of the two starts. The answer is the crop year with the largest overlap, and among equals the earlier one, and this overlap in seconds. It is always above 0. The answer can be 1899, for a period at the beginning of 1900. That is the only crop year before 1900.

`M` is not a time here. A `start` or `end` that is `M` is refused as *Time*.

**Refused:** 1. *Time*: `start` or `end` not from -2,208,988,800 to 4,102,444,799, which is from 1900 to 2099. 2. *Shift*: not from -50,400 to 50,400.

> **CHOICE, `shift`.** *Code*: 0, so the year begins at 5:30 in the morning in India. 19,800 is the clock of India.
>
> **CHOICE, the largest part decides.** A crop that is sown in May and cut in October belongs to the year from July. *Code*: the same. It could also be the year in which it is sown or cut.

Day numbers of 1 July: 181 in 1970, 17,713 in 2018, 18,078 in 2019, 18,444 in 2020, 18,809 in 2021. With `shift` 0 crop year 2019 begins at 1,561,939,200, and 2020 at 1,593,561,600.

**Examples**, with `shift` 0 unless said.

1. From 5 July 2019 to 1 November 2019, both at 00:00: 2019, overlap 119 days = 10,281,600.
2. From 30 days before to 30 days after the start of 2020: 2019, 2,592,000. With one second more at the end: 2020, 2,592,001.
3. From the start of 2018 to that of 2021: 2019, as it has 29 February 2020. Overlap 366 days = 31,622,400.
4. From 1,561,939,199 to 1,561,939,200: 2018, 1. The second after it: 2019, 1.
5. From 1,561,919,400 to 1,561,919,401: 2018, 1. With `shift` 19,800: 2019, 1.
6. `end` = `start`: no year.
7. From 1 January 1900, -2,208,988,800, to the day after, -2,208,902,400: 1899, 86,400.
8. `start` = `M`: refused, *Time*.

## 5. One crop for each farm and year

**Input.** `shift` as in section 4, and a list of predictions, each with `farm` as in section 3, `start` and `end` in seconds, three crops `c1`, `c2`, `c3`, each a number from 1 to 10^9 or 0 for none, and three numbers `s1`, `s2`, `s3` that say how sure each is, in units of 10^-18.

**Rule.**

1. A prediction is *usable* when `farm` is not 0, `c1` is not 0 and `end` is after `start`. The others are left out.
2. Its crop year and overlap are those of section 4.
3. For each farm and crop year with a usable prediction one of them is taken. With `first` = `long`, a comes before b when it has the larger overlap; if equal, the larger `s1`; if equal, the smaller `start`, that of the whole period, also when it lies before the crop year; if equal, the earlier place in the list. With `first` = `sure` the first two are exchanged: `s1`, then the overlap, then `start` and the place as before. A missing `s1` comes after every number, and two missing ones are equal.

**Answer.** One line for each farm and crop year with a usable prediction, by `farm` and then by year, both growing: farm, year, the place in the list of the one that is taken, from 1; its three crops and its three `s`, unchanged; its first and its last day; its overlap; and how many usable predictions this farm has in this year, the taken one included. The day of a time is down((time + `shift`) / 86,400), and the last day is the day of `end`.

**Refused:** 1. *Shift*. 2. *Farm*: not from 0 to 10^9. 3. *Time*: as in section 4. 4. *Crop*: not from 0 to 10^9. 5. *Sure*: not from 0 to 10^18 and not `M`. This holds for predictions that are not usable too. One time or crop that is `M` refuses the whole input: "no crop" is 0, and a period without an end has to be left out before.

> **CHOICE, one crop a year.** *Code*: the same. A farm with rice in kharif and groundnut in rabi keeps one of them, and nothing says that there was another. The last number of each line does.
>
> **CHOICE, `first`.** *Code*: `long`. So the longer crop wins, also when the model is far less sure of it. `sure` takes the crop that is most certain. Neither answers "what grows in kharif". For that the year would have to be cut into seasons first.
>
> **CHOICE, the overlap counts and not the length.** A crop of 300 days, of which 160 are in this year, loses to one of 170 days. *Code*: the same.
>
> **CHOICE, the last day.** A period that ends at 00:00 has that day as its last. *Code*: the same.
>
> **CHOICE, `c2` and `c3`** are the second and third guess of the model for the same period. They are not a second and third crop. *Code*: the same.

**Examples**, with `shift` 0. All `farm` are 7 unless said.

1. Rice, `c1` = 1, `s1` = 95 · 10^16, from 5 July to 1 November 2019, 119 days. Groundnut, `c1` = 2, `c2` = 1, `s1` = 40 · 10^16, `s2` = 30 · 10^16, from 1 December 2019 to 5 April 2020, 126 days. `long`: year 2019, the second, days 18,231 to 18,357, overlap 10,886,400, 2 predictions. `sure`: the first, days 18,082 to 18,201, overlap 10,281,600, 2 predictions.
2. *Ties.* B is the start of 2019. As `start`, length, `s1`: (B + 50, 100, M), (B + 50, 100, 5), (B + 40, 100, 5), (B + 40, 100, 5), (B, 99, 9). `long` takes the third. `sure` takes the fifth.
3. (B + 50, 100, M) and (B + 40, 100, M): the second.
4. A prediction without `c1`, one of length 0 and one with `farm` 0: no line.
5. One prediction each for farm 8 in 2020, farm 7 in 2021 and farm 7 in 2020, in this order: the lines are 7 and 2020 from place 3, 7 and 2021 from place 2, 8 and 2020 from place 1.
6. *Ties with `sure`.* (B, 100, 5) and (B, 200, 5): the second, by the overlap. (B + 50, 100, 5), (B + 40, 100, 5) and (B + 40, 100, 5): the second, by `start` and then by place.
7. *The start of the whole period.* (B, 200, 5) and (B - 100, 300, 5). Both have the overlap 200 with 2019. The second is taken, with `long` and with `sure`.
8. A usable prediction, and one with `farm` 0 and `end` = `M`: refused, *Time*. With `c1` = `M` in place of that: refused, *Crop*.

## 6. The windows of a series of NDVI

**Input.** `first` and `last`, day numbers.

**Rule.** The windows follow each other. The first begins on the day `first`. A window that begins on day s ends on day s + 364, and the next one begins on this same day. A window is made only when its end is at most `last`. The first that would end later ends the list.

The dates of a window are s, s + 14, s + 28 and so on to s + 364, 27 in all, as 26 · 14 = 364. The date that two windows share is one date of the series. The *land cover* of a window is given as a year: the calendar year in which s lies. It stands for the crop year with this number, which begins on 1 July.

**Answer.** For each window its first day, its last day and the year of its land cover. Then the day that is reached: the end of the last window, or `first` if there is none. Then the dates of the series, each once, in order: 26 · n + 1 for n windows, and none for n = 0.

If `last` is before `first`, there is no window.

**Refused:** 1. *Day*: `first` or `last` not from -25,567 to 47,481, which is from 1900 to 2099.

> **CHOICE, 364 days.** *Code*: the same. The start moves back by one day each year, by two over a 29 February. That is what keeps all dates 14 days apart. In the published series of Chintamani this holds for all 209 dates from 1 July 2017 to 21 June 2025. The other way would be to begin each year on 1 July, with a last step of one or two days.
>
> **CHOICE, the rest is left out.** Up to 363 days at the end are in no window. *Code*: the same. It stores the day that is reached.
>
> **CHOICE, the shared date.** A value for it can be worked out in both windows. *Code*: it keeps that of the earlier one. This changes no answer here, as only dates are given.
>
> **CHOICE, one land cover for a window**, that of the calendar year of its first day. With `first` on 1 July every later window begins on 30 June or earlier, so its first days, 10 of them in the ninth window, belong to the crop year before. *Code*: the same.

**Examples.**

1. From 1 July 2017, day 17,348, to 30 June 2026: 9 windows. The first two are 17,348 to 17,712 with land cover 2017, and 17,712 to 18,076 with 2018. The day reached is 20 June 2026. 235 dates.
2. `last` = `first` + 364: one window, 27 dates. `last` = `first` + 363: none, and the day reached is `first`.
3. *Not on 1 July.* From 1 January 2018, day 17,532, to day 18,260: 17,532 to 17,896 with land cover 2018, and 17,896, which is 31 December 2018, to 18,260, also with 2018. 53 dates. The day reached is 18,260.

## 7. What a reader of the figures has to look at

These follow from the rule as it stands.

1. *A closed gap has no owner.* It belongs to the tehsil but to no watershed. Figures of the watersheds do not have it.
2. *The tehsil is the sum of its watersheds.* It is not the border of the administration. In Chintamani the 114 watersheds have 1,408 km², and the panchayats of the tehsil 880. 38% of the land of the watersheds lies outside them, and 23 watersheds have less than a tenth of their land inside ([#1024](https://github.com/fplaunchpad/core-stack-backend/issues/1024)). A farm there can belong to two tehsils. Between the watersheds are 64 holes above 1 ha, 10.2 km² together, that are far too wide for section 2 to close, the largest of 653 ha. 3.8 km² of all holes lie in the panchayats, and a farm there is outside.
3. *A farm that is cut at the border keeps the area of the whole field* in the layer ([#221](https://github.com/fplaunchpad/core-stack-backend/issues/221)). In section 3 the area only orders the records.
4. *A farm without a line in section 5* has no usable prediction for that year. That does not mean that nothing grew.
5. *Two crops a year.* The count in section 5 shows them. It also counts two predictions for the same crop.
6. *A crop over several years*, such as sugar cane, has one prediction and so one year. The other years are empty. Cane that is predicted once for each calendar year goes missing too. Three periods, 10 January to 28 December 2019, 1 January to 25 December 2020 and 3 January to 30 December 2021, give 2019 with the cane of 2020 and a count of 2, no line for 2020, and 2021 ([#1023](https://github.com/fplaunchpad/core-stack-backend/issues/1023)).
7. *A crop with half of its days on each side of 1 July* can move to the other year by one day more or less. The overlap, beside the length of the period, shows how near it was.
8. *The series of NDVI has gaps of its own*, which are filled from dates up to 120 days away before the values are given out. Section 6 is about its dates only.
9. *The land cover of a window fits only when `first` is near 1 July*, as in the code. The year is the calendar year of its first day. For a window that begins from January to June this is a crop year that has not begun: a window from 1 January 2018 gets the land cover of July 2018 to June 2019, though half of the window lies before. Two windows can then have the same year.
10. *A newer record of a field without predictions takes its crops away*, in all years, as section 3 keeps the newest record only.
11. *An outline that runs twice over the same ground* has nothing there, by the count of edges in section 2.
12. *The line of a past year can change.* A crop that is still standing is seen until today only. Cotton sown on 10 May 2025 and seen until 30 July belongs to 2024. Seen until 20 November it belongs to 2025, and what was in second place for 2024 comes back.
13. *A crop of the hot season can hide in the year before.* Rice from 15 May to 13 August 2025 belongs to 2024, with 47 days before 1 July and 43 after it, and loses to groundnut from December to April, and 2025 has no line.
