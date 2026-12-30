# Places: which watershed, which village, which facility: the rule in words

For CoRE Stack at revision `d5cdc25d`. Draft of 29 December 2026. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* says what CoRE Stack does. Figures from the records of villages and watersheds are in [rule_2.md](rule_2.md), which shares nothing with this file but the cleaning of a name. [boundary.md](boundary.md) says what is covered, [faults.md](faults.md) what looks wrong.

| Section | Question | Entry | Where the definition comes from |
|---|---|---|---|
| 3 | watersheds of a tehsil | 130 | only the code |
| 4 | the watershed of a mine, a site or a conflict | 256 | only the code |
| 5 | employment works in an area | 350 | only the code |
| 6 | facilities inside villages | 345 | only the code |
| 7 | the point that stands for a village | 344 | only the code, which asks a library for it. The steps are those of the GEOS library |
| 8 | nearest facility of each class | 344 | the great circle distance on a sphere ("haversine") with the mean radius of the Earth; the choice in the code |
| 9 | distance of a group of services | 344 | `facility_classifications.yaml` |

Each section from 3 to 9 is a question of its own, with its own input. All use sections 1, 2 and 10. In the code the answer of 7 goes into 8, and that of 8 into 9.

## 1. Numbers and texts

- Every input is a whole number, a text or a mark. Sums, products and quotients are exact fractions, and a result is rounded once, at the end. Every decision (is it in, is it enough, which is larger) is made on the exact fractions, except in section 8, where it says so.
- **Nearest** is the largest whole number that is at most v + 1/2. So a half goes up.
- **Missing** is a mark of its own, `M`, and not a number. In rule 2 it is a number. Here that number would be a position.
- **Positions** are degrees on WGS 84, longitude `x` to the east and latitude `y` to the north, in *units* of 10^-15 degree. `x` is from -180 to 180 degrees and `y` from -60 to 60, both ends included. A position has both or is `M`. -180 and 180 degrees are two places in sections 2 to 7, as edges are straight in degrees, and one in section 8.
- A **share** in a result is in millionths, nearest.
- A **text** is a list of Unicode characters. *Cleaning* a text is this, in this order. Each letter A to Z becomes a to z. Each hyphen `-`, underscore, tab, line end and carriage return (the signs 45, 95, 9, 10 and 13) becomes a space. Spaces at both ends go, and several in a row become one. No other sign changes: not a letter with an accent, a letter of another script, a bracket, a long dash or a no-break space. A text is **blank** when it is `M` or when nothing is left after cleaning.

## 2. Shapes

A **ring** is a list of corners. An edge joins each corner to the next and the last to the first. A **part** is a list of rings, the first its outer one and the others holes. An **outline** is a list of parts. All edges are straight in degrees. An empty list, a ring of one or two corners and a ring that crosses itself are allowed. A ring of one corner has one edge, from the corner to itself.

**In.** A point is in a ring when an odd number of its edges count. An edge counts when exactly one of its two ends is strictly north of the point, and it passes strictly east of the point at the latitude of the point. A point is in a part when it is in an odd number of its rings, and in the outline when it is in at least one part. So of a rectangle the west and the south side are in, and the east and the north side are out. When outlines cover the land without gaps and overlaps, each point is in exactly one. This is the definition of [native/outline](../../../native/outline/README.md).

**Touch.** Two outlines touch when an edge of one and an edge of the other have a point in common, or a corner of one is in the other. A point touches an outline when it is in it or on one of its edges. So every side counts here. An outline without a corner touches nothing.

**Shared area** of two outlines is the area of the points that are in both, in square degrees, as an exact fraction. The area of an outline is what it shares with itself. This is the definition of [native/overlaps](../../../native/overlaps/README.md) with `degrees`. Only shares of areas are used here, never an area alone.

**Numbered outlines.** A list of watersheds or villages has a number and an outline in each line. All lines with one number are **one region**: its outline has the parts of all of them. Its place in the list is that of its first line. In sections 3 and 4 a number is from 1 to 10^9.

> **CHOICE, one number in two lines.** *Code*: each line for itself. A watershed in two pieces is then given twice.
>
> **CHOICE, square degrees.** At 28° the ground under a square degree shrinks by 0.9% for each degree to the north. For the share of a shape of 10 km this is less than 0.05%. *Code*: the same.

## 3. Watersheds of a tehsil (entry 130)

**Input.** *Tehsils*: a list of lines, each with three texts, state, district and tehsil, and an outline. The three texts that are *asked* for. *Watersheds*: numbered outlines. `meet` = `share` or `touch`. `least`, a share in millionths, 0 to 1,000,000.

**Rule.**

1. A line of tehsils is *found* when none of its three texts is blank and each, cleaned, is equal to the one that is asked for, cleaned. The *tehsil* is one outline with the parts of all found lines.
2. For each watershed, `s` is its shared area with the tehsil and `a` its area.
3. With `share` a watershed is chosen when `s` > 0 and 1,000,000 · `s` ≥ `least` · `a`. With `touch` it is chosen when it touches the tehsil. `least` then has no effect.

**Answer.** The number of found lines. The number of lines with a blank text. The number of watersheds with `a` = 0, each region once. The chosen watersheds by growing number, each with its share `s` / `a`, which is `M` when `a` = 0. With no line found, no watershed is chosen. That is an answer, and the 0 says why.

> **CHOICE, `meet`.** *Code*: `touch`, so a neighbour with one corner in common is a watershed of the tehsil. We recommend `share`.
>
> **CHOICE, `least`.** *Code*: none. We recommend 10,000, one percent. In Chintamani, with the villages in place of the tehsil, all 114 published watersheds have a share above 0, 108 above 1%, 91 above 10% and 75 above one half. For sums over tehsils 500,001 gives each watershed to one tehsil at most. With exactly one half a watershed that is shared equally goes to both.
>
> **CHOICE, names.** *Code*: takes out every sign that is not a letter a to z, a digit, a space or one of `, : ; _ -`. So `Kota (North)` and `Kota North` are one tehsil, and so are all names in another script, as nothing is left of them ([faults](faults.md), 7).
>
> **CHOICE, the whole watershed.** The answer names whole watersheds, not cut at the tehsil. *Code*: the same unless asked to cut.

**Examples.** Rectangles are west, south, east, north, in hundredths of a degree. The tehsil is (0, 0, 10, 10), named `Aa`, `Bb`, `Cc`. Watersheds: 1 = (2, 2, 4, 4), 2 = (10, 0, 20, 10), 3 = (10, 10, 12, 12), 4 = (-9, 0, 1, 10), 5 = (30, 0, 40, 10). Shares in percent.

| | Question | Answer |
|---|---|---|
| 3.1 | `share`, `least` 0 | 1 with 100, 4 with 10 |
| 3.2 | `touch` | 1 with 100, 2 with 0, 3 with 0, 4 with 10 |
| 3.3 | `share`, `least` 100,000; 100,001 | 1 and 4; 1 |
| 3.4 | asked `aa `, `B_b`, `CC` | nothing found, as `b b` is not `bb`. With ` BB` in its place as 3.1 |
| 3.5 | asked `Cc (North)` | 0 lines, no watershed |
| 3.6 | a second line `aa`, `bb`, `cc` with (10, 0, 20, 10), `share`, 0 | 2 lines. 1, 2 with 100, 4 |
| 3.7 | two lines of watersheds, both number 1: (2, 2, 4, 4) and (12, 2, 14, 4) | one watershed, 1 with 50 |
| 3.8 | a watershed 6 that is a line, (5, 5) to (6, 6) | `share`: not chosen, 1 without area. `touch`: 6 with `M` |
| 3.9 | a line with `M`, `Bb`, `Cc` and (10, 0, 20, 10) | as 3.1, 1 line with a blank |
| 3.10 | `touch` with `least` 1,000,001; asked `--` for the state | *Argument* for both |
| 3.11 | a tehsil with the hole (1, 1, 5, 5), `touch` | 1 is in the hole and not chosen |

## 4. The watershed of a feature (entry 256)

**Input.** *Watersheds*: numbered outlines. *Features*: a list, each a position, an outline or `M`. They are mines, green credit sites, land conflicts, factories or ecological spaces. `pick` = `largest` or `first`.

**Rule.** A feature that is `M` or an outline without a corner has no place: state 3. For the others:

- `largest`, an outline: the watershed with the largest shared area, if that is above 0. Of two with the same area the lower number.
- `largest`, a position: the watershed that it is in. Of two the lower number.
- `first`, both kinds: the first watershed in the list that the feature touches.

If there is one, the state is 1, else 2.

**Answer.** For each feature its state; the number of the watershed, 0 without one; the share of the feature that lies in it, `M` without one or when the feature is an outline with area 0; and `others`, how many other watersheds share an area above 0 with it, or for a position hold it, and 0 without a watershed. The share of a position is 1,000,000 when it is in the watershed, and 0 when it only touches it.

> **CHOICE, `pick`.** *Code*: `first`, in both versions, and neither says which is first. The local one takes the order of a search index: in 169 of 200 made-up cases it is not the first of the list, and turning the list round changes nothing. We recommend `largest` ([#312](https://github.com/fplaunchpad/core-stack-backend/issues/312)).
>
> **CHOICE, one watershed for a feature.** A site in two watersheds shows in one only. `others` says that there are more.
>
> **CHOICE, a point on a side** is in the watershed to its east or north. On the outer side of the last watershed it is in none with `largest`, and the next tehsil has it.

**Examples.** Watersheds 1 = (0, 0, 10, 10), 2 = (10, 0, 20, 10), 3 = (20, 0, 30, 10), in this order. Answer: state, number, share in percent, others.

| | Feature | `largest` | `first` |
|---|---|---|---|
| 4.1 | outline (9, 2, 19, 8) | 1, 2, 90, 1 | 1, 1, 10, 1 |
| 4.2 | outline (5, 2, 15, 8) | 1, 1, 50, 1 | 1, 1, 50, 1 |
| 4.3 | the same, list 2, 1, 3 | 1, 1, 50, 1 | 1, 2, 50, 1 |
| 4.4 | position (10, 5) | 1, 2, 100, 0 | 1, 1, 0, 1 |
| 4.5 | position (30, 5) | 2, 0, `M`, 0 | 1, 3, 0, 0 |
| 4.6 | outline (30, 0, 40, 10) | 2, 0, `M`, 0 | 1, 3, 0, 0 |
| 4.7 | outline of the two corners (5, 5), (15, 5) | 2, 0, `M`, 0 | 1, 1, `M`, 0 |
| 4.8 | `M`; an outline without a part | 3, 0, `M`, 0 | the same |
| 4.9 | outline (5, 0, 25, 10) | 1, 2, 50, 2 | 1, 1, 25, 2 |
| 4.10 | position (50, 50), or no watershed at all | 2, 0, `M`, 0 | the same |
| 4.11 | outline (-10, 0, 10, 10), half of it outside all | 1, 1, 50, 0 | the same |

## 5. Employment works in an area (entry 350)

**Input.** *Area*: a list of outlines, without numbers: the tehsil, or its watersheds. *Works*: a list, each a position or `M`.

**Rule.** A work is in the area when it is in at least one of the outlines. One that is in two is there once.

**Answer.** For each work 1 when it is in, 0 when it is not, `M` without a position, in the order of the list; and how many there are of each.

> **CHOICE, the area.** *Code*: the tehsil on Earth Engine, the watersheds in the local version. A watershed that reaches out of the tehsil brings the works outside it ([#315](https://github.com/fplaunchpad/core-stack-backend/issues/315)). Whoever asks gives the outlines. We recommend the watersheds when works are counted for each watershed.
>
> **CHOICE, a work on the side of the area.** *Code*: out on Earth Engine, in for the local version. Here it is in on the west and south side, so that two tehsils beside each other share no work.
>
> **CHOICE, a work that stands twice** in the list is two works. *Code*: the same.

**Examples.** Area (0, 0, 10, 10) and (10, 0, 20, 10). 5.1: works (5, 5), (10, 5), (20, 5), (0, 0), (20, 10), `M`: 1 1 0 1 0 `M`, so 3 in, 2 out, 1 without a place. 5.2: no outline, works (5, 5), `M`: 0 `M`. 5.3: no works: empty, 0 0 0. 5.4: the first outline twice, work (5, 5) twice: 1 1.

## 6. Facilities inside villages (entry 345)

**Input.** *Villages*: a list of lines, each a number and an outline. The number is a whole number from -10^9 to 10^9 or `M`. One below 1, and `M`, is *no number*. Lines with one number are one region, and those without a number are together the land without a number. *Facilities*: a list of lines, each a number from 1 to 10^12, a position or `M`, and a name, a text or `M`.

**Rule.**

1. Of several facility lines with one number the first counts, and the others are left out as *repeats*, whatever they hold.
2. A facility that counts and has no position is *without place*, and is left out.
3. Each other facility gives a pair with each numbered village that it is in. If there is none, and it is in the land without a number, it gives one pair with 0.
4. Its title is its name, or its number when the name is blank.

**Answer.** The pairs in the order of the facilities, for one facility by growing number of the village, each with 1 when the title is the name and 0 when it is the number. The number of facilities with at least one pair; of those in two or more numbered villages; of repeats; and of those without place.

> **CHOICE, a facility on a side** is in the village to its east or north. *Code*: in both, so it is in the list twice.
>
> **CHOICE, villages that overlap** each get the facility. *Code*: the same, and its number of rows is called the number of facilities. The answer here has the number of different ones.
>
> **CHOICE, a name of spaces.** *Code*: is a name.

**Examples.** Villages 11 = (0, 0, 10, 10), 12 = (10, 0, 20, 10), 13 = (15, 0, 20, 10), `M` = (18, 0, 30, 10). Names are `f` unless said.

| | Facilities | Pairs | inside, in two, repeats, no place |
|---|---|---|---|
| 6.1 | 1 at (5, 5), 2 at (10, 5), 3 at (16, 5) | (1, 11) (2, 12) (3, 12) (3, 13) | 3, 1, 0, 0 |
| 6.2 | 1 at (19, 5), 2 at (25, 5), 3 at (30, 5) | (1, 12) (1, 13) (2, 0) | 2, 1, 0, 0 |
| 6.3 | 4 at (5, 5), 4 at (16, 5), 5 at `M` | (4, 11) | 1, 0, 1, 1 |
| 6.4 | 4 at `M`, 4 at (5, 5) | none | 0, 0, 1, 1 |
| 6.5 | 1 at (5, 5) named `_ `, 2 there named `M`, 3 there named `f` | (1, 11), 0; (2, 11), 0; (3, 11), 1 | 3, 0, 0, 0 |

6.6: a second line 11 with (5, 0, 15, 10), facility 1 at (6, 5): (1, 11) once. 6.7: a village with the number 0 is as one with `M`.

## 7. The point that stands for a village (a part of entry 344)

**Input.** One outline. **Rule.** For each of its parts, in order:

1. Let `lo` and `hi` be the smallest and largest latitude of all corners of the part, and `mid` their mean. Let `below` be the largest latitude of a corner that is at most `mid`, and `above` the smallest that is larger than `mid`. If there is none, or no corner, the part has no point. The *level* is the mean of `below` and `above`. No corner lies on it.
2. Take the longitudes at which edges of the part cross the level, sorted from the west, each as often as edges cross there. Their number is even. The first and second bound a *piece*, the third and fourth the next, and so on. Two pieces that meet at one longitude stay two.

The point is the middle of the widest piece of all parts, if its width is above 0. Of equal ones it is that of the earlier part, and in a part the most western.

**Answer.** `x` and `y`, each to the nearest unit, or `M` when no piece has a width above 0.

> **CHOICE, which point.** *Code*: this one. It lies in the village, but in the middle of its land and not of its houses. If the position of the settlement is known, section 8 should get that. The centre of the shape can lie outside it ([#873](https://github.com/fplaunchpad/core-stack-backend/issues/873)).

**Examples**, in hundredths of a degree. 7.1: (0, 0, 10, 10): (5, 5). 7.2: the same with the hole (2, 4, 9, 6): `mid` = 5, `below` 4, `above` 6, level 5, pieces 0 to 2 and 9 to 10: (1, 5). 7.3: with the hole (3, 4, 7, 6): two pieces of 3, the western: (1.5, 5). 7.4: parts (0, 0, 4, 2) and (10, 0, 16, 8): (13, 4). 7.5: the triangle (0, 0), (10, 0), (0, 10): `mid` = 5, `below` 0, `above` 10: (2.5, 5). 7.6: corners (0, 0), (10, 0), (10, 4), (0, 10): level (4 + 10) / 2 = 7, the slanted side is there at 5: (2.5, 7). 7.7: two corners, (0, 0) and (5, 5): both edges cross at one place, `M`. 7.8: (0, 5), (4, 5), (2, 5): `M`. 7.9: no part: `M`. *Pieces that meet*: one part with the rings (0, 0, 5, 10) and (5, 0, 10, 10): (2.5, 5). 7.10: a square with the west side at 0 and the east side at 1 unit, one unit high: (1, 1), as both halves go up.

## 8. The nearest facility of each class (entry 344)

**Input.** *Places*: a list of positions or `M`, one for each village. `K`, the number of classes, 1 to 1,000. *Facilities*: a list of lines, each a class from 1 to `K` and a position or `M`.

**Distance.** On a sphere with the radius `Q` = 6,371,008.8 m. For two positions with longitudes `x1`, `x2` and latitudes `y1`, `y2`, as angles,

`h` = (1 - cos(`y1` - `y2`)) / 2 + cos `y1` · cos `y2` · (1 - cos(`x1` - `x2`)) / 2

and the distance is 2 · `Q` · arcsin √`h`. It is given in whole metres, nearest, from 0 to 20,015,114. In other words, with angles in radians, for `d` below 20,015,114: the rounded distance is at most `d` exactly when `h` < (1 - cos((2`d` + 1) / (2 `Q`))) / 2. So only cosines are needed. A longitude of -180 degrees is that of 180.

**Rule.** For each place and each class, over the facilities of the class that have a position:

- the place is `M`: state 3;
- else there is no such facility: state 2;
- else state 1: the facility with the smallest *rounded* distance, and of equal ones the first in the list. `tie` is 1 when another line of the class has the same rounded distance, also at the same position, else 0.

**Answer.** For each place, for each class from 1 on: the state, the line of the facility (counted from 1, 0 without one), the distance in m (`M` without one), and `tie` (0 without one).

**Exactness.** A cosine is not a fraction, so a program works with bounds. It narrows them until each distance has one whole number. That always ends: a distance is never exactly at a half, as `h` is an algebraic number and the cosine of a fraction other than 0 is not. How narrow the bounds have to be is not known beforehand. So a program may give up on a distance that is less than 10^-15 m from a half, and only there: the state of its class is then 4, with 0, `M`, 0. The four facilities of example 8.7 are 10^-11 to 10^-10 m from a half and have to be answered. Two right programs can differ only in this.

> **CHOICE, the nearest on the ground.** *Code*: picks the facility by the difference in degrees, as if a degree to the east were as long as one to the north, and then gives the distance of this one on the sphere ([#123](https://github.com/fplaunchpad/core-stack-backend/issues/123)).
>
> **CHOICE, all facilities.** *Code*: looks in a box of 0.25 degree around the tehsil, and in one of 2 degrees for the classes that it does not find there. Here the whole list is searched. Whoever makes the list decides how far it reaches.
>
> **CHOICE, a sphere.** *Code*: the same sphere. Against the WGS 84 ellipsoid a distance to the north is 0.54% too long at 8° and 0.23% at 35°, and one to the east 0.12% to 0.22% too short. So of two facilities whose distances differ by less than 0.7% the wrong one can be nearest.
>
> **CHOICE, whole metres.** *Code*: a millionth of a km. Positions of facilities are not known to a metre.

**Examples.** The place is (77, 28) degrees, `K` = 2.

| | Facilities | Answer for class 1; class 2 |
|---|---|---|
| 8.1 | class 1 at (77.105, 28), class 1 at (77, 28.1), class 2 at (77, 28) | 1, 1, 10,309, 0; 1, 3, 0, 0. *Code*: the second, at 11,120 m |
| 8.2 | class 1 at (76.9, 28) and at (77.1, 28) | 1, 1, 9,818, 1; 2, 0, `M`, 0 |
| 8.3 | the same in the other order | 1, 1, 9,818, 1; 2, 0, `M`, 0 |
| 8.4 | class 1 at `M`, class 2 at (77, 27.9) | 2, 0, `M`, 0; 1, 2, 11,120, 0 |
| 8.5 | none | 2, 0, `M`, 0 for both |

8.6: the place `M`: 3, 0, `M`, 0 for both classes, also without a facility. 8.7, *a half*: the place (0, 0), one facility at latitude 4,496,601,818 units: 0 m. One unit more: 1 m. At 13,489,805,455 units 1 m, one more 2 m. 8.8, *equal after rounding*: facilities at latitudes 4,496,601,819 and 4,496,601,900: the first, 1 m, `tie` 1. In the other order the first again. 8.9: (180, 0) and (-180, 0): 0 m. (0, 0) and (180, 0): 20,015,114 m. (0, 60) and (180, 60): 6,671,705 m, over the pole.

## 9. The distance of a group of services (entry 344)

**Input.** For one village the distance of each class 1 to `K`, a whole number of metres from 0 to 20,015,114 or `M`. `K` is from 1 to 1,000. A list of groups, each a list of different classes, `take` = `far` or `near`, and `gaps` = `strict` or `skip`.

**Rule.** For each group, `n` is the number of its classes and `k` that of the known distances among them. If `k` = 0, or `gaps` = `strict` and `k` < `n`, the distance is `M` and the class 0. Otherwise it is the largest known one with `far` and the smallest with `near`, and the class is the first in the list of the group that has it.

**Answer.** For each group distance, class, `k`, `n`.

> **CHOICE, `take`.** *Code*: `far` for primary, upper primary and secondary schools, for sub-centre and primary health centre, and for the four bank services: all of them are needed. `near` for the others. "Direct" in the code is `near` with one class.
>
> **CHOICE, `gaps`.** *Code*: `skip` for all but the first three kinds of school. When one of these is missing, no distance is shown, as with `strict`, and it counts as 999 km for the class (`dpr/gen_village_report.py:988-1022`). We recommend `strict` with `far`, as a service that was not found is not a near one ([#885](https://github.com/fplaunchpad/core-stack-backend/issues/885)), and `skip` with `near`.

**Examples.** Distances of the classes 1 to 4: 3000, `M`, 1000, 3000 m.

| | Group | `far` | `near` |
|---|---|---|---|
| 9.1 | 3, 1, 4 | 3000, 1, 3, 3 | 1000, 3, 3, 3 |
| 9.2 | 4, 3, 1 | 3000, 4, 3, 3 | 1000, 3, 3, 3 |
| 9.3 | 1, 2 `skip`; `strict` | 3000, 1, 1, 2; `M`, 0, 1, 2 | the same two |
| 9.4 | 2, both `gaps` | `M`, 0, 0, 1 | the same |
| 9.5 | an empty group, both `gaps` | `M`, 0, 0, 0 | the same |

## 10. What is refused

A question is refused as a whole, with the first reason that holds, and gives no figures. Each of the sections 3 to 9 is one question, and all its inputs are looked at, also those that have no effect on the answer: `least` with `touch`, a repeated facility, a tehsil that is not asked for. The inputs of other sections are not looked at.

1. *Argument*: `meet`, `pick`, `take` or `gaps` not one of the words named; `least` not from 0 to 1,000,000; a text that is asked for and is blank; `K` not from 1 to 1,000.
2. *Size*: a list of tehsils, watersheds, villages, features, works, places or facilities, or of the outlines of an area, with more than 10,000,000 lines; the number of parts, that of rings and that of corners, over all outlines of the question, added up to more than 100,000,000 (a rectangle counts 6); a text with more than 1,000 characters before cleaning, also an asked one; more than 1,000 groups; in section 9 not `K` distances, or a class twice in a group.
3. *Range*: a position out of range; a number of a watershed, village or facility, or a class of a facility or in a group, out of its range; a distance out of its range.

Not refused: an empty list, a number that stands in several lines, a feature far from all watersheds, an outline without area. A value that is not whole, or `M` where it is not named, is no input, and nothing is said about it.

**Examples.** `least` = 1,000,001 and a corner at 60.001°: *Argument*. An asked text of 1,001 spaces: *Argument*, as it is blank. One of 1,001 letters: *Size*. A watershed with the number 0: *Range*; a village with it: taken, without a number. In section 9, `K` = 2 with three distances, one of them -1: *Size*. `K` = 2, a group 3: *Range*; a group 3, 3: *Size*. A position at exactly 60 or -180 degrees is taken, one unit beyond is *Range*. A repeated facility with a position beyond is *Range* too.

## 11. What a reader of the figures has to look at

1. **A watershed is in every tehsil that it meets, whole.** A sum over the watersheds of a tehsil is not that of the tehsil: 39 of the 114 watersheds of Chintamani have at most half their area in its villages. A sum over all tehsils of a district counts such land more than once. The share is given so that somebody can weight with it.
2. **The nearest facility is as the crow flies.** A river without a bridge or a ridge between makes a hospital at 3 km a way of 30.
3. **The distance starts at the middle of the land**, not at the houses. In a village of 5 km across with the school among the houses at its edge, the school is given as 2.5 km away. A village of forest and one street can look far from its own school. The same facility and settlement then get another distance when the village border is redrawn.
4. **A far facility can say that the list is empty near by.** When a district did not send its clinics, its villages get the clinics of the next district, with state 1 and a plausible distance. A distance much above that of the neighbours is a question about the list.
5. **`near` hides the kind.** A group of higher education at 2 km can be a higher secondary school, with the college at 60 km. The class tells.
6. **The longest of the needed services is not a way.** Three services at 10 km in three directions give 10 km, and so do three in one building.
7. **`skip` with `far` makes a village with less data look better served.** With `strict` it is missing.
8. **A mine of one point** has no size. It is given to one watershed, though its pit and its waste can lie in the next one. `others` is then 0. Sites that were entered at the office of the owner lie in the watershed of the office.
9. **Works have the place of a photo.** One that was taken at the office of the panchayat counts in the watershed of the office, not of the pond. Works without a place are in no count: the third number says how many.
10. **Village shapes can overlap**, or one can be there twice. Numbers of facilities by village then add up to more than there are.
11. **A name that is spelled another way is not found**, and the answer is 0 lines and not a neighbour. `Kota North` and `Kota (North)` are two names here.
12. **"Out" can be a fault of the list.** The published works of Chintamani are those of all six blocks of the district: 60,968 of 84,891 are outside its watersheds, half of them more than 16 km away ([#1026](https://github.com/fplaunchpad/core-stack-backend/issues/1026)). Most are not badly placed: 128 of the 84,891 lie outside the district, one of them by 139 km. Look at the block of the works first. "In" is not "in the tehsil" either: 5,903 of the 23,923 works in the watersheds are in none of its villages.
13. **A town with many records has many equal lines.** The town of Chintamani is there 32 times with one outline, so sections 7 and 8 give the same point and the same distances 32 times. A mean over lines counts it 32 times. One of the lines is the whole town with 76,068 people, and the other 31 are its parts and add up to the same, so a sum counts the town twice ([#603](https://github.com/fplaunchpad/core-stack-backend/issues/603)).
14. **The point of a village can lie near its border.** It is inside, but in Mutamakalahalli only 106 m from the edge, where another point is 1,011 m from it. In Siddepalli it is 53 m, but that village has only 7 ha. It says where the land is widest at one latitude, not where the middle is.
