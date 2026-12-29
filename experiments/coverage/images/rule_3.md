# Means and counts over the pixels of an area, image by image: the rule in words

For 6 calculations of CoRE Stack at revision `800ff992`: entries 3, 148, 149, 155, 230 and 231. Draft of 29 December 2026. Each takes the pixels of an area, often of one kind only, such as crops, and gives their mean or their number. How the value of a pixel comes from many images is in [rule_1.md](rule_1.md) and [rule_2.md](rule_2.md). This file is complete without them.

A line with **CHOICE** is a decision that the team should confirm. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does. [faults_3.md](faults_3.md) says what Earth Engine does, with a run for each fact, and what looks wrong. It is not needed to follow the rule. The definitions come from the code, which names no source.

## 0. What is proved already

A mean over the pixels of one image is no new question. Two finished programs answer it, and [calls.py](runs/3/calls.py) runs both on real pixels.

| Entry | Finished program and call | What is missing |
|---|---|---|
| 3, evapotranspiration of a watershed | [native/overlaps](../../../native/overlaps/README.md), `mean 0 1 steps`: the watersheds as shapes, and the image as a map with -1 for each negative value | nothing. It needs no new rule |
| 148 and 230, greenness of a zone or a site | [native/sites](../../../native/sites/README.md), question `1 0 0 n` once for each image: values in millionths, weights from the outline | why there is no answer, `least`, and all images in one question |
| 155, greenness of crops, trees and shrubs | the same, with `M` as the value of each pixel of another class | the same, and the step that picks the class. "Known share" there mixes pixels of another class with pixels without a value |
| 149, moisture in rings | the same, with `M` outside the ring | which pixels are in a ring, lower than the point, and crops. [native/zones](../../../native/zones/README.md) says for one circle whether a point is in it |
| 231, area of each class in a site | [native/class_areas](../../../native/class_areas/README.md), table `337 N` with one range for each class, for pixels with their centre in the site by [native/outline](../../../native/outline/README.md) and their area by [native/ground](../../../native/ground/README.md) | the parts of pixels that the outline cuts. The class of a year for Dynamic World is section 4 of [rule_1.md](rule_1.md) |

[native/drought_layers](../../../native/drought_layers/README.md), question 3, has a mean by group too, but gives no count. [native/village_records](../../../native/village_records/README.md) has one without weights.

So two questions are left: the figures of groups of pixels over many images (section 2), and which pixels are in which ring (section 3).

## 1. Numbers

- Every input is a whole number, a word or `M`. Sums, products and quotients are exact. Rounding happens once, when an answer is given out.
- **Nearest** is the largest whole number that is at most v + 1/2. So a half goes up: 2.5 gives 3 and -2.5 gives -2.
- **Missing** is written `M`. It is a sign and no number, and no number may stand for it: 0, -1, -9999 and -10^12 are all values that an input or an answer can have.
- **Class** is a whole number from 0 to 255. 0 is a class like the others.
- **A list of classes** has 1 to 256 entries, each counted as it is given. A class that is there twice means the same as once, so 257 entries are refused also when one is there twice. A group that is there twice gets its answer twice. With no image a group has an empty list of answers.
- **Refusals.** A question that is refused gets one name and nothing else: the first that holds, in the order of its section. A range holds for all of the input, also for a part that has no effect on the answer.
- **What is no question.** An image with more or fewer entries than there are pixels, or a word that is no choice of an argument: nothing is said about these.

## 2. Figures of groups of pixels

**Input.**

- `n` pixels, 0 to 10,000,000. Each has a *weight* from 1 to 10^12 and a class, which can be missing. A pixel that shares nothing with the area is not in the list.
- `G` groups, 1 to 300. A group is the word `all` or a list of classes. Groups may have classes in common.
- `T` images, 0 to 1,000, with `n` · `T` at most 1,000,000,000. Each has for every pixel a value from -10^13 to 10^13, or `M`.
- `lo` and `hi`, from -10^13 to 10^13, with `lo` ≤ `hi`.
- `least`, from 0 to 1,000,000, in millionths.
- The scale: `a` from 1 to 10^9 and `b` from 1 to 10^12.

**Rule.**

1. *Values.* A value below `lo` or above `hi` is taken as missing from here on.
2. *The area.* W is the sum of the weights of all pixels, and `open` that of the pixels whose class is missing.
3. *Members.* All pixels are members of the group `all`, also those without a class. The members of another group are the pixels whose class is there and in its list. For each group let m be their number and S the sum of their weights.
4. *Known.* For a group and an image, k is the number of members with a value in this image, and K the sum of their weights.
5. *Reason*, for a group and an image, the first of these that holds:
   - 1: there is no pixel, `n` = 0;
   - 2: the group has no member, m = 0;
   - 3: no member has a value, k = 0;
   - 4: too little is known, K · 1,000,000 < `least` · S;
   - 0: none of these.
6. *Mean.* With reason 0 it is nearest(Q · `a` / (K · `b`)), where Q is the sum of weight times value over the known members. With any other reason it is `M`.

**Answer.**

- For the area: n, W and `open`.
- For each group, in the order of the input: m, S and its *share*, nearest(1,000,000 · S / W), which is `M` when n = 0.
- For each group and each image, in the order of the input: the mean, the reason, k, K and the *known share*, nearest(1,000,000 · K / S), which is `M` when m = 0. k, K and the known share are given for every reason.

With no image there are only the first two. The order of the pixels has no effect on any answer.

**Refused:** 1. *Size*: `n`, `G`, `T` or `n` · `T` outside its range, or a list of classes with no entry or more than 256. 2. *Weight*. 3. *Class*: that of a pixel or one in a list. 4. *Limits*: `lo` or `hi` outside its range, or `lo` above `hi`. 5. *Value*: a value outside -10^13 to 10^13. One that is only outside `lo` to `hi` is no reason to refuse. 6. *Least*. 7. *Scale*.

> **CHOICE, the weight.** Two are plausible, and the weights are an input:
> - `parts`: each pixel that shares area with the outline, with the shared area in cm², nearest. One that gets 0 is left out of the list. *Code*: this for means and for the areas of 231, as Earth Engine does it, with parts in steps of 1/255.
> - `centres`: each pixel with its centre inside, with its whole area or with 1.
>
> We recommend `parts`. For 5,765 pixels of 30 m the two means differed by 0.0001 for trees, and by 0.0006 for shrubs. For evapotranspiration in 59 made-up areas of 2 to 10 pixels they differed by up to 1.4%, and an area can lie between all centres and get nothing. What must not be done is to mix the two: a sum of `parts` over a number of `centres` was wrong by up to 144% in these areas ([#276](https://github.com/fplaunchpad/core-stack-backend/issues/276)).
>
> **CHOICE, the grid.** All images and the classes have to be on one grid, and this rule does not make it. If the class map is finer, we recommend its grid: each fine pixel then takes the value of the image at its centre. *Code*: for 155 the grid of 30 m in degrees, where each pixel shows one class of a reduced copy of the class map. In a square of 2 km that was another class than the one in the middle for 9.7% of the pixels.
>
> **CHOICE, `least`.** *Code*: 0, so one known pixel speaks for the whole group. We recommend 500,000.
>
> **CHOICE, no answer.** *Code*: -9999 in 230 and in the standard series of 148, no entry for the date in its fast series, nothing in 155, -1 in 149, and 0 or a negative number in 3. Here it is `M` with a reason in all.
>
> **CHOICE, an area is given in the unit of the weights.** *Code*: rounds the area of each class to 0.001 ha, so the classes need not add up to the site. Here they do: when every class is in exactly one group, the S of these groups and `open` add up to W.

## 3. Rings around a point

This gives each pixel a code. Section 2 takes the codes as classes, and ring k is then the group with the list k.

**Input.**

- The point: `px` and `py` in 10^-9 degrees, and its height `h` in cm, which can be missing.
- `kx` and `ky`: the length of a degree to the east and to the north at the latitude of the point, in mm, each from 1 to 112,000,000. [native/zones](../../../native/zones/README.md) gives them.
- `inner` from 0 to 10,000,000 mm, `step` from 1 to 10,000,000 mm, and the number of rings `R` from 1 to 255.
- `wanted`: a list of classes.
- `n` pixels, 0 to 10,000,000. Each has the position of its centre x and y in 10^-9 degrees, a class that can be missing, and a height in cm that can be missing.

Longitudes are from -180 · 10^9 to 180 · 10^9 and latitudes from -60 · 10^9 to 60 · 10^9. Heights are from -100,000 to 1,000,000.

**Rule**, for each pixel:

1. *Distance.* D = ((x - `px`) · `kx`)² + ((y - `py`) · `ky`)². A length of r mm is reached when D = (r · 10^9)².
2. *Ring.* The pixel is in ring k, from 1 to R, when D ≤ ((`inner` + k · `step`) · 10^9)² and D > ((`inner` + (k - 1) · `step`) · 10^9)². So the outer circle belongs to a ring and the inner one does not. The one exception: with `inner` = 0 a pixel with D = 0 is in ring 1.
3. *Code*, the first of these that holds:
   - 0, when it is in no ring;
   - 0, when its class is there and not in `wanted`;
   - 0, when both heights are there and its own is not below `h`;
   - `M`, when its class, its height or `h` is missing;
   - k, the number of its ring.

**Answer.** The code of each pixel, in the order of the input. 0 means surely not in a ring that is asked for, and `M` that it cannot be said. These pixels are then in `open` of section 2.

**Refused:** 1. *Size*: `n` or `R` outside its range, or `wanted` with no entry or more than 256. 2. *Point*: `px` or `py`. 3. *Degree*: `kx` or `ky`. 4. *Ring*: `inner` or `step`. 5. *Position*: x or y. 6. *Class*: that of a pixel or one in `wanted`. 7. *Height*: `h` or that of a pixel.

A ring over the 180th meridian is not handled: the pixels on the other side are far away by step 1.

> **CHOICE, the first ring.** *Code*: `inner` = 50 m and `step` = 50 m, with 29 rings up to 1,500 m. The first 50 m are in no ring. We take this as intended, as the point lies in the water.
>
> **CHOICE, the point.** *Code*: the centre of the water body, or in an older path its farthest corner. For a wide body the first rings lie in the water, and a water pixel is no crop, so they are empty.
>
> **CHOICE, lower than the point.** *Code*: a height strictly below that of the pixel with the point. This is not "downstream": a lower field on the other side of a ridge counts.
>
> **CHOICE, centres.** *Code*: the parts of pixels that lie in the ring. A circle cuts pixels in parts that are no fractions, so here a pixel is in the ring of its centre. At one water body this moved the mean of a ring by up to 0.025, in a ring with two pixels.

## 3b. Two questions in one

Nothing has to carry a figure from one question to the next. Both use the rules above unchanged.

**A series with class maps**, for 155 and 231. *Input.* That of section 2, but `C` class maps in the place of the one list of classes, each with a class for each pixel, which can be missing. `C` is from 1 to 1,000, and `n` · `C` at most 10^9. Each image names one of the maps by its number, from 1 to `C`. Two whole numbers `a'`, from 1 to 10^9, and `b'`, from 1 to 10^12.

*Rule.* The figures of an image are those of section 2 with the classes of the map that it names. `n` and `W` are the same for all maps. `open`, and `m`, S and the share of a group, are worked out for each map, also for one that no image names. S' = nearest(S · `a'` / `b'`), from the exact sum. It is rounded for each group by itself, so the S' need not add up: weights 1 and 1 in two groups give 1 and 1 with `b'` = 2, and 1 for both together. To add areas, add S and then change the unit.

*Answer.* `n`, `W`. For each map `open`, and for each group `m`, S, share and S'. For each image and each group the five numbers of section 2.

*Refused.* As in section 2, where *Size* is also `C` or `n` · `C` outside its range, and *Class* that of a pixel in any map, or one in a list. After *Scale*: 8. *Map*: a number that is not from 1 to `C`. 9. *Unit*: `a'` or `b'`. A map with more or fewer classes than pixels, or an image that names no map, is no question.

*Example.* Weights 60,000 and 40,000, all pixels in class 1 on map 1, and in classes 1 and 2 on map 2. One group with class 1, no image, `a'` = 1, `b'` = 100,000. S is 100,000 on map 1 and 60,000 on map 2, and S' is 1 on both: a half and more goes up.

**Groups of rings**, for 149. *Input.* That of section 3, and that of section 2 without the classes, for the same pixels in the same order.

*Rule.* The codes of section 3 are the classes of section 2. A code `M` is a missing class.

*Answer.* That of section 2.

*Refused.* First as in section 3, then as in section 2. `n` is given twice and has to be the same number: else it is no question.

## 4. The 6 calculations

| No. | Area | Groups | Limits | Images | Unit, and what the code does with it |
|---|---|---|---|---|---|
| 3 | watershed, `parts` | `all` | `lo` = 0, `hi` = 10^13 | one for a year of 364 days or for 14 days, made elsewhere | kg/m² per second in units of 10^-12. `a` = 864, `b` = 10,000,000 give thousandths of a mm. The stored image holds the sum over the period, so this is mm for the period and not a day |
| 148 | circle around a water body, `parts` | `all` | -1,000,000 and 1,000,000 | every 16 days from 1 July | NDVI in millionths. `a` = `b` = 1 |
| 149 | circle of 1,500 m, `centres` | the lists 1, 2, ..., 29 on the codes of section 3; `wanted` 8 to 11 | the same | one: NDMI of the mean of a year | NDMI in millionths |
| 155 | watershed, `parts` | crops 8 to 11; trees 6 and 13; shrubs 12 | the same | every 14 days | NDVI in millionths. The images are asked in windows of 364 days, the first from 1 July 2017, and each window has one class map: that of the year from July of the calendar year in which the window begins. The second window begins on 30 June 2018 and has the map of 2018 to 2019. The caller names the map |
| 230 | plantation site, `parts` | `all` | the same | every 16 days from 1 July | NDVI in millionths |
| 231 | plantation site, `parts` in cm² | one list for each class | any | none | S in cm². 100,000 cm² are 0.001 ha |

An `M` that comes out of another rule, whatever its reason, is a missing value here. The images of 148, 155 and 230 are made by sections 2 and 3 of [rule_1.md](rule_1.md) and by [rule_2.md](rule_2.md). The value of 149 is the *difference* of section 6 there, of the bands 5 and 6 of Landsat 8.

> **CHOICE, 148: the water in the zone.** *Code*: the zone is the whole circle with the water in it. The rule can leave it out: a list of all classes but 2, 3 and 4 in place of `all`. We recommend both groups side by side.
>
> **CHOICE, 148, 155 and 230: a value beyond -1 or 1.** Two are plausible:
>
> - `dropped`, as in the table: the value is missing here. It lowers k, K and the known share of its group.
> - `kept`: it goes into the mean like any other. For this `lo` = -10^13 and `hi` = 10^13. *Code*: this. No step of the three series compares an NDVI with a limit.
>
> An NDVI made from two reflectances that are not negative lies from -1 to 1. A gap is filled with offset + scale · (NDVI of MODIS), from a line fitted for each pixel, and nothing in the code holds that between -1 and 1. We recommend `dropped`, as such a number is no NDVI. It comes late: a date that was filled between two others, one of them beyond the limits, can itself lie within them, and stays. How often this happens was not measured.
>
> The limits do nothing for 149. Its value is the *difference* of two means of bands, which is missing when one of them is below 0, and else lies from -1 to 1.
>
> **CHOICE, 3: a value of exactly 0** counts. *Code*: the same. It leaves out only negative values, which stand for land without data.
>
> **CHOICE, 149: the count.** *Code*: leaves pixels with an NDMI of exactly 0 out of the count, but not out of the mean. Here k counts all known ones.

## 5. Examples

Each was worked out by hand from the words and then by a program ([examples.py](runs/3/examples.py)). `lo` = -10^13, `hi` = 10^13, `least` = 0 and `a` = `b` = 1 unless said. An answer of a group and an image is written: mean, reason (k, K, known share).

**Groups.** Six pixels:

| Pixel | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| Weight | 4 | 4 | 2 | 1 | 4 | 5 |
| Class | 8 | 10 | 6 | 8 | `M` | 12 |
| Image A | 10 | 20 | 30 | `M` | 40 | `M` |
| Image B | -3 | `M` | 0 | 7 | 5 | `M` |

1. *The area*: n = 6, W = 20, `open` = 4.
2. *Members*. The list 8, 9, 10, 11: m = 3, S = 9, share 450,000. 6, 13: 1, 2, 100,000. 12: 1, 5, 250,000. `all`: 6, 20, 1,000,000. 7: 0, 0, 0.
3. *Crops*, image A: (40 + 80) / 8 = 15, reason 0 (2, 8, 888,889). B: (-12 + 7) / 5 = -1, reason 0 (2, 5, 555,556).
4. *Trees*, B: 0, reason 0 (1, 2, 1,000,000). *Shrubs*, A: `M`, reason 3 (0, 0, 0). *Class 7*, A: `M`, reason 2 (0, 0, `M`).
5. `all`, A: (40 + 80 + 60 + 160) / 14 = 24.29, so 24, reason 0 (4, 14, 700,000). With `a` = 100: 2,429.
6. *Limits.* B with `lo` = 0, crops: 7, reason 0 (1, 1, 111,111). With `lo` = -3: as in 3. `all` with `lo` = 0: (0 + 7 + 20) / 7 = 3.86, so 4 (3, 7, 350,000). The 0 counts.
7. *Least.* Crops, A, K / S = 8/9: with 888,888 it is 15, reason 0. With 888,889 it is `M`, reason 4 (2, 8, 888,889), because 8,000,000 < 8,000,001. So the known share that is given out can be equal to `least`.
8. *Least met exactly.* Weights 1 and 1, one value 5, one `M`: with 500,000 it is 5, reason 0. With 500,001 `M`, reason 4 (1, 1, 500,000).
9. *Least 0 and nothing known*: reason 3, not 4. *Least 1,000,000* and all known: reason 0.
10. *Halves*, weights 1: 1 and 2 give 2. -1 and -2 give -1. Weights 3 and 1 with 0 and 2: 1. Weights 1 and 3 with 0 and -2: -1.5 gives -1.
11. *No pixel*: n = 0, W = 0, `open` = 0. Each group: 0, 0, `M`. Each image: `M`, reason 1 (0, 0, `M`), also for a group that no pixel could be in.
12. *No image*: the area and the groups alone.
13. *A class twice* in a list, 8, 8: the same as 8. *Two groups with one class*, 8 and 8, 10: pixel 1 is in both, and the shares are 250,000 and 450,000.
14. *Two pixels without a class*, values 1 and 3: `all` gives 2, reason 0. The list 0: reason 2, and `open` is W.
15. *Share.* Weights 1 and 2, the first of the class 5: 333,333. Weights 1 and 1,999,999: 0.5 millionths, given as 1. Weights 1 and 2,000,000: given as 0, though m = 1.
16. *Evapotranspiration.* A pixel of weight 3 with 5,000,000 and one of weight 1 with -3,000,000, `lo` = 0, `a` = 864, `b` = 10,000,000: 432, which is 0.432 mm, reason 0 (1, 3, 750,000). Both negative: `M`, reason 3.
17. *Refused.* `T` = 1,001 and a weight 0: *Size*. `n` = 2,000,000 and `T` = 501: *Size*. A list without an entry: *Size*. Weight 0 and class 256: *Weight*. `lo` = 5 and `hi` = 4, and a value of 10^13 + 1: *Limits*. That value alone: *Value*, also for a pixel that is in no group. The value 10^13: accepted. `least` = 1,000,001 and `b` = 0: *Least*.

**Rings.** `px` = `py` = 0, `kx` = `ky` = 100,000,000, so 1 mm is 10 of the units of 10^-9 degrees. `inner` = `step` = 50,000 mm, `R` = 3, `h` = 1,000, `wanted` 8 to 11. A pixel is (x, y, class, height).

18. (1,000,000, 0, 8, 999): 100,000 mm, ring 1. (1,000,001, 0, 8, 999): ring 2. (500,000, 0, 8, 999): 50,000 mm, in no ring, 0. (500,001, 0, 8, 999): 1.
19. (600,000, 800,000, 8, 999): 100,000 mm, 1. (-600,000, -800,001, 8, 999): 2. (2,000,000, 0, 8, 999): 3. (2,000,001, 0, 8, 999): 0.
20. *Height.* (1,000,000, 0, 8, 1,000): 0. With 1,001: 0. With `M`: `M`.
21. *Class.* (1,000,000, 0, 6, 999): 0. (1,000,000, 0, 6, `M`): 0, as trees are not wanted at any height. (1,000,000, 0, `M`, 1,000): 0, as it is not lower. (1,000,000, 0, `M`, 999): `M`. (0, 0, `M`, `M`): 0, as it is in no ring.
22. *`h` missing*: (1,000,000, 0, 8, 999): `M`. (1,000,000, 0, 6, 999): 0.
23. *The point itself*, (0, 0, 8, 999), with `inner` = 0: 1. With `inner` = 1: 0.
24. *Together.* The codes 1, 1, 0, `M` and 3 with weights 1, values 100, 300, 5, 7 and `M`, and the groups 1, 2 and 3: 200, reason 0 (2, 2, 1,000,000); `M`, reason 2 (0, 0, `M`); `M`, reason 3 (0, 0, 0). `open` = 1.
25. *Refused.* `R` = 256: *Size*. `ky` = 0 and `step` = 0: *Degree*. y = 60 · 10^9 + 1 and class 256: *Position*. `h` = 1,000,001: *Height*.

## 6. What a reader of the figures has to look at

A mean does not say how many pixels stand behind it, nor how much of the area. The rule gives both. These six calculations do not keep them, but for the pixel count of 149.

| Figure | What it hides | What should stand beside it |
|---|---|---|
| 155, greenness of shrubs, trees, crops | how little land it can be. Of 912 pairs of watershed and year in Chintamani 56 have shrubs on less than 1% of the watershed, at the lowest 83 pixels of 10 m. Trees are never below 11% and crops never below 18% | the share of the group |
| 155, change from year to year | each July the pixels change with the class map. The largest shrub area of a watershed in eight years is 4.1 times its smallest (median of 114), at most 23 times. For trees it is 1.6 and 2.3. One and the same image, of January 2023, gives trees 0.478 with the class map of its own year and 0.444 with that of 2025. That is one watershed, with the class maps of version 3, and the widest gap; two neighbouring years differ by at most 0.023 there. So trees can seem greener or browner though no leaf has changed | the share of the group for each year |
| 148, greenness of a zone | the water in it. In 2,676 zones of Chintamani water is 1.8% of the land (median), more than 10% in 313 zones, and 58% at most. At one body with 1.2% the mean was 0.414 with the water and 0.417 without. Fields are 56% of a zone (median), and 0% in some | the shares of water and of crops |
| 149, moisture in rings | at one water body the ring at 100 m had one pixel, those at 150 and 200 m none, and that at 1,500 m 122 as the code counts, or 119 by the centres of this rule. The curve starts with single fields. A pixel without a height is in no ring and counts in `open` only, so a ring can have a known share of 100% while pixels near it are undecided | k of each ring, and `open` |
| 3, evapotranspiration | a watershed of 250 to 1,000 ha has the area of 2 to 10 pixels, and each is an average over about 1 km² of crops, trees and villages. `n` counts each pixel that the outline touches, 5 to 21 for 60 made-up outlines, so it says too much. It cannot say what one small watershed does | n and the known share |
| 230, a plantation site | the code takes pixels of 10 m, but Landsat sees 30 m. A site of 1 ha is about 11 of those. A square of 100 m touches 16 to 25 and holds 2 to 9 whole, a strip of 50 by 200 m can hold none, so most are cut by the edge and hold some of the neighbour's land | n, and the number of 30 m pixels that lie wholly inside, which this program does not give |
| 231, areas of classes | in degrees a pixel of "10 m" has 97 m² at 13.4° north and 85 m² at 31° | `open` and the area of the site |

[real_148.py](runs/3/real_148.py) prints the counts of zones, watersheds and years, [real_155.py](runs/3/real_155.py) the means of one watershed, [facts_9.py](runs/3/facts_9.py) those around one water body, and [facts_7.py](runs/3/facts_7.py) those of 60 made-up shapes in the real image.

1. *A mean of a group is not a mean of the area.* The greenness of crops says nothing of how much land is cropped. When the poorest fields drop out of the class, the mean goes up.
2. *Pixels are not independent.* 300 pixels of one image are not 300 observations. Neighbours look alike, and haze lies over all of them.
3. *A value need not be from this date.* It can be filled from other dates or from MODIS, with pixels of 250 m. The known share is then 100% and hides it. The count of images at a pixel, from [rule_1.md](rule_1.md), says more.
4. *A coarse image on a fine grid.* An image of 30 m on a grid of 10 m gives about 9 pixels for each that was seen. `n` and k are then about 9 times too large as a count of observations.
5. *Overlapping areas.* Zones of two water bodies can share fields. Each mean is right by itself, and the two must not be added or averaged.
