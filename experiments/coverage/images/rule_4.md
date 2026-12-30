# Labels by votes, by steps and by the nearest centre: the rule in words

For 8 calculations of CoRE Stack at revision `800ff992`: entries 87 to 93 and 171. Draft of 29 December 2026. Each gives one pixel a label for one year from a few figures. How a figure comes from many images is in [rule_1.md](rule_1.md), and section 6 says which figure is meant. The rest is complete without that file.

A line with **CHOICE** is a decision that the team should confirm. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does. [faults_4.md](faults_4.md) says what Earth Engine does, with a run for each fact, and what looks wrong. It is not needed to follow the rule. The definitions come from the code, which names no source for its limits.

## 0. What is proved already

| Entry | Finished program and call | What is missing |
|---|---|---|
| 90, single kharif crop to shrubs | [native/land_cover_years](../../../native/land_cover_years/README.md), `run lines`, line `1 built water bare plant crop usual`, where `usual` is the class of Dynamic World. For a label from 8 to 11: `1 0 0 0 5 label usual` | nothing for a finished label. It gives 0 where the label is missing. [calls.py](runs/4/calls.py) asks it all 110 pairs: the answers are those of section 4 |
| 87, 88, 89, 91, 92 | none. The same program takes their labels as `plant`, `built`, `bare` and `water` | how these labels are made |
| 93 | [native/terrain](../../../native/terrain/README.md) has a nearest centre, but only for 5 or 7 shares from 0 to 10,000. [native/library](../../../native/library/README.md), `best`, is a block: the place of the smallest number, the first at a tie | distances of longer series with negative values, missing dates, several centres of one class |
| 171 | none. [native/hazards](../../../native/hazards/README.md) takes the vote of each year as its list `tree`, and does the correction over the years (172, 173). [native/trees](../../../native/trees/README.md) has other votes | the vote |

`native/grids` and `native/forest_maps` have no such rule. The most frequent class of a list of images is section 4 of [rule_1.md](rule_1.md). So 90 needs no new proof. It stands in section 6 because it costs one line.

Three general questions are left: votes (sections 2 and 3), steps (section 4) and the nearest centre (section 5). Sections 7 and 8 put votes and steps together for water and for trees.

## 1. Numbers

- Every input is a whole number, a word or `M`. Nothing is rounded: all answers are exact.
- **Missing** is written `M`. It is a sign and no number, and no number may stand for it. A difference in section 4 can be any whole number from -2 · 10^12 to 2 · 10^12.
- A **label** and a **class** are whole numbers from 0 to 255. 0 is one like the others.
- A **vote** is 1 for yes, 0 for no, or `M`.
- **Figure**: a whole number from -10^12 to 10^12, or `M`.
- Places in a list are counted from 1.
- **Refusals.** A question that is refused gets one name and nothing else: the first that holds, in the order of its section. A range holds for all of the input, also for a part that has no effect on the answer.
- **What is no question.** A word that is no choice of an argument, or a list with another length than a section says without a refusal for it: nothing is said about these.

## 2. A vote from a figure

**Input.** A figure v, and 1 to 20 *ranges*, each a pair `from` and `to` of whole numbers from -10^12 to 10^12 with `from` ≤ `to`. Ranges can overlap.

**Answer.** `M` if v is `M`. Else 1 if `from` ≤ v ≤ `to` for at least one range, and else 0.

**Refused:** 1. *Size*, the number of ranges. 2. *Range*. 3. *Value*, v outside its range.

## 3. Votes counted

**Input.** n votes, 0 to 100. A list `needs` of n whole numbers from 1 to 100: `needs`(c) is how many must say yes when c votes count. It may be larger than c, and the answer is then no. `gap` says what a missing vote does:

- `no`: it counts, as a no;
- `skip`: it does not count;
- `sure`: it counts, and there is only an answer when it could not change it;
- `all`: there is only an answer when no vote is missing.

**Rule.**

1. *Yes*, *no* and *missing* are the numbers of the votes 1, 0 and `M`.
2. c is *yes* + *no* with `skip`, and n with the other three.
3. If c = 0, the answer is `M` with reason 1 when n = 0 and reason 2 when n > 0. *Need* is then `M`, and the rest is not looked at.
4. *Need* is `needs`(c).
5. With `all`, if *missing* > 0: `M`, reason 3.
6. With `sure`, if *yes* < *need* ≤ *yes* + *missing*: `M`, reason 4.
7. Otherwise 1 if *yes* ≥ *need*, and else 0, with reason 0.

**Answer.** The answer, the reason, *yes*, *no*, *missing* and *need*.

**Refused:** 1. *Size*: n outside its range, or `needs` of another length. 2. *Need*. 3. *Vote*: one that is not 0, 1 or `M`.

## 4. A label by steps

A step can change the label. The steps are done in the order of the list, and each sees the label as the steps before it left it.

**Input.**

- `start`: a label, or `M`.
- Figures, 0 to 100.
- Steps, 0 to 100. Each has
  - `among`: 1 to 256 labels, each counted as it is given, so 257 are refused also when one is there twice. One that is there twice means the same as once;
  - `figure`: the place of a figure in the list;
  - `test`: `below` (figure < limit), `most` (≤), `above` (>), `least` (≥) or `equal` (=);
  - `limit`: a whole number from -10^12 to 10^12;
  - `to`: a label;
  - `gap`: `stay` or `drop`.

**Rule.** The label is `start` at first. For each step the *state* is the first of these that holds:

- 5: the label is `M`. It stays so.
- 0, *not asked*: the label is not in `among`. It stays.
- 3 or 4: the figure is `M`. With `stay` the state is 3 and the label stays. With `drop` the state is 4 and the label becomes `M`.
- 2, *acted*: the test holds. The label becomes `to`, also when it is that label already.
- 1, *asked*: the test does not hold. The label stays.

With state 1 or 2 the *distance* of the step is figure - `limit`. With any other state it is `M`.

**Answer.** The label, the number of the last step with state 2 or 4, or 0 if there is none, and for each step its state and its distance.

**Refused:** 1. *Size*: more than 100 figures or steps. 2. *Label*: `start`. 3. *Figure*. 4. *Step*: `among` without a label or with more than 256, a label in `among` or `to` outside its range, `figure` not from 1 to the number of figures, or `limit` outside its range.

## 5. The nearest centre

**Input.**

- A *series* of n numbers, one for each date, n from 1 to 1,000. Each is from -1,000,000 to 1,000,000, or `M`.
- *Centres*, 0 to 1,000. Each has a class and n numbers of the same range, or `M`.
- `leave`: 0 to 256 classes, each counted as it is given. Centres of these classes are left out.
- `least`, from 1 to n: how many dates have to be known.

**Rule.**

1. The dates *in use* are those on which the series has a number. Let k be their number. If k < `least`, there is no answer, reason 1.
2. A centre is *in use* when its class is not in `leave` and it has a number on every date in use. If there is none, there is no answer, reason 2.
3. The *distance* D of a centre in use is the sum, over the dates in use, of the square of series - centre.
4. The answer is the class of the centre in use with the smallest D. If several have it, the first of them in the list.
5. The *next* is found in the same way among the centres in use with another class than the answer. If there is none, its class and D are `M`.

**Answer.** The class, the reason (0 when there is a class), the place of the centre in the whole list, its D, the class and the D of the next, and k. Without an answer all are `M` but the reason and k. D is at most 4 · 10^15.

**Refused:** 1. *Size*: n, the number of centres, or the length of `leave`. 2. *Class*, of a centre or in `leave`. 3. *Value*, in the series or a centre. 4. *Least*.

> **CHOICE, `least`.** *Code*: n, so one missing date gives no class. We recommend n too: the gaps are filled before, and a season that is left out can decide between one crop and two.
>
> **CHOICE, a tie.** *Code*: what Earth Engine's sorting leaves first. That is the first centre in lists of up to 8, and another one in longer lists. The code has 37 centres. A tie of real series is hardly possible.
>
> **CHOICE, `leave`.** *Code*: 12, with the words "invalid clusters". 12 is the class of shrubs, and the table has four such centres. So a shrub that the step before took for a crop gets the nearest kind of crop.

## 6. The entries

**The figures.** An answer `M` of rule_1.md, whatever its reason, is the figure `M` here, but for one case in section 7. The *year* is the window from 1 July to 30 June of the next year, without that last day.

| Name | What it is, by rule_1.md | Unit |
|---|---|---|
| `green` | section 3, `largest` in the year, over the scenes of Sentinel-2 with a share of clouds below `cloud` (section 8b, *Clouds*; *Code*: 10%) and at clear pixels, of the *difference* (section 6, `both` = `zero`) of the bands 8 and 4 | millionths |
| `wet index` | the same, of the bands 3 and 8 | millionths |
| `usual` | section 4 in the year, `tie` = `low`: the most frequent class of Dynamic World | class |
| `slope` | slope from the heights of 90 m | millionths of a degree |

For the two indices `no_image` and `no_value` are `none`, there is no limit, and the scale is 1. So they are `M` when no image of the year has both bands.

Rounding the two indices to a millionth moves no pixel to the other side of a limit of the table when the two bands together are below 100,000, as they are in practice (checked for all pairs near a limit, [facts_3.py](runs/4/facts_3.py)).

**The steps.** `among`, figure, `test`, `limit`, `to`, `gap`.

| No. | `start` | Steps of the code |
|---|---|---|
| 87, crops and trees | label of the classifier: 5 crops, 6 trees, 7 barren | 1. {5}, `slope`, `least` 30,000,000, to 6, `stay`. 2. {5}, `green`, `below` 150,000, to 7, `stay`. 3. {6}, `green`, `below` 300,000, to 7, `stay` |
| 88, built-up | 0 | 1. {0}, `usual`, `equal` 6, to 1, `drop`. 2. {1}, `wet index`, `above` 250,000, to 0, `stay`. 3. {1}, `green`, `above` 500,000, to 0, `stay` |
| 89, barren | 0 | {0}, `usual`, `equal` 7, to 7, `drop` |
| 90, shrubs | label of the land cover | {8}, `usual`, `equal` 5, to 12, `stay` |
| 91 and 92, water | | section 7 |
| 93, kind of crop | | section 5 with 23 dates, 16 days apart from 1 July, `leave` = 12 and `least` = 23. Numbers are NDVI in millionths. The centres are an input |
| 171, trees by vote | | section 8 |

For a year before 2017 the code takes the figures of the year from July 2017 for 87 to 92, and those of the year itself for 93. That is entry 95, which is proved in `native/land_cover_years`. Only version 2 of the maps does so. The rows 87 to 92 above are for the years from 2017 on.

A figure from an empty list of images is `M`. *Code*: when the whole area has no image of Dynamic World it stops with an error, so there is no label to compare with. When it has none of Sentinel-2 it leaves the step out, which is `stay`. The step then does what its `gap` says: with `stay` nothing, and with `drop`, as in step 1 of 88 and in 89, the label becomes `M`.

> **CHOICE, the slope.** *Code*: 30 degrees. Its comment says 20 ([#919](https://github.com/fplaunchpad/core-stack-backend/issues/919)).
>
> **CHOICE, the order in 87.** *Code*: a crop on a steep slope is a tree first, and then the limit for trees is asked. So with an index from 0.15 to 0.3 it ends as barren, while the same field on flat land stays a crop. We take it as intended.
>
> **CHOICE, the largest value.** *Code*: one image of a year decides in 87, 88 and 92. A percentile 90 is the plausible other figure. At 106 real pixels it was on the other side of 0.5 in 14 cases.
>
> **CHOICE, `gap` of the later steps.** *Code*: `stay`. A pixel without a clear image keeps a label that was never checked. We recommend to keep `stay` and to show state 3.

## 7. Water of a year

**Input.** `radar`: 4 votes, for the months July to October. `wet`: 8 votes, for the months November to June. `index`: a figure, the `wet index`. `gap`: `skip`, `sure`, `no` or `all`. `dry`: `drop` or `stay`.

**Rule.**

1. *Kharif* is section 3 for `radar`, *rabi* for the first four of `wet`, *zaid* for the last four. `needs` is 3, 3, 3, 3 for kharif and 2, 2, 2, 2 for the other two. `gap` is the same for all three.
2. Section 4 with `start` = 0, the figures kharif, rabi, zaid and `index`, and the steps
   1. {0}, kharif, `equal` 1, to 2, `dry`;
   2. {0, 2}, rabi, `equal` 1, to 3, `stay`;
   3. {0, 2, 3}, zaid, `equal` 1, to 4, `stay`;
   4. {2, 3, 4}, `index`, `below` 150,000, to 0, `stay`.

**Answer.** That of section 4, and the three seasons, each 1, 0 or `M`.

**Refused:** 1. *Vote*. 2. *Figure*.

Entry 91 is steps 1 to 3 and entry 92 is step 4. *Code*: `gap` = `skip` and `dry` = `drop`.

**How the votes are made.** The window of a month is from its first day to its last, without the last ([#188](https://github.com/fplaunchpad/core-stack-backend/issues/188)).

- `radar`: each image of Sentinel-1 gets the vote of section 2 for its VV value in millionths of a dB, with the range from -10^12 to -16,000,001. The vote of the month is the most frequent of these, by section 4 of rule_1.md with `tie` = `low`. VV is rounded down to a millionth: then it is below -16 dB exactly when the stored value is, and rounded to the nearest it is not.
- `wet`: the most frequent class of Dynamic World in the month, by the same section with `tie` = `low`. The vote is that of section 2 with the range from 0 to 0. If the reason there is 1, no image in the area, the vote is 0. If it is 2, it is `M`.

So a tie of the radar is no water, and a tie of Dynamic World between water and another class is water.

> **CHOICE, `gap`.** *Code*: `skip`, but 3 of 4 months are asked for however many are known. With two months unknown there can never be water in kharif. That is so at 5 of 106 real pixels in 2022, all between 73° and 76° east. We recommend `sure`, which says `M` there.
>
> **CHOICE, a month without an image of Dynamic World** is a month without water. *Code*: this. We recommend `M`.
>
> **CHOICE, a month without radar in the whole area.** *Code*: stops with an error. Here the vote is `M`.
>
> **CHOICE, `dry`.** *Code*: `drop`. A pixel without any radar in kharif has no water label at all, also when Dynamic World saw water in eight months. With `stay` it can get 3 or 4, and state 3 of step 1 says that kharif is not known.
>
> **CHOICE, what 3 and 4 mean.** *Code*: names them "water in kharif and rabi" and "in kharif, rabi and zaid", and gives them for water in rabi or in zaid alone. The three seasons in the answer say what was seen.

## 8. Trees of a year

**Input.** A year y from 2000 to 2199, which begins on 1 July. Four classes or `M`: `glc0` and `glc1`, of the product GLC-FCS30D for the calendar years y and y + 1; `world`, the most frequent class of Dynamic World from 1 July of y to 1 July of y + 1, with 30 June, by section 4 of rule_1.md with `tie` = `low` (the code of this entry has that day, and the code of section 6 has not); `sat`, the class of IndiaSat for the year. `last`, `from_world` and `from_sat`, each from 2000 to 2200. `needs`: three numbers from 1 to 3. `bands` and `gap`, each `no`, `skip`, `sure` or `all`.

**Rule.**

1. *GLC.* Its classes are `glc0` if y ≤ `last`, and `glc1` if y + 1 ≤ `last`. If there is none, GLC is *out*. Else each gives a vote by section 2 with the range 51 to 92, and the vote of GLC is the answer of section 3 for these one or two votes, with `needs` all 1 and `bands` as its `gap`.
2. *World.* *Out* if y < `from_world`. Else the vote of `world` with the range 1 to 1.
3. *IndiaSat.* *Out* if y < `from_sat`. Else the vote of `sat` with the ranges 6 to 6 and 13 to 13.
4. The votes of the products that are not out, in this order, go to section 3, with as many of the numbers of `needs` as there are such votes, from its beginning, and `gap`.

**Answer.** That of section 3, and the three votes, each 1, 0, `M` or *out*.

**Refused:** 1. *Year*: y, `last`, `from_world` or `from_sat`. 2. *Class*, also of a product that is out. 3. *Need*.

*Code*: `last` = 2022, `from_world` = 2000, `from_sat` = 2017, `needs` = 1, k, 2 with k = 1 for y before 2015 and 2 from then on, `bands` = `all`, `gap` = `no`. The code adds the vote of Dynamic World in every year, and from 2015 on it only asks for more votes (`hybrid_tree_mask.py:169-187`). This matters for 2014 alone: that year ends on 30 June 2015, and Dynamic World begins on 27 June 2015. A year of Dynamic World without an image is a vote of 0 in the code and `M` here, which gives the same label with `gap` = `no`.

The code reads the three products on the grid of 30 m of its output. Which pixel of a product stands for one of 30 m is not in this rule: the classes on that grid are an input.

> **CHOICE, `gap`.** *Code*: `no`. A product that knows nothing about the pixel votes against trees, and the need stays at two. The code says so itself for IndiaSat. We recommend `skip`.
>
> **CHOICE, `bands`.** *Code*: `all`. If GLC lacks one of the two years, its vote is `M`, though the code means "at least one says trees". We recommend `sure`.
>
> **CHOICE, the classes of GLC.** *Code*: 51 to 92, without mangrove, which is 185. Another part of CoRE Stack counts mangrove as forest. A number that is no class of GLC, such as 0 or 250, is a vote against trees here. We recommend to give it as `M`.
>
> **CHOICE, `needs` for two products.** *Code*: 2, so both have to agree in 2015, 2016 and from 2023 on, while one is enough before 2015 and two of three from 2017 to 2022. The figure for a pixel can change in these years though nothing changed on the ground. Section 10 has numbers.

## 8b. From the images to the label

Three questions begin with the images of one pixel, so that nothing has to carry a figure from one question to the next. What comes from other layers is still an input: the slope (which section 4 of [rule_10.md](rule_10.md) works out from the heights) and the label of the classifier in 87, the label of the land cover in 90, and the classes of the two other products in 171. They are sections 4, 7 and 8 with the figures and votes that sections 6 to 8 describe, and add no rule of their own but that for the clouds.

**Images.** An image has a time, in milliseconds since the beginning of 1970 in UTC, and its numbers. There are up to three lists, each in any order, and any of them can be empty. `zone` is the difference to UTC in minutes. Which image lies in which window is said in rule_1.md. The year y = 2199 ends in 2200, after the last day of rule_1.md, and its windows are used all the same.

- `scenes`, of Sentinel-2: the share of clouds of the whole image, in millionths of a percent and rounded down, or `M`; `QA60` at the pixel, a whole number or `M`; and the bands 3, 4 and 8, each a whole number or `M`.
- `radar`, of Sentinel-1: VV in millionths of a dB, or `M`.
- `classes`, of Dynamic World: a class or `M`.

**Clouds.** A setting `cloud`, from 0 to 10^8, says which scenes count. A scene *counts* if its share of clouds is a number below `cloud`. One that does not count is as if it were not in the list, but it is one of the images of *Size*, and its numbers are looked at for *Time* and *Value*. In a scene that counts the three bands are `M` if `QA60` is `M`, or if one of its bits 10 (clouds) and 11 (cirrus) is set. These are the bits with the values 1,024 and 2,048, so `QA60` is clear when the whole part of `QA60`/1,024 is a multiple of 4. *Code*: `cloud` = 10,000,000, which is 10%. The share is stored with more than six decimals. Rounded down it is below 10% exactly when the stored one is, and rounded to the nearest it is not: 9.9999999. An image without a share is left out, as Earth Engine does it.

The caller chooses the images. That an image covers the area is not looked at here. A pixel that a scene does not have is `M` in its three bands. The windows of the code are in UTC, so its `zone` is 0. The windows are always those of y. For 87 to 92 and a year before 2017 the code takes the images of the year from July 2017: the caller gets that with y = 2017 in the first two questions. For 171 it takes those of the year itself. So "no image in the area" of section 7 means that the list has no image in the window.

| Question | Input | What is done | Answer |
|---|---|---|---|
| `label from images` | y, `zone`, `cloud`, `start`, 0 to 97 more figures, `steps`, `scenes`, `classes` | section 4. The figures are 1 `usual`, 2 `wet index`, 3 `green`, as in the first table of section 6 for the year from 1 July of y, and from 4 on the given ones | `usual`, `wet index`, `green`, and that of section 4 |
| `water from images` | y, `zone`, `cloud`, `gap`, `dry`, `radar`, `scenes`, `classes` | section 7. The 12 votes are those of its last part, for July of y to June of y + 1, and `index` is the `wet index` of the year | the 12 votes from July on, the `wet index`, and that of section 7 |
| `trees from images` | that of section 8 without `world`, and `zone` and `classes` | section 8, with `world` as it is described there | `world`, also when World is *out*, and that of section 8 |

**Refused.** `label from images`: first as in section 4 (*Size* with the three figures among the 100), then as below. `trees from images`: first as in section 8, then as below. For all three: 1. *Year*: y outside 1970 to 2199. 2. *Zone*: outside -720 to 840. 3. *Size*: more than 100,000 images in `radar` or in `classes`, or more than 10,000 in `scenes`. 4. *Time*: outside 0 to 10^13. 5. *Value*: `cloud` or a share of clouds outside 0 to 10^8, `QA60` outside 0 to 65,535, VV outside -10^12 to 10^12, or a band outside -10^9 to 10^9. 6. *Class*: outside 0 to 255. An image outside every window is looked at too.

*Example.* 88 for 2022 with `zone` 0, no scene and one image of class 6 on 1 September 2022: `usual` 6, `wet index` and `green` `M`, the label 1, last 1, states 2 3 3. No clear image was there, so neither limit was checked.

*Examples for the clouds*, for `green` in 2022 with `cloud` 10,000,000 and one scene on 1 September 2022 with band 4 = 1,000 and band 8 = 3,000, so 500,000 when it is seen. Share 9,999,999 and `QA60` 0: 500,000. Share 10,000,000, or `M`: `M`. Share 0 and `QA60` 1,024, 2,048, 3,072 or `M`: `M`. `QA60` 1,023 or 4,096: 500,000. `cloud` 0: `M` for every scene. Share 100,000,001: refused, *Value*, also with `cloud` 0.

## 9. Examples

Each was worked out by hand from the words and then by a program ([examples.py](runs/4/examples.py)).

**A vote.**

1. Range -10^12 to -16,000,001: -16,000,001 gives 1, -16,000,000 gives 0, 0 gives 0, `M` gives `M`.
2. Range 51 to 92: 50, 51, 92 and 93 give 0, 1, 1, 0.
3. Ranges 6 to 6 and 13 to 13: 6, 7 and 13 give 1, 0, 1.
4. No range: *Size*. A range 2 to 1: *Range*, also with v = 10^12 + 1. v = 10^12 + 1 alone: *Value*. Ranges 1 to 4 and 3 to 9, v = 3: 1.

**Votes counted.** `needs` 3, 3, 3, 3 unless said. An answer is written: answer, reason (yes, no, missing, need).

5. 1 1 1 0: 1, reason 0 (3, 1, 0, 3) for every `gap`.
6. 1 1 0 `M`: `no` and `skip` 0, reason 0 (2, 1, 1, 3). `sure` `M`, reason 4. `all` `M`, reason 3, with the same numbers.
7. 1 1 `M` `M` with `skip`: 0, reason 0 (2, 0, 2, 3). With `needs` 1, 2, 2, 3: 1, reason 0 (2, 0, 2, 2).
8. 1 0 0 `M` with `sure`: 0, reason 0 (1, 2, 1, 3), as 2 is the most it could be.
9. 1 1 1 `M`: 1 for `no`, `skip` and `sure`. `all`: `M`, reason 3.
10. `M` `M` `M` `M`: `no` 0, reason 0 (0, 0, 4, 3). `skip` `M`, reason 2 (0, 0, 4, `M`). `sure` `M`, reason 4 (0, 0, 4, 3). `all` `M`, reason 3 (0, 0, 4, 3).
11. No vote, `needs` empty: `M`, reason 1 (0, 0, 0, `M`) for every `gap`.
12. `M` four times, `needs` 5, 5, 5, 5, `sure`: 0, reason 0 (0, 0, 4, 5).
13. 101 votes: *Size*. One vote and two `needs`: *Size*. The vote 2 with the need 0: *Need*, with the need 1: *Vote*. 100 votes of 1 with `needs` 100 each: 1.

**Steps.** Limits are written in units: 0.15 for 150,000, 30° for 30,000,000. States and distances in the order of the steps, distances in millionths.

14. *87.* Start 5, slope 30°, `green` 0.2: 7, last step 3, states 2 0 2, distances 0, `M`, -100,000. The crop became a tree and then barren.
15. Slope one millionth lower: 5, last 0, states 1 1 0, distances -1, 50,000, `M`.
16. Start 5, slope 10°, `green` 0.149999: 7, last 2, states 1 2 0. With 0.15: 5.
17. Start 6, slope 45°, `green` 0.3: 6, states 0 0 1, distance 0. 0.299999: 7, states 0 0 2.
18. Start 5, slope `M`, `green` 0.2: 5, last 0, states 3 1 0. Slope 30°, `green` `M`: 6, last 1, states 2 0 3. Start 7, slope 45°, `green` 0.9: 7, states 0 0 0. Start `M`: `M`, last 0, states 5 5 5.
19. *88.* `usual` 6, `wet index` 0.25, `green` 0.5: 1, last 1, states 2 1 1, distances 0, 0, 0. `wet index` 0.250001, `green` 0.9: 0, last 2, states 2 2 0. `wet index` `M`, `green` 0.500001: 0, last 3, states 2 3 2. Both `M`: 1, states 2 3 3.
20. `usual` 5: 0, last 0, states 1 0 0. `usual` `M`: `M`, last 1, states 4 5 5.
21. *89.* `usual` 7, 6 and `M`: 7, 0 and `M`.
22. *90.* Label 8 with `usual` 5: 12. 9 with 5: 9, state 0. 8 with `M`: 8, state 3. 12 with 5: 12, state 0.
23. *92 alone.* Label 3 with `wet index` 0.149999: 0. With 0.15 or `M`: 3. Label 0 with -0.9: 0, state 0.
24. *Tests.* Figure 5, limit 5, from 8 to 12: `below` 8, `most` 12, `above` 8, `least` 12, `equal` 12.
25. No figures and no steps, start 4: 4, last 0.
26. *A step to the same label.* Start 5, {5}, 1 `equal` 1, to 5: 5, last 1, state 2.
27. Start 256 with 101 figures: *Size*. Start 256 with a figure 10^12 + 1: *Label*. That figure and an empty `among`: *Figure*. The empty `among` alone: *Step*. `figure` = 2 with one figure: *Step*. Figure 10^12, limit -10^12, `above`: acts, distance 2 · 10^12.

**Centres.** Series 2, 4, 6. Centres in this order: A of class 8 (2, 4, 5), B of class 9 (2, 4, 7), C of class 8 (0, 4, 6), E of class 10 (2, 4, 6). `leave` 10 and `least` 3 unless said.

28. The distances are 1, 1 and 4. Class 8, place 1, D 1, next 9 with 1, k = 3. With `leave` 12: class 10, place 4, D 0, next 8 with 1. With B before A and no others: class 9, place 1, next 8 with 1.
29. Series 2, `M`, 6: reason 1, k = 2. With `least` 2: class 8, place 1, D 1, next 9 with 1, k = 2. All `M` and `least` 1: reason 1, k = 0.
30. Centres (2, `M`, 7) of class 9 and (2, 4, 0) of class 8. Series 2, 4, 6: class 8, place 2, D 36, next `M`. Series 2, `M`, 6 with `least` 2: class 9, place 1, D 1, next 8 with 36.
31. No centre, or only one of class 10: reason 2, k = 3.
32. 1,000 dates of 1,000,000 and one centre of -1,000,000: D = 4 · 10^15.
33. n = 0: *Size*. A series of 1,000,001 with a centre of class 256: *Class*. Without the centre: *Value*, also with `least` 2 for one date. `least` 2 for one date alone: *Least*.

**Water.** `index` 0.2, `gap` `skip`, `dry` `drop` unless said. Seasons stand in brackets.

34. `radar` 1 1 1 0, `wet` 1 1 0 0 and 0 0 0 1: 3, last 2, states 2 2 1 1 (1, 1, 0).
35. `radar` 0 0 0 0, `wet` 1 1 0 0 and 0 0 0 0: 3 (0, 1, 0), though there is no water in kharif. `wet` 0 0 0 0 and 0 0 1 1: 4 (0, 0, 1).
36. `radar` all `M`, `wet` all 1: `M`, last 1, states 4 5 5 5 (`M`, 1, 1). With `dry` `stay`: 4, last 3, states 3 2 2 1.
37. `radar` 1 1 `M` `M`, `wet` all 0: 0, states 1 1 1 0 (0, 0, 0). With `sure`: `M`, states 4 5 5 5 (`M`, 0, 0).
38. `radar` all 1, `wet` all `M`, `index` 0.1: 0, last 4, states 2 3 3 2 (1, `M`, `M`). `radar` all 1, `wet` 1 1 0 0 and 0 0 0 0, `index` `M`: 3, states 2 2 1 3.
39. A vote 2 and `index` 10^12 + 1: *Vote*. That `index` alone: *Figure*.

**Trees.** `last` 2022, `from_world` 2015, `from_sat` 2017, `needs` 1, 2, 2, `bands` `all` and `gap` `no` unless said, so World is *out* in 2014. With the arguments of the code it votes there. Votes in the order GLC, World, IndiaSat, and *need*.

40. `glc0` 60, `glc1` 10. 2014: 1, need 1 (1, *out*, *out*). 2015 with `world` 5: 0, need 2 (1, 0, *out*). With `world` 1: 1.
41. 2015, both GLC 60, `world` `M`: `no` 0, need 2. `skip` 1, need 1. `sure` `M`, reason 4.
42. 2017, both GLC 60, `world` 1, `sat` 8: 1, need 2. GLC 10 and 10, `world` 4, `sat` 13: 0. 2022, `glc0` 10, `glc1` 60, `world` 1, `sat` 13: 1 (0, 1, 1), as `glc1` is of 2023. 2023, GLC 60, `world` 1, `sat` 8: 0 (*out*, 1, 0). `sat` 6: 1.
43. 2014, `glc0` 60, `glc1` `M`: 0 (`M`, *out*, *out*). With `bands` `sure`: 1. `glc0` 10, `glc1` `M`, `bands` and `gap` `sure`: `M`, reason 4.
44. 2014 with `last` = 2010: `M`, reason 1, all three *out*. y = 1999 and `glc0` 256: *Year*. 2014 and `sat` or `world` 256: *Class*. `needs` 1, 2, 4: *Need*.

## 10. What a reader of the labels has to look at

A label is a rule applied to a few figures, and not a fact about the land. The map keeps the label and drops the figures. Those in the last column would show how sure it is.

The numbers are from 106 single pixels of 10 m, one at each point of a grid of 1.6 degrees that has land cover of India, for the year from July 2022. They count pixels and are no estimate of areas. [real.py](runs/4/real.py) prints them.

| Label | What it hides | What should stand beside it |
|---|---|---|
| 88, built-up | 8 pixels were built-up in Dynamic World and 3 after the limits. All five went because their greenest day was above 0.5: a town with trees or a field beside it | state and distance of step 3 |
| 87, barren or not | the largest greenness was within 0.05 of 0.15 at 1 pixel, of 0.3 at 3 and of 0.5 at 18. With the percentile 90 in place of the largest value 0, 7 and 14 pixels are on another side. Clouds that are not masked change the largest value ([#915](https://github.com/fplaunchpad/core-stack-backend/issues/915)) | the distances, and the number of clear images |
| 87, trees on slopes | 1 pixel is steeper than 30 degrees, and 10 lie from 20 to 30, between the code and its comment | the slope |
| 88, 89, 90 | the most frequent class had less than half of the images at 13 pixels, and a lead of at most a tenth of them at 7, with one tie | votes of the leader, images with a class, and leaders |
| 91, 92 | how many months were seen, and which seasons. The limit of -16 dB also holds for smooth dry sand: a pixel of the Thar desert was "water" in July and October. Step 4 is there to undo this | the three seasons, *missing* of each, and state 3 |
| 93 | how near the next kind of crop is. At 12 cropped pixels D was 32% to 96% of the D of the next class (median 59%), and above 80% at 5 of them | D over the D of the next |
| 171 | how many products spoke. Of 28 pixels that are trees in GLC in each year from 2014 to 2017, 28 have trees in 2014 by the vote, 18 in 2015 and 19 in 2016. In 2015 Dynamic World had another class at 9 and none at 1 | *yes*, *need*, *missing* and the three votes |

1. *Distances of a class code* say nothing: Dynamic World class 5 is not nearly 6.
2. *A later step hides an earlier one.* A crop on a steep slope can end as barren, and the label 7 does not tell it from a flat field that was bare. The last step does.
3. *The same number, another meaning.* 5, 6 and 7 are crops, trees and barren in entry 87; shrubs, built-up and bare in Dynamic World; 6 and 7 are trees and barren in the finished map, and 5 is no class there.
4. *A change from 2014 to 2015, or 2022 to 2023,* in the trees of entry 171 can be the vote and not the forest. The correction over five years (172) that follows hides part of it.
5. *No measure of error.* The states and distances say how a small change of a figure would change the label. Whether the label is right needs visits to the field.
