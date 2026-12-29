# Labels by votes, steps and the nearest centre: what Earth Engine does, and what looks wrong in CoRE Stack

For [rule_4.md](rule_4.md). CoRE Stack at revision `800ff992`. For the files used here it is the same as `d5cdc25d`. Runs of 29 December 2026.

## 1. Facts on Earth Engine

Found by about 70 small requests, on made-up images and at single real pixels ([requests.txt](runs/4/requests.txt) counts them, also those inside the project's functions; its first 12 were entered by hand). The answers are kept in [found.json](runs/4/found.json), so they can be read without asking again. Scripts are in `runs/4/`.

| Question | Fact | Script |
|---|---|---|
| `where` with a masked test | the pixel keeps its value | `facts_1.py` |
| `where` on a masked pixel | it stays masked, whatever the test says | `facts_1.py` |
| `where` with a masked new value | the pixel keeps its old value | `facts_1.py` |
| `eq`, `And`, `Or` with a masked side | masked, also 0 `And` masked and 1 `Or` masked | `facts_1.py` |
| A masked index in a step such as `label.neq(0).And(index.gt(0.25))` | the test is masked, so the step does nothing. An empty list of images, where the code skips the step, has the same effect | `facts_1.py`, `project_labels.py` |
| `spectralDistance` with `sed` | the **sum** of the squared differences, with no root and no division: 0.14 for (0.2, 0.4, 0.6, -0.1) and (0.1, 0.4, 0.4, 0.2) | `facts_1.py` |
| One missing date in the series, or in a centre | the distance is masked. A series with a gap then has no class. A centre with a gap is left out of the list, and the others decide | `facts_1.py`, `project_93.py` |
| Equal distances in `arraySort` | the first centre wins in lists of 3 to 8. **From 9 on it can be another one**: of 9 centres with equal distances but for the first, the ninth won | `facts_2.py` |
| `mode` of an empty list, merged with three images and summed | an image without bands, and the next comparison is an error: "If one image has no bands, the other must also have no bands" | `facts_1.py`, `project_labels.py water radar` |
| An image that does not exist, in a list from which another one is taken | an error. The whole list fails | `facts_1.py` |
| `If` of nothing | the second branch | `facts_1.py` |
| An index exactly on a limit, from whole reflectances divided by 10,000 | never below 0.15 or 0.3, and never above 0.25 or 0.5, in 20 pairs each. So the limits work as exact ones | `facts_3.py` |

`where` with missing data was "from the documentation, not run" in the [boundary of the land cover years](../land_cover_years/boundary.md). The runs agree with it.

**The centres can be read** with our key: 41 lines, of which four have class 12 and are left out. The 37 others are 5 of class 8, 1 of class 9, 15 of class 10 and 16 of class 11. We keep only distances to them, not the table.

## 2. The project's own functions against the words

Loaded from the checkout with stand-ins for the settings, and run on Earth Engine with made-up images, one cell for each case. The rule is [rule.py](runs/4/rule.py).

| Entry | Function | Result |
|---|---|---|
| 87 | `get_cropland_prediction`, whole, with a small made-up classifier and made-up slopes | 72 cells, all equal. Slopes of exactly 30 are among them |
| 88 | `get_builtup_prediction`, whole | 125 cells, all equal |
| 89, 90 | `get_barrenland_prediction`, `dw_based_shrub_cleaning` | 70 cells each, all equal |
| 91, 92 | `get_water_prediction`, whole, with 12 months, and once with two months without Dynamic World | 220 cells each, all equal |
| 93 | `get_cropping_frequency`, with the series given | 150 cells with 8 centres, 11 of them tied, all equal. The same when one centre lacks a number |
| 171 | `generate_hybrid_tree_mask`, the masks of 22 years taken from inside | 3,960 answers, all equal |
| 90 | the finished program `native/land_cover_years` against the rule | 110 pairs, all equal ([calls.py](runs/4/calls.py)) |

## 3. Not known before

The first two are worth an issue or a question. Searches: water, radar, Sentinel-1, kharif, GLC, votes, tree mask, centroid, Dynamic World, NDWI and the file names.

### 1. Where the radar has no images in two months of the monsoon, there is never water in kharif

Filed as [#1031](https://github.com/fplaunchpad/core-stack-backend/issues/1031).

`computing/lulc/utils/water_body.py:81-91`. Water in kharif needs 3 of the 4 months from July to October. A month without a value is left out of the sum, but 3 are still asked for. With two months missing the answer is always no, also when the pixel is under water in both months that are there.

This happens. Of 106 points over India, 5 have no Sentinel-1 image in September and October 2022, all between 73° and 76° east and 16° and 24° north ([real.py](runs/4/real.py)). At 75.1 E, 19.9 N the project's own function gives 0 for 2022, and not "no data".

```
points of 106 without radar in a month
        Jul  Aug  Sep  Oct    in two or more
2018      0    0    1    1    1
2019      7    1    1    0    1
2022      0    0    5    5    5
2023      0    0    0    1    0
2024      5    0    0    0    0
2017, 2020, 2021, 2025: none
```

*Tried to refute.* A reservoir with water after October still gets 3 or 4 from Dynamic World. But ponds that are full only in the monsoon, label 2, cannot be found there in that year, and the map would show a loss of water. We have not measured how many hectares. The functions are those of version 2, which makes version 3. The maps in use are version 4, whose first step is in another repository, so it is not known whether they have it. #178 is about gaps in the same images, but for crops.

*A way out.* No data when fewer than three months are known and the known ones do not decide.

### 2. The vote on trees asks for more from 2015 on

`computing/hazards/hybrid_tree_mask.py:181-190`. One product decides until 2014. In 2015 and 2016 GLC and Dynamic World both have to say trees. From 2017 to 2022 two of three are enough, and from 2023 on both of two are needed again. So a pixel can lose its trees in 2015 by the vote alone. Of 28 pixels that are trees in GLC in each year from 2014 to 2017:

```
        trees by the vote   other class in Dynamic World   no class there
2014    28                  not asked                      not asked
2015    18                  9                              1
2016    19                  8                              1
```

A product without data also votes no, and still raises the need: the 1 in the last column.

*Tried to refute.* The text of the function says all this for IndiaSat and calls it a choice. It does not name 2015. The correction that follows makes a year a tree year when any of the two years before or after is one, so 2015 and 2016 get their trees back from 2013 and 2014. The steps at 2015 and 2023 stay for pixels where the products go on to disagree. A question for the team.

### 3. Water only in rabi or zaid is named water in kharif too

`water_body.py:324-326` gives 3 for rabi and 4 for zaid, whatever kharif was. `computing/lulc/lulc_vector.py` reads them as "Water in Kharif+Rabi" and "Water in Kharif+Rabi+Zaid" (lines 132-133). At 75.1 E, 32.7 N in 2022 the radar saw no water in any of the four months and Dynamic World in December and January: label 3.

*Tried to refute.* Water in December without water in October is rare on the ground, so the likelier error is the radar: wind makes water rough. Then 3 is right by luck. One of 106 pixels. A question, not a fault.

### 4. A missing map of IndiaSat stops the run

`hybrid_tree_mask.py:105-112`. The text of the function says that a year without a map "silently" contributes 0. The list is made of all years to the last one, and one map that does not exist fails the list, also for the other years. *Small*: the map of 2025-26 is there, and an end year that is not over is refused before.

### 5. Mangroves are no trees in this vote

`hybrid_tree_mask.py:130-141` takes the GLC classes 51 to 92 as trees. `computing/forest_additionality/GEE_Manager.py:136` reads the same product and takes class 185, mangrove, as forest too. *Small*: only at the coast, and it can be meant for hazards. Our rule for trees notes it already ([rule.md](../trees/rule.md), CHOICE mangrove). Read, not run.

### 6. A month without any radar in the whole area stops the water map

`water_body.py:56-91`. The months of Dynamic World have a check for an empty list, those of the radar do not. Shown with made-up images only. In the real gap of 2022 an area of 10 km around the point had images that do not reach the point, so the run went through. A small tehsil inside the gap could stop.

### 7. A tie of centres does not go to the first

`cropping_frequency.py:569-577`. See section 1. *Refuted as a fault in practice*: two real distances are hardly ever equal.

### 8. Dynamic World votes in a year in which it is not counted

`hybrid_tree_mask.py:183-187`. The vote of Dynamic World is added in every year, and from 2015 on one more vote is asked for. The year from July 2014 ends on 30 June 2015, and Dynamic World begins on 27 June 2015. An image of these four days could make a pixel a tree alone. *No effect in India*: of the 537 images of those days in the world none lies there, and the first one over India is of 15 August 2015 (29 December 2026, [june_2015.py](runs/4/june_2015.py)). It would matter for another country.

## 4. Known, seen again here

| Fault | Entry | Issue |
|---|---|---|
| The last day of each month is left out. The yearly windows of 87 to 93 leave out 30 June in the same way | 87 to 93 | 188 |
| 30 degrees in the code, 20 in the comment | 87 | 919 |
| Clouds stay in the Sentinel-2 images of 2022 and 2023, and change the largest index | 87, 88, 92 | 915 |
| A gap in the radar is 0 dB for the classifier of crops and trees | 87 | 178 |

## 5. Looked at and refuted

- *A step that never acts.* Each step of each entry acts for some input (examples 14 to 23, and 34 to 38).
- *A month counted twice, or not at all.* From 1 July the twelve windows are the twelve months, each once and without its last day.
- *Two limits for the same index*, 0.25 for built-up land and 0.15 for water. They ask different questions. A pixel between them that Dynamic World calls built-up stays built-up, and water is not looked at.
- *A missing Sentinel-2 image removes a label.* It does not. The step does nothing, and the label is not checked.
- *A label that changes its number between files.* Class 5 of Dynamic World is shrubs and 5 of the classifier is crops, 6 is built-up and trees. Each file uses its own numbers rightly.

**A thing to ask.** `cropping_frequency.py:587` leaves out class 12 as "invalid clusters", and 12 is shrubs. Dynamic World brings shrubs back only for a single kharif crop. If that is meant, the words are misleading.

Nothing here is posted.
