# Which fields had a crop in the rabi season? A first measurement pilot

Started on 28 December 2026. **Completed runs and plans are kept apart below.** Nothing here is verification: the proofs of this repository say that areas are added up as defined, not that a map is true, and not that a pond caused anything.

## Questions

1. With the same survey labels, does TESSERA tell cropped from fallow fields in the rabi season better than CoRE Stack's published maps or a plain Sentinel time series?
2. **Main question of the next step.** For the same number of fields checked, do the fields that held-out TESSERA flags contain more errors of CoRE Stack's map than fields chosen at random, by disagreement of map v3 and v4, by Sentinel or by position?

The question behind both is how much more land is cropped in rabi after a farm pond is built. This pilot does not reach it: there is one season, no ponds and no comparison group.

## Approaches

| | Input | Trained on |
|---|---|---|
| A | CoRE Stack's maps v3 and v4, 2021-22: share of a field's pixels in classes 9, 10, 11 | nothing |
| B | monthly Sentinel-2 (three indices), alone and with Sentinel-1, July 2021 to June 2022 | the survey |
| C | TESSERA v1.1, 2022 | CoRE Stack's maps |
| D | TESSERA v1.1, 2022 | the survey |
| X, control | TESSERA v2 (16 numbers a pixel), **2025, the wrong year** | the survey |
| P, control | position only | the survey |

All of B, C, D, X, P use the same classifier, a logistic regression with a penalty chosen inside the training fields.

## Data

- **Labels:** AgriFieldNet India (Radiant Earth and IDinsight, CC-BY-4.0, doi 10.34911/rdnt.wu92p1). 5,551 surveyed fields, 1,641 fallow, in four regions; the state names are our reading of the coordinates. `fetch_labels.py`, `fields.py`.
- **Maps and Sentinel:** Earth Engine, read only, at most nine pixels of a field. `earth.py`.
- **TESSERA:** public stores at Source Cooperative, read by ranges. `sample.py`, `store.py`, `fetch_tessera.py`. Only the 85 densest squares of 320 m were read for v1.1: 508 fields.

Data lies in `native/build/rabi_pilot`, which is not in git. No label was made or changed by us.

## Completed runs

`greenness.py` and `compare.py`. The score is the area under the ROC curve within a region: 0.5 is chance. Folds are squares of 1.28 km, intervals (95%) are over squares.

**All surveyed fields**

| | Odisha | Bihar | Rajasthan | Uttar Pradesh |
|---|---|---|---|---|
| cropped / fallow | 121 / 1069 | 535 / 142 | 816 / 23 | 2438 / 407 |
| A, v3 | 0.51 (0.41-0.60) | 0.54 (0.47-0.60) | 0.76 (0.64-0.87) | 0.63 (0.58-0.67) |
| A, v4 | 0.49 (0.43-0.55) | 0.62 (0.55-0.70) | 0.73 (0.60-0.83) | 0.64 (0.58-0.68) |
| B, Sentinel-2 | 0.67 (0.59-0.77) | 0.76 (0.69-0.82) | 0.81 (0.66-0.92) | 0.76 (0.73-0.80) |
| B, Sentinel-2 and 1 | 0.64 (0.56-0.74) | 0.75 (0.68-0.82) | 0.75 (0.61-0.87) | 0.77 (0.74-0.81) |
| P, position | 0.68 (0.58-0.76) | 0.55 (0.46-0.65) | 0.47 (0.36-0.57) | 0.70 (0.65-0.75) |

**Fields with TESSERA, Uttar Pradesh only** (167 cropped, 93 fallow; the other regions have fewer than 13 fields of one class)

| A v3 | A v4 | B Sentinel-2 | C from v3 | C from v4 | D | X, wrong year | P, position |
|---|---|---|---|---|---|---|---|
| 0.69 | 0.72 | 0.60 | 0.61 | 0.71 | 0.74 | 0.73 | 0.68 |

All these intervals overlap.

**What follows**

- In Bihar and Uttar Pradesh a Sentinel-2 series trained on the survey does better than both maps, though in Bihar its interval overlaps slightly with that of v4. Sentinel-1 adds nothing.
- **In this first run nothing shows that TESSERA sees the season.** The wrong year and the position do as well as the right year. With all fields it does show, see below.
- The folds are too small: position alone reaches 0.70.
- In Odisha the maps do not separate the two groups. Most cropped fields there are rice, whose greenness is that of the fallow fields in every month, so this may be a matter of what the survey calls a crop.
- Trained in three regions and scored in Uttar Pradesh, B, D and X get 0.53, 0.61 and 0.58.

The runs were exploratory: we saw the scores before a protocol was written.

## Finding the errors of the map: the run of the protocol

[protocol.md](protocol.md) was committed before this run. `errors.py`, 28 December 2026, TESSERA for all 5,551 fields. Errors of map v4 among the fields checked first, without rice and sugarcane; squares of 20 km held out, with a gap of 5 km.

| First 250 fields | Odisha | Bihar | Rajasthan | Uttar Pradesh |
|---|---|---|---|---|
| fields / errors | 1093 / 933 | 644 / 153 | 839 / 75 | 2683 / 938 |
| R, random | 213 | 59 | 22 | 87 |
| V, v3 against v4 | 235 | 42 | 28 | 72 |
| M, map near one half | 163 | 73 | 44 | 119 |
| P, position | 248 | 63 | 14 | 144 |
| B, Sentinel-2 indices | 244 | 109 | 57 | 134 |
| D, TESSERA 2021 and 2022 | 249 | 105 | 64 | 196 |
| C, TESSERA trained on the map | 167 | 96 | 42 | 117 |

**The question that decides, Uttar Pradesh:** D finds 62 errors more than B (95% from 37 to 94). It is above random by 109 (66 to 151), above V by 124 (92 to 172) and above position by 52 (6 to 97).

**But B was weak.** `stronger.py` is not in the protocol and was written after the result was seen. It gives Sentinel all six bands and Sentinel-1 beside the indices (B+), and divides the squares in five ways. Mean errors among 250:

| | B | B+ | D | D and B+ | TESSERA 2022, nine pixels a field | position | random |
|---|---|---|---|---|---|---|---|
| Uttar Pradesh | 154 | 188 | 192 | 199 | 174 | 146 | 87 |
| Bihar | 105 | 99 | 97 | 98 | 98 | 48 | 59 |

The division fixed in the protocol was the one in which B did worst (134 of 134 to 172).

**What follows**

- **A model trained on some surveyed fields finds the errors of the map at about twice the rate of chance** (but see the correction below) in Uttar Pradesh, and nearly that in Bihar. This holds for Sentinel and for TESSERA.
- **TESSERA does as well as a full Sentinel series, and we do not see that it does better.** It gets there without choosing bands, months or a cloud mask.
- **Disagreement of versions 3 and 4 is no guide to the errors of version 4** in Bihar and Uttar Pradesh: it finds fewer than chance.
- **TESSERA trained on the map, without a survey, gives up much of this.** The labels matter.
- **Trained in the other three regions,** D and B are alike in Uttar Pradesh (199 and 209) and D is no better than chance in Bihar (67 against 59).
- In Odisha 85% of the fields count as errors, all rankings are near the ceiling, and the map and the survey probably mean different things by a crop. Nothing should be read from it.

The other tables (all fields, map v3, regions held out) are printed by `errors.py`.

## Correction: the simplest rule does as well as these rankings

`class_first.py`, 28 December 2026, not in a protocol. In Uttar Pradesh 763 of the 938 errors are fields that the map calls fallow and the survey found cropped. **Visiting the map's fallow fields first, without any model, finds 192 errors in 250 visits: as many as the ranking by TESSERA above.** We had not compared with it. The ranking was also a poor one, as it gave cropped and fallow equal weight and so did not know how often the map is wrong in each class. Errors among 250, mean of five divisions:

| | Uttar Pradesh | Bihar | Rajasthan |
|---|---|---|---|
| the map's fallow fields: how many, how many wrong | 995, 77% | 111, 55% | 76, 84% |
| its cropped fields | 1688, 10% | 533, 17% | 763, 1% |
| random | 87 | 59 | 22 |
| **the class with more errors first, no model** | **192** | **85** | **67** |
| TESSERA, as ranked above | 192 | 97 | 63 |
| TESSERA, with the true shares of the classes | 231 | 105 | 70 |
| full Sentinel, with the true shares | 227 | 107 | 67 |
| position, with the true shares | 218 | 75 | 66 |

- Ranked with the true shares, TESSERA and Sentinel find about 40 errors more than the simplest rule in Uttar Pradesh and 20 more in Bihar. No interval was worked out. In Uttar Pradesh position alone is not far behind.
- "Twice the rate of chance" above is true, and most of it comes from the class of the map and not from the images.
- In the season test, the same weak ranking was used for both winters. Its area under the ROC curve does not use the map and does not change.
- In the surveyed fields of Uttar Pradesh the map calls many cropped fields fallow. As we do not know how the fields were chosen, this is no accuracy of the map.

## Does the right winter do better?

[protocol_season.md](protocol_season.md) was committed before this run. `season.py`, 28 December 2026. The same model with inputs of the winter of the survey, 2021-22, and of 2019-20. Mean of five divisions into folds; intervals (95%) from draws of squares.

| | Uttar Pradesh | Bihar | Rajasthan |
|---|---|---|---|
| **Errors of map v4 among 250 fields** (random) | (87) | (59) | (22) |
| TESSERA, right winter / wrong | 192 / 164 | 97 / 92 | 61 / 57 |
| difference | **+28 (5 to 54)** | +5 (-4 to 20) | +5 (0 to 11) |
| Sentinel, right winter / wrong | 188 / 160 | 99 / 103 | 58 / 57 |
| difference | **+28 (7 to 48)** | -4 (-18 to 7) | 0 (-4 to 5) |
| **Cropped or fallow, area under the ROC curve** | | | |
| TESSERA, right winter / wrong | 0.79 / 0.69 | 0.72 / 0.71 | 0.80 / 0.74 |
| Sentinel, right winter / wrong | 0.76 / 0.66 | 0.73 / 0.77 | 0.73 / 0.80 |

**What follows**

- **In Uttar Pradesh TESSERA sees the winter of the survey, beyond the usual use of a field.** This is the case that the protocol names first. Sentinel gains as much.
- The fields' habit explains most of the rest: with the wrong winter both find nearly twice as many errors as chance.
- The survey fits the winter 2021-22 better than 2019-20 in Uttar Pradesh. This supports the date that we assumed.
- In Bihar and Rajasthan neither input shows the winter. Few fields there are of the rarer class: 153 and 75 errors, 23 fallow fields in Rajasthan.
- The map was made from the winter 2021-22, which could favour the right winter in the count of errors. The area under the ROC curve does not use the map and says the same.

One wrong winter was tried. Years also differ in rain, clouds and images.

## How few surveyed fields are enough?

[protocol_fields.md](protocol_fields.md) and `visits.py` were committed before this run on 28 December 2026. A team makes 250 visits. The first `n` fields are drawn at random and teach it something, and it then chooses the others. Errors found among all 250 visits, mean of 100 surveys:

| Uttar Pradesh, first fields | the class of the map with more errors first, no model | TESSERA | full Sentinel | position | TESSERA less the class, 95% |
|---|---|---|---|---|---|
| 10 | 188 | 190 | 188 | 193 | +2 (-36 to 35) |
| 25 | 181 | 197 | 191 | 200 | +16 (-15 to 40) |
| **50** | **171** | **187** | **185** | **192** | **+16 (-14 to 38)** |
| 100 | 150 | 169 | 168 | 168 | +20 (-5 to 34) |
| 150 | 129 | 145 | 144 | 140 | +16 (3 to 26) |

Random visits find 87. With 10 first fields a model could not be trained in 53 of 100 surveys, and the plan is then that of the class.

**The question that decides: 50 fields do not show a gain of TESSERA over the simplest rule**, as the interval holds 0. By the protocol the simplest rule is the advice, and the second question, against position, is not asked.

- **About ten random visits, and then the class of the map that they show to be worse,** find twice as many errors as random visits (188 against 87), without satellite data and without a model.
- **"Enough" for TESSERA is 150 first fields.** But then 145 errors are found in all, fewer than the 188 of ten visits and the simple rule. The visits for learning cost more than they bring.
- TESSERA, Sentinel and position are alike here at every `n`.
- All models are ahead of the simple rule by 10 to 20 errors from 25 fields on, in Uttar Pradesh and Bihar. That may be real and small. This survey, with 35 and 13 squares, cannot show it.
- Bihar: at 50 first fields 85 without a model and 98 with TESSERA, +13 (-5 to 28). Random 59. Rajasthan: the map's 76 fallow fields hold 64 of its 75 errors, and nothing is left to add.

The two checks before: the full Sentinel series tells cropped from fallow better in 2021-22 (0.760) than in 2020-21 (0.729, difference -0.031, 95% -0.066 to 0.004) and 2019-20 (0.656), so the survey fits the winter that we took, though 2020-21 is not ruled out by this alone. On made-up labels the program finds a gain where there is one, and none where there is none.

**What the map calls these fields** (a look, no protocol). In Uttar Pradesh 23% of the pixels of the fields with a winter crop are single kharif (class 8) in version 4, which means nothing in winter, and 9% are plantation (class 13). The map calls 48% of the mustard fields fallow and 27% of the wheat fields. In Bihar the two are alike, 20% and 17%, and in Rajasthan 15% and 2%.

## Limits

- The data set has no dates. IDinsight's page of October 2022 says that the plots were visited in May of that year ([source](https://avpn.asia/event/agrifieldnet-india-challenge/)), which fits rabi 2021-22, and so does wheat that is greenest in February 2022. A paper on the same fields takes the winter before.
- How fields were chosen is not known, so no figure here is the accuracy of a map over an area.
- Classes 9, 10 and 11 (single non-kharif, double, triple or perennial) are a stand-in for "cropped in rabi". Sugarcane and rice do not fit well.
- Densest squares were chosen for TESSERA, without looking at the crop.
- TESSERA 2022 is the calendar year: it has the end of rabi 2021-22 and the beginning of the next.

## Blockers

- **TESSERA v2** has no published data for India in 2021 or 2022. Its scores here are a control and say nothing about v2.
- **TESSERA v1.1 for all fields** was read on 28 December: 2021 and 2022, 1.17 GB, `fetch_all.py`. The pieces agree with the first fetch in 400 pixels.
- **Change and impact:** one survey season, no dates of ponds.
- **HFN Maps** gives outlines from imagery of 2025-26 and shows no crop labels by plot. It is not used.

## Plan, not run

1. Why does map v4 miss winter mustard in Uttar Pradesh more often than wheat? A systematic fault can be mended in the rule of the map, which is worth more than finding its fields one by one.
2. A person looks at the first 20 fields of D in each region without knowing the ranking: errors of the map or of the survey?
3. B+ fixed in a protocol before a survey that we have not seen.
4. Learning curves with 25 to 500 fields. The first ones (25 to 150, Uttar Pradesh) are too noisy to rank anything.

## Why does the map miss winter mustard?

A look at the cause, made after the results above and without a protocol, 28 December 2026. Uttar Pradesh, 2021-22, one pixel in the middle of each surveyed field, and only the 1,990 pixels that both published maps call cropland. `mustard.py` runs CoRE Stack's own code for the greenness series on Earth Engine and then takes the nearest of its 41 curves. That gives the published class at 95% of the pixels.

**The choice is made on the whole year.** The code takes the curve with the least sum of squared differences over 23 dates, July to June. Only one of the 37 curves in use is a crop in winter alone, and 5 are a crop in the monsoon alone. A field with a modest winter crop fits a curve with one monsoon crop best, as most of the dates are outside the winter. With the same curves and only the dates from November to April:

| called "no winter crop" | wheat (1,324) | mustard (376) | fallow in the survey (290) | wheat from fallow, AUC | mustard from fallow, AUC |
|---|---|---|---|---|---|
| whole year, as in the code | 21% | 40% | 48% | 0.69 | 0.54 |
| November to April | 2% | 14% | 17% | 0.77 | 0.55 |

So the winter dates alone order wheat and fallow better. **They do not help with mustard**: fewer mustard fields are missed only because nearly every field is then called cropped.

**Mustard hardly differs from the fallow fields in greenness.** The median peak is 0.51 for mustard, 0.47 for fallow and 0.58 for wheat. No measure of greenness that we tried gets above 0.60. With all twelve months of Sentinel-2 and training on the survey it is 0.72 (0.68 to 0.76), against 0.67 (0.61 to 0.73) from the position alone, and 0.84 for wheat (`mustard_apart.py`). Why the fields that the survey calls fallow are green in February is not known: other plants, a neighbour's crop in the pixel, a wrong place or a wrong answer would all look like this.

**Clouds are not the cause, though they are in the series.** From 25 January to 9 February 2022, 84% of the Landsat 8 looks and 98% of the Sentinel-2 looks that the code keeps are cloudy by a better mask (`clouds_january.py`, 150 fields). The median greenness for those dates is 0.04 in the middle of the season. With both masks corrected, more is missed: 47% of mustard, 28% of wheat, 53% of fallow. Correcting Sentinel-2 alone gives 35%, 19% and 46%. The class changes with the clouds, but not towards the survey.

**What this does not show.** One state and one year, one pixel a field, and rules chosen after seeing the data. The dates from November to April are not a proposed correction: they call 83% of the fallow fields cropped.
