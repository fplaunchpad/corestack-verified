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
- **Nothing shows yet that TESSERA sees the season.** The wrong year and the position do as well as the right year.
- The folds are too small: position alone reaches 0.70.
- In Odisha the maps do not separate the two groups. Most cropped fields there are rice, whose greenness is that of the fallow fields in every month, so this may be a matter of what the survey calls a crop.
- Trained in three regions and scored in Uttar Pradesh, B, D and X get 0.53, 0.61 and 0.58.

The runs were exploratory: we saw the scores before a protocol was written.

## Limits

- The survey's dates are not documented. Wheat is greenest in February 2022, which fits rabi 2021-22. Other winters were not compared.
- How fields were chosen is not known, so no figure here is the accuracy of a map over an area.
- Classes 9, 10 and 11 (single non-kharif, double, triple or perennial) are a stand-in for "cropped in rabi". Sugarcane and rice do not fit well.
- Densest squares were chosen for TESSERA, without looking at the crop.
- TESSERA 2022 is the calendar year: it has the end of rabi 2021-22 and the beginning of the next.

## Blockers

- **TESSERA v2** has no published data for India in 2021 or 2022. Its scores here are a control and say nothing about v2.
- **TESSERA v1.1 for all fields** is about 600 MB a year. It waits for a yes.
- **Change and impact:** one survey season, no dates of ponds.
- **HFN Maps** gives outlines from imagery of 2025-26 and shows no crop labels by plot. It is not used.

## Plan, not run

1. Write down before scoring: errors are survey against map; the score is errors found for 50, 100, 250 and 500 fields checked, within each region.
2. Rank by D, C, B and P, against random choice and v3 against v4.
3. Larger folds with a gap between them, and whole regions held out.
4. TESSERA 2021 and 2022 together, and each alone.
5. Sugarcane and rice apart, and the survey's winter tested against its neighbours.
6. Learning curves with 25 to 500 fields. The first ones (25 to 150, Uttar Pradesh) are too noisy to rank anything.
