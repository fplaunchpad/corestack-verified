# Whole chains: what is covered, and what is not

For revision `800ff992` of CoRE Stack. Three rules: [rule_1.md](rule_1.md) starts from tables, [rule_2.md](rule_2.md) from shapes, and [rule_3.md](rule_3.md) has six entries that count in part, with a table of them on its first page. Rule 3 uses the first sections of the other two. Each section can be proved alone. Rule 1 has about 5,600 words and rule 3 about 5,900, more than we like for one proof. Rule 1 can be cut after section 4, and rule 3 before section 5 and before section 6.

An entry can be counted in full when one question gives its final figures from its inputs, with every hand-over inside the proof. By reading, 12 of the 13 entries of rules 1 and 2 can, and 5 of the 6 of rule 3.

## One question gives the final figures

| No. | Entry | Section | Steps, all proved alone already | What the script carried |
|---|---|---|---|---|
| 299 | block-landuse-weighted-mean | 1, 2 | watershed_texts 15, twice | the sum of the crops |
| 317 | matched-area-and-incidence | 1, 3, and 4 for the second place | watershed_texts 15, 12 | the marks of the pattern and of the years |
| 320 | fishery-potential | 1, 4 | watershed_texts 15, village_texts 7 | the mean shares and the trend. The exact shares take the place of the rounded ones of native/water |
| 324 | irrigation-and-nrega-score | 1, 5 | watershed_texts 15, village_texts 8 | the two scores to their mean |
| 322 | facility-distance-composite | 1, 6 | places 9, village_texts 9 | the distance of each group |
| 326 | beneficiary-tallies | 1, 7 | village_texts 10, watershed_texts 15 | the number of each group |
| 319 | village-flag-propagation | 1, 8 | watershed_texts 12, 15, village_texts 6 | the marks |
| 341 | watershed-area-filter | 2, 2 | overlaps 3, shapes 3 | the drawn area |
| 325 | settlement-to-mws | 2, 3 | places 4, zones 4 | the choice of the watersheds |
| 289 | nrega-works-counting | 2, 4 | places 2, village_texts 3, villages (pipeline C, 6 to 8) | region, year and kind |
| 334 | max-stream-order-catchment | 2, 5 | zones 2 and 4, shapes 2 and 4 | `kx`, `ky` and the area |
| 294 | river-length-and-area | 2, 6 | zones 2 and 4, recharge 2, village_texts 10, overlaps 3 | `kx`, `ky` and the numbers of the names |
| 295 | position-in-region | 3, 2 | zones 4, watershed_texts 5 | the centre |
| 309 | compactness | 3, 3 | zones 2 and 4, sites 2, overlaps 3, watershed_texts 4 | perimeter and area |
| 296 | osm-buffer-and-top-waterbodies | 3, 4 | overlaps 3, watershed_texts 6, sites 2, places 2 | the areas. **The wider outline is a new step** |
| 315 | pattern-rule-engine | 3, 5 | watershed_texts 15, 16, 12, village_texts 2 | the figures of the conditions |
| 335 | invalid-geometry-repair | 3, 6 | shapes 2 | **the edges and the parts are new steps**, with proofs of their own |

The numbers are those of the sections of the rule that each program follows.

**334 with a reservation.** CoRE Stack draws a simpler outline first. The method of Earth Engine for this is not published in a form that a rule could use. The question goes from the outline as it is to the final figure. Whoever holds that the simpler outline is a part of the entry has to leave 334 in part.

## Stays in part

**333, waterbody-geometry-cleanup.** Its result is an outline that only the function of 334 uses. The simpler outline "within 1 m" that Earth Engine draws has corners that no document fixes, so no rule can give it. [rule_3.md](rule_3.md), section 7, says more and suggests to count it with 334.

**335 with a reservation.** The answer of rule 3 is a list of polygons with fractions as corners. CoRE Stack stores 64-bit numbers. That the edges of the stored outline do not cross is not said by the rule.

## Taken as given

| Input | From |
|---|---|
| shares of the land (299), surfaces of the water (320), weeks and spells (317), cropped areas | the layers, entries 126, 127, 288, 291 and 118 |
| distances to services (322) | the layer, entry 344 |
| index and names of the village survey (324) | the survey |
| lists of the villages of each watershed (319) | the sheet; native/village_indicators can make them |
| maps of stream order and catchment (334) | made elsewhere |
| lines and polygons of OpenStreetMap, and which of them are rivers, lakes or forests (294, 296) |
| stored area of a watershed (309), towns and hills (295), the sheets of the tehsil (315) | the layers | reading, and the text of the query |

Reading of files, the layout of the sheets and the conversion of decimals to whole units are outside all proofs.

## Left out

- 294: the margin of 0.005 degree around a tehsil, and which lakes and forests are named. Both are entry 296. Rounding to one decimal of a km or a hectare is that of the last figure.
- 299: `gen_multi_mws_report.py:180-300`. Nothing calls it ([#928](https://github.com/fplaunchpad/core-stack-backend/issues/928)).
- 320: the sums of zaid and of the whole water of the latest year over the good watersheds.
- 319: the number of people of the marked villages, entry 318.
- 296: which elements of OpenStreetMap are lakes, forests or towns, and the names. 315: the words that the page shows for a pattern, and whether people live in the marked villages.
- 289: the shares of the kinds, which pipeline C has.
- 322, 324: colours and words of the page. They follow from the class.

## What was run

All on this machine, with [rule_1.py](runs/rule_1.py), [rule_2.py](runs/rule_2.py) and [rule_3.py](runs/rule_3.py), the rules in exact Python by their author. These are tests and no proofs. **Whoever writes a second program should not open them.**

| Script | Result |
|---|---|
| [examples_1.py](runs/examples_1.py), [examples_2.py](runs/examples_2.py), [examples_3.py](runs/examples_3.py) | 85, 57 and 72 checks of the worked examples, no difference |
| [compare_3.py](runs/compare_3.py), 315 beside `get_pattern_intensity` | 606 made-up tehsils, 27,493 figures. On these there are two differences, and rule 3, section 5, names them with six more that these tehsils do not contain: 56 watersheds with a blank class, and 39 tehsils where the marked watersheds have no village |
| 335 beside `validate_geometry` | 318 made-up outlines that are not valid, the same points in all. The edges by the rule were asked at 19,080 points for the three ways of reading, none wrong |
| 296 and 295 beside `get_osm_data` and `get_tehsil_data` | a few made-up regions with stand-ins, to see what the texts say. The margin was compared for 60 triangles |
| 309 beside the formula of the code | the 114 watersheds of Chintamani |
| [compare.py](runs/compare.py), 317 beside `get_agri_water_drought_data` | 400 made-up tehsils, 2,203 figures, no difference with the arguments of the code. "No answer" is read as its 0 |
| 320 beside `get_fishery_water_potential_data` | 400 made-up tehsils, 1,844 figures, none, when a watershed without a trend is given its 33 points |
| 322, class of the schools, beside `get_education_institutions` | 1,500 villages with known distances to the three schools, none. Without any higher education the code gives red and the rule a missing class |
| 324 beside `get_ecological_climate_resiliance` | 1,298 villages without a blank, none |
| [faults.py](runs/faults.py) | see [faults.md](faults.md) |

The other entries were compared step by step before, in [leftovers](../leftovers/README.md), [shapes](../shapes/boundary.md) and [report_texts](../report_texts/boundary_2.md), and not as whole chains. 317 was run on the published layers of Chintamani, but there not beside the code.

`compare.py`, `compare_3.py` (with a folder for temporary files as its argument) and `faults.py` need geopandas and pymannkendall: `. .tools/kept/scripts/places_env.sh; PYTHONPATH="$PYTHONPATH:FOLDER_OF_PYMANNKENDALL" $PY experiments/coverage/chains/runs/compare.py`. The others run with `.tools/venv/bin/python`.
