# Suitability for plantations: a second program, and the project's code on arrays

CoRE Stack gives each 30 m pixel a class of suitability for plantations, from 24 labelled facts and weights. `second.py` is the rule of [`rule.md`](../../experiments/pipelines/E/rule.md) in whole numbers. It was written from the words of the rule, before the notes on data and faults or the project's code were read. 27 December 2026; project code at d5cdc25d. Everything here is a test, not a proof.

**There is no comparison with a published map.** None is at hand, there is no map of NDVI, and the land cover here is version 4 while the project reads version 3. So nothing below says that a published class is right or wrong, and no result of Earth Engine was seen. What is compared is the project's own Python code, run on a stand-in for Earth Engine.

## Results

| | Result |
|---|---|
| The 18 worked examples of the rule | all as written |
| `second.py` against `arrays.py`, 1,349 random maps with results | every number equal |
| Refusals of section 9 | 85 kinds of bad input, each refused for its own reason, with -1 everywhere |
| Scores at 0.5, 1.5, 2.5, 3, 3.5 and 4.5, and the nearest that labels can give on each side | right class for all |
| Chintamani, `get_pss` of the project against the rule, 1,353,442 pixels with a class | no class differs, for five values of NDVI and for none. Theme scores equal too |
| The same with a made-up profile of a project, 1,486,374 pixels | no class differs |
| 582 random maps: 299 with the default profile, 283 with profiles made by `process_project_profile` from text | only differences explained below |
| 2,400 made-up sites, and the 114 watersheds as sites, against `generate_vector` | same answer and confidence, but for sites without any class |
| 42 aridity indices and directions, at and beside each limit | same names |
| The files of `inputs.py` against the raw files | no number differs: 2,613,636 pixels of 30 m in each map, 23,522,724 of 10 m in each year |
| Mistakes planted by `breaks.py` | 90, all caught |

`against_proof.py` compares `second.py` with the proved program of [`native/suitability`](../../native/suitability/README.md): 2,674 random maps with results and 548 refused ones, no number differs. Land without a class is 0 there and -1 here, which the rule leaves open.

## Differences from the project's code

| Difference | Where seen |
|---|---|
| Organic carbon of the subsoil is stored as 0.4000000059604645. The rule rounds it to 0.4, which has label 3, the project compares it as stored and gives 2 | 326,336 pixels of Chintamani. The score changes by 0.01, no class changes. No other variable has a pixel where rounding crosses a limit |
| The score is exactly a class limit, and the project's sum in 64-bit numbers is just below it | 4 of 74 such scores in a map of random labels. None in Chintamani |
| An aspect of exactly 337.5 is north in the rule and north-west in the project, in a profile of its own | made-up maps |
| An aspect outside 0 to 360 is wanted in the project's own profile and not in the rule | made-up maps |
| Wanted ranges that leave nothing out, such as `<5, >3`, stop the project's run: `could not convert string to float: 'negInf'` | 18 made-up profiles |
| A site without any class is "Unsuitable" with confidence 1 in the project, and has no answer in the rule | 638 made-up sites |

`published.py` ends with an error on any other difference, and also when one of these does not occur. In 107 maps with a road at exactly 60, 120, 180 or 240 m the two agree, so that needs no explanation, although the project multiplies two roots.

The project cuts the land cover to the area before it looks for settlements. The rule searches the map that it is given. For the comparison the rule gets the map that is already cut.

## What Chintamani says, as far as it goes

These are results of the rule with version 4 of the land cover. They are not CoRE Stack's published classes.

| Label of NDVI, the same everywhere | Class 2, good | Class 3, moderate |
|---|---|---|
| 1 | 1,315,943 | 37,499 |
| 2 | 1,285,275 | 68,167 |
| 3 | 1,189,937 | 163,505 |
| 4 | 1,094,562 | 258,880 |
| 5 | 914,142 | 439,300 |

NDVI has 5% of the weight, and its label adds 0.05 to 0.25 to the score. So for **951,641 of the 1,353,442 pixels (70%) the class is the same whatever the NDVI is**, and for the other 30% it is not known. With `missing = none` no pixel has a class, as it should be without NDVI. With `best`, which is what the project does, a missing NDVI gives the first line. All scores are from 1.81 to 3.01, and none is exactly at a limit.

What some choices change, with label 3 for NDVI:

| Choice | Pixels with another score | Pixels shown in one and not in the other | Shown pixels with another class |
|---|---|---|---|
| A tie of three years to the latest year | 276,312 | 27,338 | 24,489 |
| A tie of three years gives no class | 578,246 | 203,756 | 23,443 |
| Roads as the thin line that rasterio draws by default, not every pixel that they touch | 45,329 | 0 | 1,277 |
| Settlements outside the area not seen | 1,135 | 0 | 83 |

The last line is too low: the land cover file ends at the box of the watersheds, so most villages outside are missing in both. The tie rule matters most, as in the [terrain pipeline](../terrain/README.md).

## What this cannot show

- **Whether Earth Engine does what the stand-in does.** The top of `standin.py` lists what is assumed: the mode takes the lowest of equal classes, `where` leaves a pixel as it is where the test has no value, distances are to the nearest pixel that is not 0, a 10 m map is read at the centre, and stored numbers are compared in 64 bits. How a missing value is treated is a part of this.
- **That the published classes are right**, or that the profile in the project's database is the seeded one.
- **15 of the 24 tables on real data.** In Chintamani 8 variables have more than one label, and NDVI is not known. Classes 1, 4 and 5 and every other label occur only in made-up maps. So do sites and profiles of a project.
- **That the numbers in the tables make sense.** They are the project's, and both sides have them.
- Slope, aspect and the pixels of roads are taken as given. Which pixels Earth Engine burns for a road is not known.

What the two sides share:

- `arrays.py` uses the tables, weights, checks of a profile and the class of three years of `second.py`. The tables are written a second time in `cases.py`, and tables and weights are compared with the project's own in `published.py`. So a refusal by `check_profile` is tested only by its examples.
- `published.py` runs `arrays.py`. `second.py` ran on 1,600 pixels of the real map, with equal results, and on all small maps of `cases.py`.
- The stand-in gets the maps of `inputs.py`, but for the run on stored numbers, which reads the raw files itself. `check_inputs.py` makes the maps again without rasterio.
- Distances in `arrays.py` and in the stand-in are both found first along a line and then across. Both programs of the rule are compared with trying every pixel, the stand-in is not.
- Land cover 0 and above 13 has no value in the stand-in. If the project's maps hold a 0 as a number, Earth Engine would count it as a class.
- The largest map run through both programs is small. Distances of a million pixels were tried as numbers and not as a map.

## Where the words were not clear, and how they are read

1. Section 9 does not say what a map of yes and no may hold. Anything but 0 and 1 is refused.
2. Numbers out of range are refused outside the area too, since "the whole input is refused".
3. Outside the area every result is -1, also the scores and the class of land. Section 7 says it only for the class.
4. A slope above 90 is not refused. Section 2 gives 0 to 90, section 9 refuses only by the ranges of section 1.
5. A table in which every outcome is "unlisted" has no worst label. It is refused.
6. The ranges of a project's own profile have the same limits as tables: section 1, and whole metres for distances. A wanted code that is there twice is refused, like a code twice in a table.
7. With `refuse`, all nine groups of an own profile are checked, though only the five percentages can be wrong.
8. In section 8, `N` counts every pixel of the site, also one that is outside the area. A site is meant to lie inside.
9. An answer for a site with the scale `five` is an error of the caller, not a refusal of the input.
10. Section 3a names land cover 13 "and above" as outside the table. The class of three years is never above 13.

## Files

| File | What it does |
|---|---|
| `second.py` | The rule in Python integers. `run` takes a map, `site`, `aridity_name` and `direction_name` the rest |
| `test_second.py` | The worked examples of the rule |
| `arrays.py` | The rule for whole maps with numpy, in other steps. The format of the files is described at its top |
| `inputs.py` | Chintamani into `native/build/suitability-data`, 334 MB |
| `check_inputs.py` | Those files again from the raw files |
| `cases.py` | Random maps, limits, refusals, large numbers. Writes the cases with their results for another program; the format is at its top |
| `standin.py` | The stand-in for Earth Engine, and what is assumed of it |
| `published.py` | The rule against the project's functions, and the tables above |
| `breaks.py` | Mistakes in copies of the programs |

To run, from the top of the repository. `published.py`, `inputs.py` and `breaks.py` need rasterio, the last two geopandas as well. `published.py` takes about 70 seconds of one processor, `breaks.py` some minutes, the others under 15 seconds.

```sh
E=native/build/pipelines/E; I=native/build/india; D=native/build/suitability-data; C=.tools/core-stack-backend
python reference/suitability/test_second.py
python reference/suitability/inputs.py $E $I $D
python reference/suitability/check_inputs.py $E $I $D
python reference/suitability/cases.py 1500 7 $D/cases.txt
python reference/suitability/published.py $C $E $D
python reference/suitability/breaks.py $C $E $I
```
