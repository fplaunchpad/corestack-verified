# Pipeline C: what looks wrong in CoRE Stack

At `d5cdc25d`. "Searched" means `reference/findings/findings.csv`, and the issues and pull requests of our fork by title and by search. The issues upstream were not searched. The runs used the project's own functions, taken from the checkout, on the published layers of Chintamani. No person is named, and all figures are totals.

## Not known before

### 1. A work in a town is counted 32 times

The village layer has 32 rows for the town of Chintamani, all with the same shape, number and name: the whole town and its wards. `stats_generator/utils.py:2970` joins each work to every shape that holds it, so a work in the town becomes 32 rows. `utils.py:2854-2858` then adds 1 for each of them. The first of the 32 equal rows of the table is kept (`2869`).

`fetch_village_asset_count` with the years 2005 to 2025:

```
                                works in the layer   sheet
town 803231, known category              26            832
all other villages                   16,928         16,928
```

Tried to refute:

- The rows that are dropped at the end do not help. The count in the one that stays is already 32 times too large.
- The population of the same rows is known to be added up ([#603](https://github.com/fplaunchpad/core-stack-backend/issues/603)), and the issue does not mention works. Its fix would not change this: it is another function. No other issue or finding names it.
- The six villages with two separate parts are right, since a point is in one part only.
- The code is the same on the main branch of our fork, read on 27 December 2026: `utils.py:2962` and `3074`.

`total_assets` in the village filters (`village_indicators.py:87-102`), the village report and the table of the watershed report read this sheet. Issue 603 says that Jamner and Devadurga have such rows for their towns too, so we expect the same there. Not run.

The same join counts a work twice if two villages have one shape. 621738 and 621739 do, with 8 works between them. Which of the two is right cannot be told from the layer, so this is a question about the layer.

### 2. A census point without an area takes the smallest water body near it

`swb4_local.py:31-41` turns a missing spread area into 0, and line 92 then looks for the body whose area is closest to 0. `swb4.py:71-85` and `112` do the same. One made-up point without any figures, near a body of 0.2 ha and one of 3 ha:

```
body of 0.2 ha   census record
body of 3.0 ha   NA
```

In the layer, 37 of the 212 matched bodies have a record with no area and nothing to calculate it from. We cannot say how many of them have the wrong record: the census points are not public in our data, and most points may have one body near. The match is then right by chance. No issue or finding names this. [#894](https://github.com/fplaunchpad/core-stack-backend/issues/894) is about several points for one body.

It may be meant as a last resort. Then the question is: should a point without an area be matched at all, if several bodies are near?

### 3. The area from capacity and depth is about 0 (a question)

`swb4_local.py:40` and `swb4.py:82` divide capacity by depth and by 10,000. That gives hectares if the capacity is in cubic metres. Among the 212 published records, 147 have a spread area, a capacity and a depth. There, capacity / depth / area has a median of 5, and about 9 of 10 are below 8. Only 7 are above 1,000. For cubic metres, metres and hectares it would be about 10,000 for straight walls, and less for sloping ones. The commonest record has a capacity of 5 and a depth of 1 for 1 ha: 5 m³ in a tank of 1 ha.

14 records use this fallback. All have a capacity of 1 unit for each metre of depth, so they get an area of 1 m² and choose the smallest body near, as in fault 2.

Against it: many of the values repeat, such as 5, 1 and 1, or 7, 14 and 14. They may be filled in and not measured. The data dictionary gives no unit for the capacity (`public_api/data_dictionary/waterbody_api.json:280`), and hectares for the area. A capacity in thousands of cubic metres would fit the median, but this is a guess. The team has to say which unit the census file has.

### 4. Water bodies count village names, not villages

`swb3_local.py:192-203` and `swb3.py:201-210` collect different names. Two villages with one name count once. With our village layer, `add_village_name_flag` gives one village too few for 7 of 2,676 bodies.

It also counts shapes with the village number 0, which the sheet of overlaps leaves out (`utils.py:2318`). Because of this it gives one or two more for 139 bodies. These shapes have names of places and no people, so to count them may be right. The two parts of CoRE Stack should agree. The catalogue notes the first point, and no issue has it. The effect is small.

## Known, seen again

| What | Issue | Here |
|---|---|---|
| People of split villages and of the town are added up twice, `utils.py:3321` | #603 | 378,620 in place of 298,289 |
| The share of a watershed uses the last part of a village, `utils.py:2330` | #585 | 6 pairs, up to 10.7 points |
| Land restoration is always 0 for watersheds: one space in `utils.py:2708`, two in the data | #80 | 1,013 works |
| Works without a known category are lost, `utils.py:2773` | #83 | 2,056 of 23,923 in watersheds. With #80 the sheet has 20,854 |
| The last year is left out for watersheds, `utils.py:2729` | #82 | no works in 2025 in this layer |
| Watersheds without works have no row, `utils.py:2775` | #447 | 7 of 114 |
| No layer of works looks like 0 works, `utils.py:2904-2919`, `village_indicators.py:541-549` | #601 | read only |
| Several census points for one body: Earth Engine and local code differ | #894 | local code run |
| The check of the caste pattern reads a column that does not exist, `gen_tehsil_report.py:1278` | #449 | read only |
| A water body is divided equally among its watersheds | [faults of A](../A/faults.md), 1 | not repeated |

## Refuted, or not a fault

- **`capacity and depth` in `swb4.py:82`** is a test of Python on two Earth Engine objects, so it gives `depth`. If the capacity is 0 or missing, the quotient is 0 as well. The result is the same as with a correct test. Read only.
- **Percentages in square degrees** (`utils.py:2303`). The overlap and the watershed are measured in the same way and lie at the same latitude. Against UTM the shares differ by at most 0.02 points.
- **Shares of a watershed that add up to more than 100%.** It happens for one watershed, with 101.22%. The cause is the two villages with one shape, and not the code.
- **0% for a village that is in the list.** 21 pairs. The overlap is real and rounds to 0.
- **A census point that loses its body** is dropped, though another body is near. It was run with made-up points. The documentation of the function says what it does, so it is a choice.
- **Ties** in `swb4_local.py:93-97` have no rule, and the result follows the order of the join. With areas in floating point a tie is unlikely.
- **The identifier of `swb2.py`** changes when the list of bodies changes. The published layer has another one, from `wb_id`, so nothing here shows a wrong result.
