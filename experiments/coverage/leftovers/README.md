# Eleven open calculations and the proved programs

Can a program that is already proved give what these calculations ask for? Each program was run as its own `build.sh` makes it, beside the function of CoRE Stack at revision `800ff992`. Nothing new is proved here, and no proof was changed. The functions are read from the clone in `.tools` when a script runs; none is copied.

| No. | Calculation | Program | Verdict | Compared: made up | Compared: Chintamani |
|---|---|---|---|---|---|
| 238 | Area of an uploaded site | [overlaps](../../../native/overlaps/README.md) | proved with a difference | 300 sites | 2,676 water bodies and 114 watersheds in the place of sites |
| 294 | Length of rivers, area of waters | [recharge](../../../native/recharge/README.md) section 2, overlaps | partly | 528 lengths in 220 watersheds; 169 areas in 60 | 434 lengths, with roads for rivers; 1,098 areas |
| 255 | Areas of restoration classes | [class_areas](../../../native/class_areas/README.md) | proved with a difference | 2,640 areas on 220 maps | 456 areas, with another map |
| 340 | Cropping intensity | class_areas | proved with a difference | 1,556 values | 1,026 values |
| 299 | Mean land use of a tehsil | [village_records](../../../native/village_records/README.md) section 6 | partly | 1,760 means in 220 tehsils | 8 means over 114 watersheds |
| 301 | Land cover of a whole watershed | village_records section 6 | proved with a difference | 1,389 weighted, 5,556 sums | 114 weighted, 456 sums |
| 317 | Matched area and incidence | village_records section 6 | partly | 1,019 incidences in 220 tehsils | 9 years, 114 watersheds |
| 323 | Scores of the sections of a village | village_records section 6 | proved with a difference | 6,580 scores, 2,190 means | none: no survey here |
| 325 | Watershed of a settlement and a well | [places](../../../native/places/README.md) section 4, [zones](../../../native/zones/README.md) section 4 | partly | 535 settlements, 732 wells, 240 plans | 60 and 400 points, 20 plans |
| 297 | Type of rainfall | [watershed_texts](../../../native/watershed_texts/README.md) section 12 | open until it is reviewed | 300 values | 114 means, 912 years |
| 300 | Advice on land use | watershed_texts sections 12 and 8 | open until it is reviewed | 785 watersheds, 3 texts each | 114 watersheds, 3 texts each |

"Proved with a difference" means that the program gives the figure from the inputs named below, and that its answer differs from CoRE Stack's in the cases listed. "Partly" means that a step between the inputs and the answer is in no proof. In all entries the reading of the files (KML, GeoJSON, GeoTIFF, Excel, database) and the scaling of decimals to whole numbers are done by the scripts and trusted. The rounding of the code to 2, 4 or 8 decimals is not imitated: the numbers are compared within half of the last decimal.

To run them again, from the root of the repository, with the programs built:

```
. .tools/kept/scripts/places_env.sh
$PY experiments/coverage/leftovers/run_overlaps.py SCRATCH          # 238, 294
$PY experiments/coverage/leftovers/run_recharge.py SCRATCH          # 294
$PY experiments/coverage/leftovers/run_class_areas.py SCRATCH       # 255, 340
PYTHONPATH="$PYTHONPATH:FOLDER_OF_PYMANNKENDALL" $PY experiments/coverage/leftovers/run_village_records.py SCRATCH    # 299, 301, 317, 323
$PY experiments/coverage/leftovers/run_places.py SCRATCH            # 325
$PY experiments/coverage/leftovers/run_watershed_texts.py SCRATCH   # 297, 300
```

`SCRATCH` is any folder for files in between. Each takes from 10 seconds to 80. What they share is in [base.py](base.py). The sheets of Chintamani are made by CoRE Stack's own writers from the published layers.

## 238, area of an uploaded site

**Question.** What is the area in hectares of the polygon in a KML file? A file that cannot be read is skipped.

**Call.** `native/build/overlaps_proof/run FILE`, with the corners as decimals of a degree; the area is the figure `area`. Outside: reading the KML, and cm² to hectares.

**Run.** 250 sites went through `combine_kmls`: the areas agree within 9.6e-5 of their size. 50 sites in two pieces were compared with the formula of the code alone, because `combine_kmls` loses them (#330): within 4.3e-5. Water bodies agree within 2.0e-5, watersheds within 2.3e-6. The program takes one size of a square degree for each strip of 0.01 degree of latitude. With that taken out, sites inside one strip agree within 7.3e-6.

**Control.** One corner moved by 0.00001 degree, about 1 m: seen in 244 of 250 sites.

**Differences.**
- Two corners exchanged, so that the outline crosses itself: code 0 ha, program 2.395 ha (#1020). The program follows the rule.
- Two pieces that overlap by half: code 9.58 ha, program 7.19 ha. The program counts the land once.
- A line there and back: code 0 ha, the program refuses it. A site at 61 degrees north: code 2.41 ha, the program refuses it.

**Verdict: proved with a difference**, because the figure comes from the corners in one call, and only reading and a unit are outside.

## 294, length of rivers and area of waters in a watershed

**Question.** How many metres of each named river, and how many square metres of each forest, lake or reservoir, lie inside a watershed? A river without a name is in no line of the code.

**Call.** Lengths: `recharge`, section 2, with the outline, the lines, a number from 1 to 11 for each name, and the metres for a degree in both directions (`kx`, `ky`). Areas: `overlaps`, figure `shares`. Outside: the names become numbers by a script, a watershed with more than 11 names needs several runs, and `kx` and `ky` are copied from an answer of `native/zones`.

**Run.** The code measures in EPSG:3857, where lengths are too long by 1/cos(latitude) and areas by its square (#35). With this factor taken out, 528 lengths agree within 0.0063 and 169 areas within 0.0065 of their size; the rest comes from the shape of the earth. The same functions on an equal-area map agree within 3.5e-5 for areas, and on a flat map around the centre within 2.4e-4 for lengths. In Chintamani: 1,098 areas within 2.0e-5, and 434 lengths within 4.8e-4. Both sides found the same rivers and polygons in every watershed. There are no river lines here, so roads with made-up names were used.

**Control.** `kx` longer by 1 km changes the lengths. The areas have no control of their own in this entry; that of 238 uses the same program.

**Differences.**
- The factor above. The program follows the rule "metres".
- A river on the east side of a watershed: code 1,142.5 m, program 0 m, because the program gives a border to the watershed in the east or north. On the west side: code 1,142.5 m, program 1,106.3 m. The code counts such a river in both watersheds. The entry has no rule for it.
- Rivers without a name: the program gives their length as "other", 386 km in Chintamani with the roads.
- River polygons are measured by the code along both banks (#429). They were not compared.

**Verdict: partly**, because the grouping by name and the two scales are steps between programs that no proof covers.

## 255, areas of the restoration classes

**Question.** How many hectares of a watershed are class 0, 1, 2 and 3 of the restoration map? A missing pixel counts nowhere.

**Call.** `native/build/class_areas_proof/run HEADER PIXELS`, with a table that asks for four classes. As in the entries counted before, the watershed of each pixel ([outline](../../../native/outline/README.md)) and the area of each pixel ([ground](../../../native/ground/README.md)) are inputs.

**Run.** On 220 maps 1,692 areas agree within 0.0000001 ha when the program gets the pixel areas of the code. The restoration map is not here. The land cover of Chintamani in 2017 stood for it (class modulo 5, with 4 as missing): 456 areas agree within 0.000017 ha.

**Control.** Class 2 asked for as 7: seen in the 114 figures of that class.

**Differences.**
- The code takes the areas of pixels on a sphere (#155). With those of the ellipsoid the two differ by up to 0.64 percent. The program follows the rule with the ellipsoid.
- A watershed without pixels, 948 figures: 0 in the code, missing here.
- The program also gives the land without a class, 8.56 percent in this map. The code does not show it.
- A pixel in two overlapping watersheds needs two runs. Chintamani has 2 such pixels.

**Verdict: proved with a difference**, because it is one more table for a rule already counted. The real map was not run.

## 340, cropping intensity

**Question.** How many crops a year grew on the land that was cropped in any year: (single + 2 double + 3 triple) / land ever cropped?

**Call.** The same program with the table of entry 118. It starts from the maps, not from areas that are given. From given areas a subtraction would be needed that is not proved.

**Run.** 713 values without gaps and 435 with gaps agree within 5e-7. In Chintamani 114 watersheds in 9 years agree within 0.00006, both with `compute_cropping_intensity` on the published areas and with the published intensity.

**Control.** The last year left out of the land ever cropped: seen in all 912 values.

**Differences.** A watershed never cropped, 408 values: 0 in the code, missing here. With gaps the program also gives the area that is open. The code does not.

**Verdict: proved with a difference**, because one call goes from the maps to the ratio.

## 299, mean land use of the slopes and plains of a tehsil

**Question.** What percent of the slopes, and of the plains, of a tehsil are shrubs, barren, trees and farmland, as a mean over the watersheds weighted by their area?

**Call.** `6 1 0 1 0 1 ...` for `village_records`: one group, strict gaps, weights. Each watershed is a row with its percent and its area. Farmland is the sum of three or four crops. That sum is a first question, and a script copies it into the second.

**Run.** 1,760 means agree within half of the fourth decimal; in 86 of them the program gives a missing value where the code gives `nan`. The 8 means of Chintamani agree too.

**Control.** The areas of two watersheds exchanged: seen in 427 of 480 means.

**Differences.**
- The code counts a watershed without slopes as one with 0 percent of everything. The script gives the program the same zeros to compare. For Chintamani this makes 0.28 percent trees on slopes; over the 5 watersheds that have slopes it is 6.88. This is fault 1 in [faults_1.md](../report_texts/faults_1.md). The rule of a mean over slopes is the second.
- On plains the code leaves out one of the crop classes (#88), and so does the comparison.
- One blank makes the mean `nan` in the code. The program can do the same or leave the watershed out.
- The weight is the area of the whole watershed on both sides, not that of its slopes.

**Verdict: partly**, because the sum of the crops is carried from one question to the next by a script. Shrubs, barren land and trees need one question only.

## 301, land cover of a whole watershed from its slopes and plains

**Question.** What percent of a watershed is barren, when the percent is known on its slopes and on its plains? A later summary in the code answers it for trees, crops, shrubs and barren land in another way.

**Call.** Section 6 with a group for each watershed. *Weighted*: five rows, one for each landform, with the percent of the landform as weight; ridges, valleys and hill slopes have 0 barren land, as in the code. *Later summary*: the sum of the percents of slopes and plains, with `gaps` = skip.

**Run.** 1,389 weighted shares and 5,556 sums on made-up sheets, 114 and 456 in Chintamani: all agree within half of the second decimal.

**Control.** The weights of slopes and plains exchanged: seen in 385 of 405.

**Differences.**
- The two sites of the code disagree with each other. The sum without weights reached 199.64 percent for four classes in made-up sheets, and 96.76 in Chintamani. If the shares are of the slopes and of the plains, as the entry says, the weighted one is right. But the layers divide by slopes and plains together (#90), and then the weighted one multiplies twice.
- The program divides by the sum of the five landforms, the code by 100. The sums in Chintamani are 99.99 to 100.01.
- No line for a watershed: 0 in the code. The script gives the program a 0 for the weighted share. In the sum it is missing (245 cases).

**Verdict: proved with a difference**, because each of the two formulas is one question. Which of them is meant is not settled by a proof.

## 317, matched area, and incidence of drought in each year

**Question.** How much of the cropped area lies in watersheds that match a pattern? And in each year, what part of the area of the watersheds with at least one indicator was in drought?

**Call.** Section 6: the matched area as a sum with a group for matched watersheds; the share and the incidence as means of 0 and 1, weighted by area. The mark of a drought year (more than 5 weeks) is from section 9 of `watershed_texts`. The marks of the pattern are taken from the code.

**Run.** 650 areas and shares, and 978 incidences, agree with `get_agri_water_drought_data` within the decimals of the code; so do the 3 and 9 figures of Chintamani. The percent in `get_fishery_water_potential_data`, a second place with the same formula, agrees in 221 of 221.

**Control.** The weights left out: for a year of Chintamani 0.1000 and not 0.0964.

**Differences.** Where no watershed has an indicator, or their area is 0, the code gives 0.0 and the program a missing value: 41 years. The code uses "more than 5 weeks" here and "5 or more" elsewhere (#218).

**Verdict: partly**, because the marks and the choice of the watersheds are carried in by a script, and the program for the marks is not reviewed yet.

## 323, scores of the sections of a village

**Question.** What is the mean of the scores of the topics of a section, and the mean of that over the villages of a tehsil? Scores go from 0 to 1. A topic without a column counts as 0.

**Call.** Section 6 with equal weights: a group for each village, and for the tehsil one group with all topics of all villages. The second equals the mean of the means, as each village has the same number of topics.

**Run.** 220 made-up tehsils with all functions of the sections and `get_block_development_data`: 6,580 scores and 2,190 means agree. There is no survey of Chintamani here, so nothing real was run.

**Control.** The first topic left out: seen in 2,043 of 2,190.

**Differences.**
- A topic without a column, or a village without a line of distances (finance, #659), is 0 in the code. The script gives the program this 0. With `skip` the program would leave it out.
- A blank makes `nan` in the code (#119) and a missing value here. The catalogue says that it counts as 0; that holds only for a missing column. For 0.5, blank and 0.12: `nan` in the code, missing with `strict`, 0.31 with `skip`.
- A tehsil without villages: 0.33 in the code, no group here. The program follows the rule of a mean.
- The scores for schools and for public works come from other entries and are taken from the code. That an exact 0 is drawn as 0.1 is no part of the program.

**Verdict: proved with a difference**, for scores that are given; each mean is one question.

## 325, watershed of a settlement and of a well, and the centre of a plan

**Question.** In which watershed is each settlement (the first that touches it), and each well or water body (only among the watersheds of the settlements)? What is the centre of those watersheds, in degrees? No match gives `N/A`.

**Call.** `places`, section 4, with `first` for settlements; the same with `largest` for wells, over the watersheds in the first answer; `zones` for the centre, with these watersheds as parts of one outline. Outside: a script picks the watersheds between the three calls.

**Run.** 240 made-up plans with points on sides and corners, holes and watersheds in two parts: all 535 settlements agree, all 431 wells that are not on a border, and the centres within the 8 decimals of the code. In Chintamani the positions of public works stood for settlements and wells: 60, 400 and 20 plans agree, and so do the centres of all 114 watersheds.

**Control.** The list of watersheds turned round: seen in 25 of 175 settlements.

**Differences.**
- A well exactly on a border: `N/A` in the code, the watershed in the east or north here. This is so for 52 of 301 such wells; for the other 249 the program finds no watershed in the list either. The entry gives no rule; the settlement on the same border does get a watershed in the code.
- A well in a watershed without a settlement: `N/A` in the code (#112). The program does the same with the short list, and gives the watershed with the whole list.
- A settlement without a position: `TypeError` in the code (#417), the state "no place" here.
- Watersheds that overlap: the code takes the union, `zones` counts the shared land twice. For a small one inside a large one the centre is 78.01 and 78.010545.

**Verdict: partly**, because the choice of the watersheds between the calls is in no proof. The watershed of a settlement alone is one call.

## 297, type of rainfall

**Question.** Which of five classes has a mean annual rainfall in mm: below 740, 960, 1200, 1620, or more?

**Call.** `watershed_texts`, section 12, with five patterns of one or two conditions and `unknown` = open. The class is the pattern that holds. The name of the class and the mean over the years are outside; the mean is an input of this entry.

**Run.** 288 made-up values, a third of them at a limit or 0.01 mm beside it, and 1,026 of Chintamani: all agree.

**Control.** The limit 960 changed to 900: seen in 24 of 171.

**Differences.** A missing value is "Very high" in the code, and has no known class here. The program follows the rule. Nothing in CoRE Stack calls the function. The catalogue asks whether its first two names, "Semi-arid" below 740 and "Arid" above, are exchanged; the comparison keeps them.

**Verdict: open** until `watershed_texts` has its two reviews. No step is missing then.

## 300, advice on land use

**Question.** Which of three texts does a watershed get: trees on slopes above 15 percent, shrubs on slopes above 10, farmland on plains above 15 where the watershed is not hilly?

**Call.** Section 12 with three patterns and `unknown` = fails. Farmland is the sum of three crops from section 8, copied by a script.

**Run.** 785 made-up watersheds, 233 with a missing figure, and 114 of Chintamani: all three texts agree.

**Control.** 15 percent of trees changed to 14: seen in 322 of 785.

**Differences.**
- Farmland of exactly 15 percent: the code goes from percent to hectares and back, and the result can be a little above 15. In 400 such watersheds it gave the advice 99 times, the program never. With 7 percent single crop and 8 percent double crop on 1 ha the code gives it. The program follows the rule "above 15".
- A watershed without a landform is treated as plains by the code, and gets the advice for plains (close to #965). The program gives none with `fails`, and "unknown" with `open`.
- The catalogue says "farmland on slope". The code tests farmland on plains.

**Verdict: open** until `watershed_texts` has its two reviews. It would then be partly, because of the sum that a script copies.

## Beside the eleven

`create_table_village_brief` in `dpr/gen_dpr.py` joins settlements and watersheds to one text and takes it apart again at `: ` and `; `. A settlement called "Ward 2: North" makes the centre of the plan "Not available", and one called "North; South" stops it with an `IndexError`. Only `create_dpr_document` leads there, and nothing calls that at this revision.
