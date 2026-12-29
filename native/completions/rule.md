# The last step of eight calculations

Each rule starts from the inputs of a proved program and ends at the figure that CoRE Stack gives out. The numbers of the entries are those of `reference/catalogue/catalogue.json`, from 0. File and line numbers are those of the CoRE Stack checkout. All numbers are whole numbers. "Refused" means that there is no figure at all. A CHOICE is for the team: we took one answer, and another one is possible.

## Common to 106, 116 and 58: area from the land cover map

A map is a rectangle of values: -1 outside the watershed, 1 to 13 a class of land, and 0 or 14 and more for a pixel inside without data. All pixels of a row have one ground area, from 1 to 2,000,000,000 square centimetres.

Refused: rows of different lengths, more than 40,000 rows or columns, a value below -1, a number of ground areas that is not the number of rows, or a ground area outside its range. An empty map has the area 0.

## 106 lulc-class-area: trees

CoRE Stack: `computing/lulc/lulc_vector.py` 142-179, `computing/lulc/lulc_vector_local.py` 26-39 and 103-117, `computing/local_compute_helper.py` 1079-1114.

1. The area of trees is the ground area of all pixels with the class 6 (trees) or 13 (plantation).
2. Unit: whole square centimetres, and square metres to the nearest, a half going up. A square metre is a ten-thousandth of a hectare, the unit of CoRE Stack.
3. The area inside without data is given beside it, in square centimetres. It is part of no class.

CHOICE: pixels without data do not stop the figure, as in CoRE Stack, but their area is said. CoRE Stack does not say it, so a watershed without any data has 0 ha of trees there.

CHOICE: a pixel counts whole or not at all, by the map. Earth Engine weights a pixel that the boundary cuts by the part inside, so its area differs at the edge. This holds for 116 too.

Examples (one row, 9,000,000 cm2 for a pixel of 30 m, unless said):

| Map | cm2 | m2 | without data, cm2 |
|---|---|---|---|
| 6 13 1 10 11 | 18,000,000 | 1,800 | 0 |
| 6 0 14 -1 | 9,000,000 | 900 | 18,000,000 |
| 6 in one row, 13 in the next, with 9,000,000 and 9,000,400 | 18,000,400 | 1,800 | 0 |
| 13, pixel of 5,000 cm2 | 5,000 | 1 | 0 |
| 13, pixel of 4,999 cm2 | 4,999 | 0 | 0 |
| 1 1 | 0 | 0 | 0 |
| -2 | refused | | |
| 6, pixel of 0 cm2 | refused | | |

## 116 cropped-area-by-season-count: single cropped area

CoRE Stack: `computing/cropping_intensity/cropping_intensity.py` 214-255, `cropping_intensity_local.py` 33-44 and 75-98.

As 106, with the classes 8 (one crop, in kharif) and 9 (one crop, in another season). Classes 10 and 11 have two and three crops and do not count. The double and the triple cropped area are single classes, which `native/areas` already gives.

Examples: those of 106 with 8 for 6 and 9 for 13.

## 58 kharif-area-sown-percent

CoRE Stack: `computing/drought/generate_layers.py` 746-799 (Earth Engine), `computing/drought/local/cropland.py` 165-187 and `mws.py` 642-649 (local). The two differ in the denominator and in the classes:

| | Divides by | Severe | Moderate |
|---|---|---|---|
| Earth Engine (`generate_layers.py` 1105-1115) | the land that had a crop in kharif in any year from the first to this one | up to 33.3 percent | up to 50 |
| local (`drought/local/rules.py` 48-52) | the mean share of 2017 to 2024 | up to 75 | below 85 |

This rule has the denominator and the classes of the local code, and not its way of counting. The local code counts the 10 m cells of the land cover in pixels of 500 m, takes shares of the cells with data, and stores the usual share rounded to a ten-thousandth. Here areas of the pixels of the map are added and nothing is rounded before the percent.

Input: one map for each year from 2017 on, at least eight, the ground areas, and the place of the season among the years.

The pixels that are compared follow [the rule for the area sown](../source/AREA_SOWN.md), which the drought pipelines have too.

1. A pixel has data in a year when its value is 1 to 13. The common land of the season is all pixels with data in each of the first eight years and in the year of the season.
2. The land sown in a year is the ground area of the pixels of the common land with class 8, 10 or 11 in that year.
3. The usual land is the mean of the first eight years, on the same common land. So it can differ from season to season.
4. The percent is the land of the season in percent of the usual land. It is given in hundredths of a percent, rounded down. It can be more than 100.
5. The class of drought follows from the exact areas: severe (2) up to 75 percent, moderate (1) below 85, none (0) from 85 on.
6. No percent, with one reason, looked for in this order:
   - `no common land` when the common land has no area. Then both areas are missing;
   - `large` with the place of a year, from 0, when more than 5,000 square kilometres of the common land are sown in it. The years are looked at in order, the first eight and then the season when it is a later one, and the first such year is given;
   - `never` when the usual land is 0.
7. Beside each answer stand the area of the common land and that of all land: the pixels inside in the year of the season, with data or without. With `large` and `never` these are given too, and the area sown and the usual area are not. A watershed without a pixel has no common land, and both areas are 0. There is no least share of common land.
8. Refused: fewer than eight maps, a season that is not among them, a map that 106 refuses, or two maps that do not have the same pixels outside. This holds for all maps, also for one of a later year that is not the season. Other than that, such a year has no influence.

What two of the reasons mean on the common land:

- `never`: no pixel of the common land has a crop in kharif in any of the eight years. Land outside the common land may have had one. This follows from the rule: the usual area is taken on the common land alone, and when it is 0 it is known but has no percent.
- `large`: an area that the percent is made of is too large. Only land that is compared counts, so a watershed with more than 5,000 square kilometres sown has a percent when its common land has no more. That it is measured on the common land follows from the rule, as no other area is in the percent. That there is a limit does not follow from it: the limit is ours, so that the percent fits a machine number, and CoRE Stack has none.

CHOICE: the denominator and the classes, as said above. CHOICE: only the common land is compared. The local code takes the share of the pixels with data in each year, so its two sides can be of different pixels. CHOICE: the limit of 5,000 square kilometres, and that it comes before `never`. CHOICE: the eight years are fixed, so the season can be one of them. CHOICE: 75 percent exactly is severe and 85 percent exactly is none, as in the rule of the drought pipeline.

Examples (pixels of 100 cm2; "8 years of" gives the usual map; the last column is common land of all land, in cm2):

| 8 years of | Season | Answer | Common, all |
|---|---|---|---|
| 8 10 11 8 | 8 8 8 9 | 300 of 400 cm2: 75.00, class 2 | 400, 400 |
| twenty 8 | seventeen 8, three 7 | 85.00, class 0 | 2,000, 2,000 |
| twenty 8 | sixteen 8, four 7 | 80.00, class 1 | 2,000, 2,000 |
| 8 8 8 | 8 7 7 | 33.33, class 2 | 300, 300 |
| 8 7 7 7 | 8 8 8 7 | 300.00, class 0 | 400, 400 |
| 9 | 8 | never | 100, 100 |
| 8 8 | 8 0 | 100.00, class 0 | 100, 200 |
| 9 | 0 | no common land, and not never | 0, 100 |
| 0 in the first year, then seven years 8 | 0 | no common land | 0, 100 |
| 25,001 pixels of 2,000,000,000 cm2 with 8, and one with 0 | the same | large 0 | 50,002,000,000,000, 50,004,000,000,000 |
| 25,001 pixels of 2,000,000,000 cm2 with 8, the last with 0 in the second year | the same as the first year | 100.00, class 0 | 50,000,000,000,000, 50,002,000,000,000 |
| seven years only | | refused | |
| seven years 8 8, one 8 -1 | | refused: not the same pixels outside | |

The tables of [`AREA_SOWN.md`](../source/AREA_SOWN.md), as percents. Areas are in the unit of the tables:

| Table | Season | Sown of usual | Percent, class | Common, all |
|---|---|---|---|---|
| No pixel is missing | 2017 | 200 of 175 | 114.28, 0 | 250, 250 |
| | 2019 | 100 of 175 | 57.14, 2 | 250, 250 |
| | 2025 | 100 of 175 | 57.14, 2 | 250, 250 |
| Missing in one of the eight years | 2017 | 100 of 100 | 100.00, 0 | 150, 250 |
| | 2025 | 0 of 100 | 0.00, 2 | 150, 250 |
| | 2026 | 100 of 100 | 100.00, 0 | 150, 250 |
| Missing only in the year of the season | 2018 | 200 of 175 | 114.28, 0 | 250, 250 |
| | 2025 | 100 of 100 | 100.00, 0 | 150, 250 |
| | 2026 | 200 of 175 | 114.28, 0 | 250, 250 |
| The season is one of the eight | 2020 | 0 of 87.5 | 0.00, 2 | 100, 180 |
| | 2021 | 100 of 87.5 | 114.28, 0 | 100, 180 |
| No common land | 2018, 2025 | missing | no common land | 0, 180 |
| Common land without a crop in kharif | 2025 | 100 of 0 | never | 100, 180 |
| | 2026 | 0 of 0 | never | 100, 180 |

## 7 scs-curve-number-lookup

CoRE Stack: `computing/mws/run_off.py` 197-203 and 230-276 (Earth Engine), `computing/hydrology_gpu/algorithms/runoff.py` 252-271 (GPU), and `computing/hydrology_gpu/lulc_mapping.py` 97-137, which gives the yearly map its covers.

Input: a cover and a soil. The cover is a label of Dynamic World, or a class of the yearly map with a season. The soil is a code of the soil map: 1 to 4 for A to D, 11 to 14 for the same groups with high ground water, 0 for no code.

1. The number for average ground, of a slope of 5 percent:

| Cover | A | B | C | D |
|---|---|---|---|---|
| trees | 30 | 55 | 70 | 77 |
| grass, shrub | 39 | 61 | 74 | 80 |
| bare | 49 | 69 | 79 | 84 |
| crops | 64 | 75 | 82 | 85 |
| built-up | 82 | 88 | 91 | 93 |

   A class of the yearly map has this cover in kharif (July to October), rabi (November to February) and summer (March to June). Classes 1 to 13 have the same cover in `lulc_mapping.py`:

| Class | Kharif | Rabi | Summer |
|---|---|---|---|
| 1 built-up | built-up | built-up | built-up |
| 2, 3, 4 water in one, two, three seasons | water | water | water |
| 5 cropland, season not known | shrub | shrub | shrub |
| 6 trees, 13 plantation | trees | trees | trees |
| 7 bare | bare | bare | bare |
| 8 one crop, in kharif | crops | shrub | shrub |
| 9 one crop, in another season | shrub | crops | shrub |
| 10 two crops | crops | crops | shrub |
| 11 three crops | crops | crops | crops |
| 12 shrub | shrub | shrub | shrub |
| any other | none | none | none |

2. Codes 11 to 14 count as A to D, and code 0 as D, as the runoff stage has it.
3. Water and flooded land. A curve number n says that the ground retains 25,400 / n - 254 mm. CoRE Stack has 0 there, which would be a retention without an end; in its code 0 stands for "no runoff", and the same 0 stands for a missing soil or cover. The runoff stage has a switch. When the rain on water runs off, water retains nothing, and the number for that is 100. When water holds all rain, no curve number says so, and the answer is `holds all` and not a number.
4. No number: `no season` for a season that is not 0 (kharif), 1 (rabi) or 2 (summer), `no cover` for snow (8) and every other label or class, `no group` for another code of the soil. They are looked at in this order.
5. The runoff stage does not read these numbers but a table of retentions made from them. The program reads that table as well, for the two bins of slope that meet at 5 percent, and gives the number only when it is the one whole number that lies between the two. Otherwise it answers `differs`.
6. For many units at once (`units`) the answers are numbers: the curve number, 0 for water that holds all rain, and -1 for every other reason. Refused: a season that there is not, or lists of classes and of soils with different lengths.

CHOICE: 100 or `holds all` for water; it follows the switch of the runoff stage. CHOICE: soil without a code counts as D, the group with the most runoff. The Earth Engine code gives it 0 and so no runoff. CHOICE: codes 11 to 14 as if drained, A to D, as Earth Engine has them; the GPU code counts them all as D. CHOICE: another code of the soil has no group; Earth Engine gives it 0, and the GPU code counts every code above 4 as D. CHOICE: snow has no number; Earth Engine gives it 0, and the GPU code counts it as bare ground. CHOICE: any other label or class has no number. In the GPU code a label above 7 is bare ground and one below 0 is water, and a class of the yearly map that is not 1 to 13, the background 0 among them, is shrub.

Examples: trees on A 30; crops on B 75; built-up land on code 14 is 93; grass on code 0 is 80; water on A is 100 when its rain runs off and `holds all` when not; snow `no cover`; crops on code 5 `no group`; class 8 (one crop, in kharif) on B is 75 in kharif and 61, as shrub, in rabi; the same class in season 3 `no season`.

## 193 deforestation-density-map

CoRE Stack: `computing/forest_additionality/AllocationTool.py` 145-164 and 210-228.

Input: that of `native/deforestation`: for each pixel inside or outside, a division from 0 to 999, forest or not or not known in three years, and the distance from the edge of the forest in each year. The classes of distance, the regions and the rates are those of `experiments/pipelines/D/rule.md`, sections 4 to 6. A region is a class of distance in a division. A pixel has 25 m by 25 m, which is 625,000,000 square millimetres.

There are two stages. The test learns from the first to the second year and predicts from the second. The application learns from the first to the third year and predicts from the third. Each gives two maps, before anything is adjusted to an amount.

1. Fitted: a pixel with forest at the start and a known state at the end has the density of its own region: 625,000,000 times the lost pixels by the counted pixels of the region.
2. Predicted: a pixel with forest at the start of the prediction has the density of the region in which it is then. When that region has no counted pixels, the rate of its class counts; when the class has none, the rate of another class, as the input `gap` says (0 none, 1 the nearest and of two the upper one, 2 the next one up, and the next one down when there is none).
3. Unit: whole square millimetres for a pixel, rounded down. 10,000,000,000 are a hectare.
4. A pixel without forest has 0. A pixel outside or with a state that is not known has -1. In the predicted map a pixel whose region has no rate has -2.
5. No map: `refused` when `native/deforestation` refuses the input, and `no classes` when no forest was lost between the first and the third year. That a later stage cannot give out the amount does not stop these maps.

CHOICE: -2 where there is no rate. CoRE Stack takes the row of the table where the region would stand, which is another region, or fails. CHOICE: the rate of the class for a region without counted pixels. CoRE Stack works out a rate for such regions (`AllocationTool.py` 484-540) and writes it to a file with `_adjusted_for_prediction` in its name, but the prediction reads the table without it (known, issue 237). CHOICE: -1 for "outside" and "not known", and 0 for "no forest"; CoRE Stack gives 0 to every pixel with the region number 0. CHOICE: the area of a pixel is fixed at 25 m by 25 m, as in all of `native/deforestation`; CoRE Stack takes it from the raster.

Examples (distance 30 m, so the threshold is 42 m; division 1; gap 0):

| Pixels | Test, fitted and predicted | Application, fitted and predicted |
|---|---|---|
| lost by year 2; stays; lost by year 3; outside | 208,333,333 three times, -1; 0, 208,333,333 twice, -1 | 416,666,666 three times, -1; 0, 416,666,666, 0, -1 |
| lost by year 2; not known in year 2, forest in year 3; never forest | 625,000,000, -1, 0; 0, -1, 0 | 312,500,000 twice, 0; 0, 312,500,000, 0 |
| lost; stays; not known in year 1 and then forest in division 2 | the third predicted 312,500,000, the rate of the class | the same |
| lost; stays; not known in year 1 and then forest at 100 m | the third predicted -2 | the same |
| the same with gap 1 | the third predicted 312,500,000 | the same |
| nothing lost | no classes | |
| forest at a distance of 24 m | refused | |

## 203 distance-to-target-value

CoRE Stack: `compute_distance` in `computing/forest_additionality/GEE_Manager.py` 885-915. We found no call of it in the checkout.

Input: a map, the value that is looked for, the value that stands for no data if there is one, and the width of a pixel in millimetres, from 1 to 1,000,000. With a width in another unit, the distances are in thousandths of that unit.

1. A target is a pixel with the value. A pixel without data is never a target, even when the two values are the same.
2. The distance of a pixel is the length from its centre to that of the nearest target, for square pixels.
3. Unit and error: whole millimetres, rounded down. So the exact distance is at least the number and less than the number plus 1. A target has 0.
4. A pixel without data has a distance as any other. When the map has no target, every pixel has -1.
5. Refused: rows of different lengths, more than 1,000,000 rows or columns, or a width outside its range.

CHOICE: -1 without a target; CoRE Stack does not look at this case. CHOICE: pixels are squares of the given width. CoRE Stack takes the width of the raster for both directions as well; for a map in degrees that is not a length. CHOICE: in CoRE Stack the target 0 can also be the value for no data. Here one has to say so.

Examples (pixels of 30 m):

| Map | Target | Distances in mm |
|---|---|---|
| 0 9 9 9 | 0 | 0 30,000 60,000 90,000 |
| 0 9 / 9 9 | 0 | 0 30,000 / 30,000 42,426 |
| 1 9 9 9 1 | 1 | 0 30,000 60,000 30,000 0 |
| 9 9 | 5 | -1 -1 |
| 0 9, 0 is no data | 0 | -1 -1 |
| 0 9 1, 0 is no data | 1 | 60,000 30,000 0 |
| 0, width 0 | 0 | refused |

## 222 distance-to-feature-raster

CoRE Stack: `computing/plantation/site_suitability_raster.py` 493-532, `computing/plantation/utils/site_properties.py` 76-114.

Input: a feature and the ground area of a pixel of each row, from 1 to 2,000,000,000 square centimetres. The feature is one of

- roads: a map with 1 where there is a road;
- drainage: a map of Strahler orders;
- settlements: the land cover maps of three years, and what holds in a tie.

1. Marked are the pixels with 1; the pixels of the orders 3 to 7; or the pixels whose most frequent class in the three years is 1, built-up. A year without a class from 1 to 13 has no vote. When every class has one vote, the lowest class holds, or the latest, or none.
2. The width of a pixel is the root of its ground area. The distance is the length to the nearest marked pixel, with the width in the row of the pixel that asks, in both directions.
3. Unit and error: as in 203, whole millimetres rounded down. The two roots of CoRE Stack are one root here, of the product, so there is one rounding.
4. -1 everywhere when no pixel is marked.
5. Refused: as in 203, with the ground area for the width, or maps of different shapes, or not three years.

CHOICE: the tie. Earth Engine does not say which class it takes. CHOICE: three years. The raster code takes all years of the request (`site_suitability_raster.py` 513-526), whatever their number. Its caller asks for the last three (`site_suitability_vector.py` 92), and so do the distances of the sites (285). CHOICE: a year without a class from 1 to 13 has no vote. In CoRE Stack only a pixel that the image masks has none; a value 0, where it is not masked, votes as any other class. CHOICE: the search goes over the whole map. CoRE Stack gives no neighbourhood, so Earth Engine looks 256 pixels far; what it gives beyond is not known. CHOICE: the maps are taken as they are given. The raster code clips the land cover to the region (`site_suitability_raster.py` 522), so it does not see settlements outside; `site_properties.py` does not clip. CHOICE: roads are given as a map with 1. How a line becomes pixels is not part of this rule.

Examples (pixels of 1,000,000 cm2, 10 m, unless said):

| Feature | Map | Distances in mm |
|---|---|---|
| roads | 1 0 2 -1 | 0 10,000 20,000 30,000 |
| roads, rows of 1,000,000 and 4,000,000 cm2 | 1 0 / 0 0 | 0 10,000 / 20,000 28,284 |
| roads, pixel of 2 cm2 | 1 0 | 0 14 |
| roads | 0 0 | -1 -1 |
| drainage | 2 3 0 7 8 | 10,000 0 10,000 0 10,000 |
| settlements, years 1 1 1 1 6 / 1 6 0 6 1 / 6 1 0 8 6, lowest | | 0 0 0 0 10,000 |
| the same, latest or none | | 0 0 0 10,000 20,000 |
| roads, pixel of 0 cm2 | 1 0 | refused |

## 121 standardised-tpi

CoRE Stack: `computing/terrain_descriptor/terrain_utils.py` 14-58, `terrain_clusters.py` 63-107, `computing/lulc_X_terrain/terrain_classifier.py` 15-49.

Input: that of `native/landforms`: heights in centimetres, the zone, the size of a pixel in each row, two rings, and whether the rings see only the zone. The rings of CoRE Stack have the pixels at a distance of more than 5 and up to 10, and of more than 62 and up to 67, and it looks only at the zone.

1. The position of a pixel is its height less the mean height on the ring, in ten-thousandths of a centimetre to the nearest.
2. The index is 100 times the distance of the position from the mean of all positions of the zone, in standard deviations, plus a half. The deviation is that of all positions, divided by their number and not by one less.
3. Unit and error: thousandths, rounded down. The only other rounding is that of the position. The half is that of CoRE Stack, which adds it but does not round afterwards.
4. No index (-1,000,000,000,000): outside the zone, without a height, without a height on the ring, or when no position differs from another.
5. Refused, with two empty maps: maps of different shapes, or a pixel with a width or a height of 0 or less.

CHOICE: no index when all positions are equal. CoRE Stack divides by 0 there. The landforms put such a pixel in the middle, as if it had the index 0.5. CHOICE: the deviation by the number of positions, as Earth Engine has it. CHOICE: every pixel of the zone counts once and at full size. Earth Engine weights pixels that the boundary cuts, and two of the three places (`terrain_utils.py`, `terrain_classifier.py`) set `bestEffort`, which lets it take larger pixels in a large region.

Examples (one row, small ring the two neighbours):

| Heights in cm | Index |
|---|---|
| 0 100 | -99.500 100.500 |
| 0 0 100 0 0 | 0.500 -90.788 183.074 -90.788 0.500 |
| the same, ring at a distance of 2 | -106.405 27.226 160.856 27.226 -106.405 |
| 7 7 7 | none |
| 0 100 and no height | -99.500 100.500 none |
| 0 100 900, the last outside, rings see the zone | -99.500 100.500 none |
| the same, rings see all | 100.500 -99.500 none |
| a pixel of width 0 | refused |
