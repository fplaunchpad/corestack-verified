# From files to crops, drought, runoff and balance

One contract for one watershed. It goes from the numbers of the files to the figures, and names no map, window or layer of the program. The contract is `right` in [source_spec.ml](source_spec.ml), and [source_kernel.ml](source_kernel.ml) has `run : input -> {a | right input a}`.

```sh
bash native/source/whole/build.sh                                  # proofs and program, 40 s
native/build/source_whole/edges                                    # input at the limits, and input to refuse
native/build/source_whole/edges many                               # more than 1,000,000 kinds of land, 9 s
.tools/venv/bin/python native/source/whole/test.py                 # Chintamani and 600 made-up inputs, 60 s
.tools/venv/bin/python native/source/whole/breaks.py               # planted mistakes, 10 min; needs test.py first
```

`run figures` in [run.ml](run.ml) takes the GeoTIFF of each year, the shapefile, the parts of soil and slope that [prepare.py](prepare.py) puts together, and the arrays of [reference/inputs](../../../reference/inputs).

## What the contract says

**Input.** The outline and all grids as numbers m · 2^e or n / d. The bytes of the land cover maps with their years. Soil codes and slopes, each on its own grid. The first slope and the gradient of each bin. The ground area of a pixel for each row. Daily rain, evapotranspiration of each fortnight and the weather of the seasons.

**A pixel** is a row and a column of the grid of the maps.

- It is inside when its centre is inside the outline.
- Its class is the byte in the same row and column of the map. A pixel inside but beyond the map has no data.
- Its soil and slope are the cell that its centre is in. A centre on a line between two cells takes the eastern or southern one. `cell_under` in [shared_whole.ml](../shared_whole.ml) says this in degrees.
- Its slope becomes the gradient of its bin, the last one that begins at the slope or below.
- Its ground area is that of its row. The definitions take the areas as an argument, and `right` gives them those of the input.

**Figures.** Each area is a sum over all pixels less than 10^12 rows and columns from the corner of the grid. No pixel of the outline is further away (`all_counted`). The figures are defined from these sums as in the finished pipeline. The extent is the smallest rectangle of rows and columns that holds the outline.

**Refusals.** A refusal has a reason and no figures, and the contract says that the reason is true. Good input is not refused for one of these reasons:

| Reason | It holds when |
|---|---|
| names | outline and climate have two names, or an empty one |
| numbers | a number is not a whole multiple of the unit, 1 / (9 · 2^100 · 5^20) of a degree, or a pixel has no size. Nothing is rounded |
| years | the maps are not those of 2017, 2018 and so on, 1 to 80 of them |
| frames | two maps, or maps and ground areas, are on two grids, or two maps have two sizes |
| bytes, cells | a map or a sheet has more or fewer values than it says |
| bins | the bins are not in order from 0, or one has no gradient |
| window | the outline has more than 40,000 rows or columns, or is too far away |
| area | a row of the outline has no ground area, or one that is not from 1 to 2 · 10^9 cm² |

**Missing parts.** An answer with figures has crops with drought, or the reason why not. It has both forms of the runoff with their balance, or the reason why not. The reason is true, and a part that is given has none.

| Part | Reason | It holds when |
|---|---|---|
| crops and drought | weather | there are fewer than 8 maps, or the weather is not that of these years |
| | zone | the watershed has more than 10,000 km² in this year |
| runoff and balance | days | rain, fortnights and maps do not have days that fit, or there are more than 2,800 fortnights |
| | rain | a day has more than 2 m of rain, or a number below -1 |
| | evaporation | a fortnight has more than 1 km, or a number below -1 |
| | soil, slope | this pixel of the extent is inside and has no known soil or slope. It counts also when its class is no data |
| | land | more than 200 km² have data in this year |
| | kinds | there are more than 1,000,000 kinds of land. The reason has a pixel of each |

So the runoff is only given for land with known soil and slope, and for numbers that do not overflow.

**The same in other words.** [source_meaning.ml](source_meaning.ml) says the definitions a second time and proves the two equal: 2^e by its steps, corner and centre, the order of corners, rings and parts, the area of a row, the gradient, each condition on the input, 1 July and the other seasons by months and leap years, the covers of the runoff by class and season, soil groups, and the limits of wetness and drought. [sown_meaning.ml](sown_meaning.ml) says the area sown and the usual area again by the bytes of the maps, with the eight years written out one by one. It also has the laws of the rule: land outside the common land changes no side (`only_common`), a map of a later year changes no season but its own (`other_season`), both sides are missing together and only without common land (`missing_together`), and without a gap the areas are those of whole classes (`without_gap`). [source_facts.ml](source_facts.ml) derives figures from the contract alone, for any year, day, fortnight and week: areas by class number, rain and runoff of the same day, the sums of a fortnight, which index goes where in the drought, and the area sown beside the land that it was compared on (`compared_figure`).

## What it does not say

- **An answer.** The program may stop with an error or never end, for any input. A finished stage can refuse, and when no reason can be proved the program stops. It then gives no figures. Memory can also run out, and library code can fill an array wrongly, which stops it too. Only tests find a program that does this too often.
- **Which reason comes first,** when several are true.
- **What no number shows.** The first year of the weather and the first day of the evapotranspiration are not in the input, nor are units. So rain that begins on another day than 26 June 2017, weather or ground areas of another watershed under the right name, a map with the wrong year on it, or a grid whose corner is given at the centre of a pixel are not seen.
- **The finished stages.** Not said again are the formulas for runoff, for the storage in the balance and for the shares of crops, the way in which drought classes are combined, and the limits of the index of rain. They are defined in the folders of these stages. The table of curve numbers is written by Lean, and `test.py` compares it with the curve numbers and the formula in `join/second.py`. Grass is left out: no class uses it.

## Good to know about the figures

- **Weekly and daily rain are two sources.** Drought uses the weekly rain of `weather`, runoff the daily rain of `climate`. Nothing compares them.
- **The area sown and the usual area** of a season are areas of the same pixels, its common land: those with data in each of the first 8 years and in the year of the season. The rule and its examples are in [AREA_SOWN.md](../AREA_SOWN.md). `compared` in the answer has the area of the common land and that of all land for each season. The usual area can differ from season to season. There is no least share of land that has to be compared: a season with one pixel of common land has both areas.
- **Two means.** The runoff is the mean over the land with data. The balance subtracts it from the rain over the whole watershed.

## Still given

- **Ground area of a pixel.** `run.ml` works it out in floating point, as `areas/run.ml` does. [native/source/grounded](../grounded) works it out with a proof.
- **Bins of slope.** `prepare.py` works out the 100 numbers from 1 - exp(-13.86 tan s). The proof takes them as data. They are the same middles as in `reference/inputs`.
- **Slope.** The slopes come from Earth Engine, in hundredths of a degree. They are not worked out from elevation.
- **Drought indices.** They are in `climate.weather`. [native/source/season](../season) works them out.
- Reading files, taking floats apart, the order of rows in the arrays of `reference/inputs`, and writing. `Outline_map` trusts that string functions are total.

## Tests

- **Chintamani.** All 1,283,526 figures equal those of the finished pipeline: 6,156 of crops, 50,274 of drought, 746,928 days of runoff and 480,168 numbers of the balance. No pixel is without data there, so the common land is all land in each season.
- **Published layer.** The weekly drought classes differ in 25 of 21,619 weeks. These are the 25 of [native/web](../../web/README.md), which explains 13 of them, and not the other 12. The sown land differs by 0.36 points in the median and 4.99 at most, because the project counts whole cells of 500 m.
- **Made-up input.** 3,000 inputs with 14,088,708 figures, none different. In 8,505 seasons the common land is a part of the land and not all of it. They have holes, several and overlapping parts, corners and cell lines on centres, pixels beyond the maps, missing data, 1 to 16 years, and grids of soil and slope that end too early. The pixels are counted in fractions in Python, and the figures come from `join/second.py`, with the area sown from `../../whole/area_sown.py`. The reasons are compared too: 382 have no area for a row, 405 no crops and 717 no water. The weeks of drought are 352,878 of class 0, 120,212 of class 1, 158,619 of class 2 and 29,341 of class 3. The examples of [AREA_SOWN.md](../AREA_SOWN.md), those of 2026 too, run through the built program as well.
- **Data for Vox.** The 6,060 retentions of the table that a class uses are those of the second program, and `prepare.py` keeps a soil cell without a code as missing.
- **Edge cases.** 85, among them seasons to 2096, drought of 5,056.2 and of 10,000 km2, its refusal with 250 cm2 more, and one with 1,053,117 kinds of land.
- **Planted mistakes.** Vox rejects 152 of 152, each with a counterexample, and `breaks.py` prints the law that fails. 19 are in the rule of the area sown. In 19 of all a finished stage has the mistake too, in its definition and its code. Fourteen more are in code or data that no proof speaks of: a program that stops or never ends, the reading of the files, the table and the soil map. Two are in both definitions, the code and the laws alike, and Vox accepts them: that the season of 2026 needs data in 2025, and that a season after 2027 has no areas. The tests find all sixteen.
- **Pinned laws.** `build.sh` writes the statements of the nine laws `cell_under`, `all_counted`, `missing_together`, `only_common`, `other_season`, `without_gap`, `compared_figure`, `season_figure` and `drought_levels` out once more and compiles them against the laws. So a law that says less does not pass the build. [`emptied_laws.py`](../emptied_laws.py) gives each of the 9 the result `true`, one at a time: the build finds every one.
- **Not found by a test:** a runner that takes every index of rain as known. No index of Chintamani is unknown.

## Size

Lines without comments, by `experiments/reuse/count.py`, with [shared_whole.ml](../shared_whole.ml): 458 of definition, 1,065 of law and 475 of code. The sums over pixels are in [shared_sums.ml](../shared_sums.ml), which `grounded` uses too, with 41 of definition and 131 of law. Of the last, 89 are laws of `source_meaning.ml` that name the place where a condition fails. The second descriptions and the laws of single figures are about 760 of the 1,998. By reading, about 630 only join proved parts. The finished folders are unchanged.
