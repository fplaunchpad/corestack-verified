# From pixels to figures

One program from the pixels of a watershed to its crops, drought, runoff and water balance, with the steps from the pixels to the later stages proved as well. [`../areas`](../areas/README.md) proves the area of each class, and [`../join`](../join/README.md) proves everything from class areas and land parts on. This folder joins the two.

```
bash native/whole/build.sh                      # checks the proofs, 10 s
python3 native/whole/breaks.py                  # 81 mistakes to be rejected, and two for the examples
python3 native/whole/area_sown.py               # the examples of the rule
native/build/whole/edges                        # input to answer and to refuse, and seasons to 2096; build.sh runs it
cd native && mkdir -p build/whole/data
./class-areas clip build/india build/india/watersheds.json build/india/layer.zip 2017,2018,2019,2020,2021,2022,2023,2024,2025 build/whole/data/pixels
../.tools/venv/bin/python whole/layers.py build/whole/data/pixels.json build/whole/data/layers
build/whole/run build/whole/data/pixels build/whole/data/layers build/inputs 3 build/whole/out.json
python3 whole/compare.py build/inputs build/chain.json build/whole/out.json
../.tools/venv/bin/python whole/random_cases.py build/whole/run 180
../.tools/venv/bin/python whole/refusals.py build/whole/run
python3 whole/placement.py build                 # needs geopandas and shapely
```

| File | What it has |
|---|---|
| `stages.ml` | Names for the modules of `areas/` |
| `pixel_spec.ml` | Crop years and seasons as statements about pixels, and what it means that pixels are those of a map |
| `pixel_laws.ml`, `pixel_kernel.ml` | The array of class areas holds the areas of the pixels. The common land of a season, and that it gives the figures of `join` when no pixel is missing; `run`: maps and weather to crops and drought |
| `land_spec.ml` | The runoff of a day as sums over pixels |
| `land_tree.ml` | Pixels put together to parts, in a search tree |
| `land_laws.ml`, `land_kernel.ml` | No land is lost, and the sums over parts are those over pixels; `water`: pixels, rain and evapotranspiration to runoff and balance |
| `whole.ml` | `run`: both at once, from the same pixels |
| `layers.py`, `run.ml` | Soil and slope of each pixel from the files, and the runner. Not proved |
| `area_sown.py` | The area sown and the usual area, written from the words of the rule. Run by itself it works out the examples there |
| `compare.py`, `random_cases.py`, `placement.py` | Comparisons |
| `edges.ml`, `refusals.py`, `breaks.py` | Input and files that have to be refused, and deliberate mistakes |

## What is proved

There are three answers: crops with drought, and the water for each of the two choices for rain on water. One can be refused while another is accepted, for example when the weather of a year is not valid. None is accepted when the pixels are not those of the maps. When an answer is accepted:

- The pixels are those of the maps: the code of each pixel is the one that `Zone.meaning` gives for the value in its place, for each row and year, and each row has the area that was given for it, at least 1 cm2. The soil and the slope have the rows and columns of the maps.
- Each crop year has the areas of the pixels with codes 8 to 11 of that year, land without data has code 14, and the watershed is all pixels inside. The figures are those that `Crops_spec` defines for these areas.
- The season of each drought year has the area sown and the usual area of its common land, the pixels with data in each of the first eight years and in the year itself, and the weather of its own year. The area sown is that of the pixels with codes 8, 10 and 11 in the year, and the usual area is the mean of the same over the eight years. The rule and its examples are in [AREA_SOWN.md](../source/AREA_SOWN.md). The area of the common land and of all land stands beside each season. The common land is never more than all land, and what is sown of it never more than the common land. The classes are those that `Drought_spec` defines for that season.
- The runoff of a day is the sum over all pixels with data of runoff times area, over the area of these pixels. The runoff of a pixel is that of the retention that its own class in that year and season, its soil code and its gradient have in the table. The dates, the wetness and missing days are those of `join`.
- No land is lost between pixels and parts. For each year and class, the parts of the class add up to the proved area of its code, and all parts together, with those without data, add up to all pixels inside.
- The land without data that is reported for each year is the area of the pixels with code 14.
- The balance is the one that `Balance_spec` defines for the rain and this runoff. The input is in the ranges of `Join_spec.good_water` and `Season_spec.good_weather`, and rain and runoff have 14 days for each fortnight.

The statements about the answers name the maps, the pixels, the rain and the weather. The array of class areas is not in them. The parts are named only where the statement is that they lose nothing.

**Codes.** Land without data is code 14 in the pixels, number 14 in the array of class areas, and class 0 in the parts. Code 15 is outside, and 0 is not used. The program refuses pixels with code 0, because they would be in the area of the watershed and in no class.

**Sums.** Everything the runoff needs of the land is a sum over pixels of a weight times an area. The weight depends only on class, soil code and gradient. So one proof, for any weight, covers the area of a class, the land with data, and the runoff for each season, wetness and rain. The proof does not use the order of the search tree: a pixel adds its area once, wherever it goes. A part gets at most 200 km2, and more land of the same kind makes another part.

**Limits.** The runoff takes a watershed of up to 200 km2 with data, and refuses a larger one. One pixel with an unknown soil code refuses the runoff of its watershed, also when it is water or has no data. With fewer than 8 years there is no usual area, so crops and drought are refused. Any negative value is outside, and any value that is not 1 to 13 is without data. The pixels inside may differ from year to year.

As in `join`, library code fills the arrays, and proved code compares every number with its definition. If one differed, the answer would be a refusal.

## Two modules called Kernel

`areas/` and `runoff/` both have `kernel.ml`, `laws.ml` and `table.ml`. `build.sh` compiles the files of `areas/` with `-for-pack Areas` and packs them into one module, so they are `Areas.Kernel` and `Areas.Laws` here, and `Kernel` and `Laws` stay those of `runoff/`. No source is changed. The proofs of `areas/` are checked when its files are compiled. The pack keeps the types with their refinements, so callers of `Areas.Kernel.totals` get its contract, and the laws can be used in proofs. Mistakes on the caller's side are rejected as before (the first in `breaks.py` is one).

## What is not proved

- Which pixels are inside a watershed, and the ground area of a pixel of each row (`areas/run.ml`).
- The soil code and the gradient of a pixel. `layers.py` takes the source pixel under the centre and the middle of the slope bin. The proof takes both as given for each pixel.
- `run.ml`, which reads the files, picks the numbers of a watershed and writes the answer. The proof starts at the arrays that it hands over. That the maps are of the years 2017, 2018 and so on, that the files are of the same watersheds and that their sizes fit is checked when the program runs, and tested.
- That the codes mean what the comments say, and that the choices are right. This is as in `join`.
- That enough land was compared. A season with one pixel of common land has an area sown and a usual area, and no least share is asked.
- That good input is always accepted. The contract allows any refusal. `build.sh` runs `edges.ml`, which has good input that has to be answered, and stops when an answer is wrong. This is a test and not a law.
- The page, which does not use this program.
- The tools: the Vox compiler and its packing, Z3 and the run-time system.

## Tests

- Chintamani, 114 watersheds, 2017 to 2025: none of 6,156 crop figures, 50,274 drought figures, 746,928 days of runoff and 480,168 numbers of the balance differs from the page's. The page's land parts come from `land.py`, so this also compares the parts made here with those. `layers.py` takes soil and slope through the same functions of `land.py`, so for these two the comparison is partly with itself. Chintamani has no missing data, so its common land is all land in each season.
- 180 random inputs with 946 watersheds and 8 to 16 maps: 7,258,617 figures against the second program of `join`, 422,155 of them missing. None differs. The land for the second program is added up in Python from the same pixels, and `area_sown.py` works out the area sown and the usual area. In 6,068 seasons the common land is less than all land, and in 2,933 of these there is some. The same script runs the examples of the rule, those of 2026 too, through the built program.
- `placement.py` looks up again, from the raw files and with its own reader, what the proof takes as given for Chintamani: which pixels are inside (260,333,541 values), the area of a pixel of each row (54,409), soil code and slope bin (28,925,949 each), rain (375,288) and evapotranspiration (26,676). None differs. It takes the position of the soil grid as given, and nothing here checks that.
- `edges.ml`, 32 lines, all right. Eight maps with a gap in 2019 have every crop figure, area, class and area without data as worked out by hand. Good input is answered for each number of maps from 8 to 80, for maps from no pixel to 40,000 in a row or a column, and with the values, the areas and the weather at the ends of their ranges. 12 inputs, such as a layer of another shape or an area for too few rows, are refused where they should be, and only there. Six have 16 maps, to 2032: without a gap, with one in 2019, 2025 or 2032, with nothing sown in 2028, and without common land. One has 80 maps, and one has 10,000 km2 of common land.
- `breaks.py`: Vox rejects all 81 mistakes. It accepts two that are in the definition, the code and the laws alike, that the season of 2026 needs data in 2025 and that a season after 2027 has no areas. `edges.ml` finds both.
- `build.sh` writes the statements of `without_gap`, `as_in_join` and `kharif_agrees` out once more and compiles them against the laws. So a law that says less does not pass the build. [`emptied_laws.py`](../source/emptied_laws.py) gives each of the 3 the result `true`, one at a time: the build finds every one.
- `refusals.py`: nine sets of files that do not belong together, such as years in another order or one byte of soil too few, stop the runner. A watershed without a pixel centre changes no other. Its crop and runoff figures are missing. It still gets drought classes, from the weather alone, because a missing share of sown land counts as no sign of drought.

## Speed

Chintamani on a Mac mini (M4 Pro, 8 fast and 4 slow cores) with other work running, middle of three runs, with reading:

| | 1 process | 3 processes |
|---|---|---|
| Crops and drought | 4.5 s | 1.7 s |
| All, with the runoff and balance for both choices for water | 26.7 s | 9.4 s |

Each pixel is put into the tree by itself, for each year and for each choice for water. Nothing has been tuned.
