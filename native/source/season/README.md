# From images and daily rain to the drought classes of a year

One contract starts at an outline, the images of 500 m and the rain of each day, and ends at the drought classes of every season of a watershed. `joined.ml` puts this under `../whole`, so that crops, drought, runoff and balance come from the same outline.

## Run

    ./build.sh                                          # proofs, run and edges, 55 s on a busy machine
    ../../build/source_season/edges                     # 128 known answers, 10 s; with `sizes` 130, up to 100,000 pixels, 45 s
    ../../../.tools/venv/bin/python prepare.py          # the inputs of Chintamani
    ../../../.tools/venv/bin/python compare.py
    ../../../.tools/venv/bin/python test.py             # 800 made-up inputs, 3 min with two processes
    ./joined.sh                                         # joined.ml on top of ../whole, 35 s
    ../../../.tools/venv/bin/python joined_test.py      # 60 to 80 s; with `refusals` only the made-up part
    ./certain.sh                                        # certain.ml with its test, 20 s, needs build.sh
    python3 certain_breaks.py                           # 17 mistakes in it, 20 s
    python3 breaks.py                                   # code, both, run, joined: each can run alone; code 3 min, both 15 min

`joined.sh` needs a finished `../whole`, and `joined_test.py` also needs `../whole/prepare.py`.

## What is proved

| Files | From | To |
|---|---|---|
| `cells_*` | outline in degrees, place of the images | the list of pixels whose centre is in the outline, those of them that are cropland, and the rain cell under each. No pixel is left out and none is there twice |
| `weather_*` | these lists, images and rain of all years | the type `weather` of `native/join`, with each number in its year, week and unit |
| `../shared_season.ml` | such a `weather` | the classes are those of `Drought_spec` for the exact indices |
| `classes_*` | also land cover maps cut to a rectangle, with the name of their watershed | crops and drought classes |
| `season_meaning.ml` | an answer | what it says of each week and window of each year, in other words than the definitions |
| `certain.ml` | the indices of one season | whether each class would be the same whatever the missing indices were. Used in `../drought` |
| `joined.ml` | also all inputs of `../whole` | all its figures, with the drought classes exact |

- **Projection.** The corners are projected by a rule in whole numbers that is part of the definition: a sphere, and the first twelve terms of the cosine. No projected corner is given.
- **Units.** Rain is in micrometres, VCI and MAI in hundredths of a percent. SPI is in ten-thousandths: -15,010 for low, -15,000 for not low. An SPI that is missing (0) or not decided (-1,000,000) has `spi_known` 0. Weeks outside 19 to 43 are -1.
- **Years.** All seasons of a watershed read one record of images and rain, each at its own year. The years follow one another. In `joined.ml` they are the years of the land cover maps, from 2017.
- **Refusals.** A refusal names a condition that is false. For the maps these are: another watershed than that of the images and the onset (`Other_name`), other years, a map without a value for each pixel or a row without an area (`Sizes`), and more than 10,000 km2 in a year (`Large`). Good input is answered or the program stops. A stop is possible when library code fills an array wrongly, memory runs out, or the land stages refuse for a reason that is not one of these. In `joined.ml`, `../whole` may refuse for its own reasons.
- **Said twice.** `season_meaning.ml` describes again what the code shares with its definitions, for any pixel, year, week and window, and proves both equal: the rain cell by its sides in degrees, the order of places, the calendar week and year of each number, which image each index comes from, the limits of the classes in percent, and what a class needs. For every year of an answer, the class of each window is that of the exact indices, and the label of each week is that of the worst window that has it.
- **Certain classes.** A missing index counts as normal, so a class can also stand for "not known". `certain.ml` puts each missing number at its worst: no rain, much normal rain, low SPI, severe VCI, MAI and share of sown land. The class is certain when it is still the same. `window_same` and `week_same`: then it is the same for every season that has the given numbers and any others, or none, in the gaps. `window_other` and `week_other`: if not, there is such a season with another class. The answer of `joined.ml` does not have these marks. Certain says nothing about how much land was compared. For the area sown, `certain` looks only at whether the two areas are there. A pixel without data is no gap here: it is left out of both sides. So a severe week can be certain with a small part of the land compared, and on the made-up input of `../drought/test.py` it was with 54 percent. There is no least share. `run` gives the common land and all land for each season (`compared`), and so does `../drought` beside its marks.
- **SPI.** Nothing about the gamma distribution is given: `../../gamma` works out bounds for each window from the same record. `spi_is_supported` in `../shared_season.ml` says what each side rests on, for every season and window. With `../../gamma/lean/Answer.lean`, "low" means SPI < -1.5 and "not low" that it is not. The contract allows "not decided". In the real data no window is, and `compare.py` fails if one is.

## What is given

- Which pixels of 500 m are cropland. `reference/inputs/drought.py` takes them from the maps of 10 m.
- The week of onset. It comes from `year_onset` in `reference/inputs/drought.py`: the date of the rule for the stations of Kerala, a lag and a rain rule for the south of the peninsula, and the day by which half of the pixels have onset.
- NDVI, NDWI and the clear flag of each image, already worked out.
- The files are read by code that is not proved: `read.ml`, `data.py`, `prepare.py`.

## What the contract does not say

- That the images and the rain lie at the place that is stated, or are of the years that are stated. No number shows it. A wrong place is refused only when the outline is then outside, or a rain cell is missing.
- That the program ends. It can stop, and an endless loop is not excluded either.
- Why a class is 0. It can mean no drought, a week before the onset, an onset that is missing or after week 43, missing rain, NDVI or evapotranspiration, or an SPI that is not decided. The numbers beside it tell which.
- That enough land was compared. The area sown and the usual area of a season are those of its common land, the pixels with data in each of the first eight years and in the year of the season ([AREA_SOWN.md](../AREA_SOWN.md)). `compared` in the answer has the area of the common land and of all land for each season (`sown_and_compared`). There is no least share. Without common land both areas are missing and count as normal, and then no week can be severe.
- That a class of 2017 is known in 2017. The usual area is the mean of the first eight years, so it uses maps of later years.
- What a straight side is. The sides are straight on the plane of the images, and for the maps of 10 m they are straight in degrees. In Chintamani no pixel differs: the longest side is 0.038 degrees. For made-up squares of one degree at 13 north 216 of 53,951 and 220 of 56,007 pixels differ, and for one of 0.1 degrees none.
- What rounding does to rain. Rain is in whole micrometres, and dry and scanty weeks are found from those.
- What to do with an outline that has no centre of a 500 m pixel. It is refused. All 114 watersheds have one.
- `joined.ml` does not look at the outline and unit given beside the images. It uses those of `../whole`. The two names have to be the same (`Other_name`). Drought is missing only with a year that has more than 10,000 km2, and `season_says` gives what an answer says of any season.

## Tests

- `compare.py`, 114 watersheds, 2017 to 2025. The lists (6,579 pixels) are those of Shapely. Rain, normal rain, VCI, MAI, onset, dry spells and crops have no difference from the finished pipeline.
- **Classes.** 12 weeks and 3 windows differ from the finished pipeline, in 2_31373 and 2_33388 (2019) and 3_7038 (2024). There the SPI of the mean rain is under -1.5 and the mean SPI of the cells is not.
- **Published layer.** 21,582 of 21,619 weeks agree. Of the other 37, 24 come from the mean SPI of cells and from VCI in whole percent. 13 are in four seasons of 2023, where the sown land by 10 m pixels has another level than the share of 500 m pixels.
- `joined_test.py`: crops (6,156 figures), runoff (746,928) and balance (480,168) are those of the finished pipeline. Drought has the same 12 and 3 differences. Images of another year or place and a missing season are refused.
- `test.py`: `second.py` works out the pixels and cells again in exact fractions. The maps are 8, 9, 12 or 16, with class 13 and with pixels that have no data in one year alone. In 732 of the seasons the common land is a part of the land and not all of it. No difference, and all twelve reasons for a refusal occur.
- `certain_test.ml`: 1,500 made-up seasons, where each gap is filled with a number for every level, and rain and normal rain with their extremes. No difference. `certain_breaks.py` plants 17 mistakes in `certain.ml`, and Vox rejects all.
- `edges.ml`: input on each limit of good input, and years on each limit between the classes. Only it looks at the largest sizes, at rain of 2 m, at the codes of evapotranspiration and at `Large` with exactly 10,000 km2.
- `build.sh`, `certain.sh` and `joined.sh` write the statements of `spi_is_supported`, `sown_and_compared`, `land_limits`, the four laws of `certain.ml` and `season_says` out once more and compile them against the laws. So a law that says less does not pass the build. [`emptied_laws.py`](../emptied_laws.py) gives each of the 8 the result `true`, one at a time: the build finds every one.
- `breaks.py`: 39 mistakes in the code alone, 72 in definition and code and 11 in reading and printing. All are found. Of the 39, 36 are rejected by Vox, and three that stop the program are found by tests. Of the 72, 45 are rejected by the proofs and 27 are found by the known answers or by the second program. For `joined.ml` there are 17, of which 14 are rejected by the proofs and 3 are found by `joined_test.py`. These are the limits of good input, the constants of the projection, and what `Weather_spec` alone says.

## Size

`certain.ml` has 41 lines of definition, 106 of law and 18 of proved code. Without it, counted by `experiments/reuse/count.py`: 290 lines of definition, 359 of law and 210 of proved code, and 91 that are not proved. All of the proved lines are glue between finished parts except the 163 of `cells_*`.
