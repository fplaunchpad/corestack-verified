# From images and daily rain to the drought classes of a year

One contract starts at an outline, the images of 500 m and the rain of each day, and ends at the drought classes of every season of a watershed. `joined.ml` puts this under `../whole`, so that crops, drought, runoff and balance come from the same outline.

## Run

    ./build.sh                                          # proofs, run and edges, 20 s
    ../../build/source_season/edges                     # 78 known answers
    ../../../.tools/venv/bin/python prepare.py          # the inputs of Chintamani
    ../../../.tools/venv/bin/python compare.py
    ../../../.tools/venv/bin/python test.py             # 800 made-up inputs, 12 to 25 s
    ./joined.sh                                         # joined.ml on top of ../whole, 35 s
    ../../../.tools/venv/bin/python joined_test.py      # 60 to 80 s; with `refusals` only the made-up part
    python3 breaks.py                                   # code, both, run, joined: each can run alone; about 4 min in all

`joined.sh` needs a finished `../whole`, and `joined_test.py` also needs `../whole/prepare.py`.

## What is proved

| Files | From | To |
|---|---|---|
| `cells_*` | outline in degrees, place of the images | the list of pixels whose centre is in the outline, those of them that are cropland, and the rain cell under each. No pixel is left out and none is there twice |
| `weather_*` | these lists, images and rain of all years | the type `weather` of `native/join`, with each number in its year, week and unit |
| `../shared_season.ml` | such a `weather` | the classes are those of `Drought_spec` for the exact indices |
| `classes_*` | also land cover maps cut to a rectangle | crops and drought classes |
| `joined.ml` | also all inputs of `../whole` | all its figures, with the drought classes exact |

- **Projection.** The corners are projected by a rule in whole numbers that is part of the definition: a sphere, and the first twelve terms of the cosine. No projected corner is given.
- **Units.** Rain is in micrometres, VCI and MAI in hundredths of a percent. SPI is in ten-thousandths: -15,010 for low, -15,000 for not low. An SPI that is missing (0) or not decided (-1,000,000) has `spi_known` 0. Weeks outside 19 to 43 are -1.
- **Years.** All seasons of a watershed read one record of images and rain, each at its own year. The years follow one another. In `joined.ml` they are the years of the land cover maps, from 2017.
- **Refusals.** A refusal names a condition that is false. Good input is answered, except when a library array fails or memory runs out. In `joined.ml`, `../whole` may refuse for its own reasons.

## What is given

- Which pixels of 500 m are cropland. `reference/inputs/drought.py` takes them from the maps of 10 m.
- The week of onset. It comes from `year_onset` in `reference/inputs/drought.py`: the date of the rule for the stations of Kerala, a lag and a rain rule for the south of the peninsula, and the day by which half of the pixels have onset.
- The bounds of the gamma distribution, from floating point and scipy.
- NDVI, NDWI and the clear flag of each image, already worked out.
- The files are read by code that is not proved: `read.ml`, `data.py`, `prepare.py`.

## What the contract does not say

- That the images and the rain lie at the place that is stated, or are of the years that are stated. No number shows it. A wrong place is refused only when the outline is then outside, or a rain cell is missing.
- What to do with an outline that has no centre of a 500 m pixel. It is refused. All 114 watersheds have one.
- Why there is no land: `Pixel_kernel` gives no reason, so `No_land` has none.
- `joined.ml` does not look at the name, outline and unit given beside the images. It uses those of `../whole`.

## Tests

- `compare.py`, 114 watersheds, 2017 to 2025. The lists (6,579 pixels) are those of Shapely. Rain, normal rain, VCI, MAI, onset, dry spells and crops have no difference from the finished pipeline.
- **Classes.** 12 weeks and 3 windows differ from the finished pipeline, in 2_31373 and 2_33388 (2019) and 3_7038 (2024). There the SPI of the mean rain is under -1.5 and the mean SPI of the cells is not.
- **Published layer.** 21,582 of 21,619 weeks agree. Of the other 37, 24 come from the mean SPI of cells and from VCI in whole percent. 13 are in four seasons of 2023, where the sown land by 10 m pixels has another level than the share of 500 m pixels.
- `joined_test.py`: crops (6,156 figures), runoff (746,928) and balance (480,168) are those of the finished pipeline. Drought has the same 12 and 3 differences. Images of another year or place and a missing season are refused.
- `test.py`: `second.py` works out the pixels and cells again in exact fractions. No difference, and all ten reasons for a refusal occur.
- `breaks.py`: 80 mistakes, one at a time, all found: 27 in the code by the proofs, 34 in definition and code (17 by proofs, 17 by tests), 9 in `read.ml` and `run.ml` by tests, 10 in `joined.ml` (7 by proofs, 3 by tests).

## Size

Counted by `experiments/reuse/count.py`: 288 lines of definition, 332 of law and 210 of proved code, and 91 that are not proved. All of the proved lines are glue between finished parts except the 163 of `cells_*`.
