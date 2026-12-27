# From files to the weekly drought classes

The last join of the drought pipeline. It puts [native/cropland](../../cropland) and [native/onset](../../onset) in front of [season/joined.ml](../season/joined.ml), all three unchanged. Neither which pixels are cropland nor the week of onset is given.

## Run

    ./build.sh                                          # proofs and program, 60 s
    ../../../.tools/venv/bin/python compare.py          # Chintamani, 90 s
    ../../../.tools/venv/bin/python test.py             # 480 made-up inputs against second programs, 65 s
    ../../../.tools/venv/bin/python breaks.py KIND      # code 2 min, both 6 min, run 7 min

`compare.py` needs `../season/joined.sh` and `../season/prepare.py`. They use the files of `native/build`, two processes, and no server.

## The contract

`run : (g : region) -> (p : place) -> {z | right g p z}` in `full_kernel.ml`. The definition is `full_spec.ml`.

| Given | |
|---|---|
| `region`, once for all watersheds | the land cover maps of 2017 on, each with its grid; the grid of the images and the part of it that they have; NDVI, NDWI, ET and PET; the daily rain for the indices; the daily rain of cells and stations for the onset, from 1981 |
| `place`, for each watershed | name, outline, soil, slope, bins of slope, ground area of a row, daily rain and evapotranspiration of the watershed for the water balance |

The answer has the drought classes, crops, runoff and balance of `joined.ml`. Beside them are the day, week and mark of onset of each year, the lists of cropland pixels and rain cells, the weather, and the least number of map pixels with data in a pixel of the watershed. Or it has one refusal.

Each thing that two stages read is in the input once. So the maps of the cropland cannot be other maps than those of the crops, and the flags cannot be for another grid than that of the images. The seasons are not given: there is one for each map, from 2017 on.

## Pixels with little data

- **A watershed is refused when one of its 500 m pixels has data in fewer than eight of the years 2017 to 2024.** The refusal `Not_seen` names the place of the first such pixel. Without this, a pixel with no data at all would count as other land, and one with a few years would be judged by those.
- **Few map pixels with data are no reason to refuse.** `rule.md` of native/cropland has no limit for them, and one is not made up here. `least_known` in the answer is the least number in the watershed over the eight years. In Chintamani it is 6,120, where the median is 17,552.

In Chintamani no watershed is refused.

## What is proved

`full_meaning.ml` says it in other words, for any pixel, year, week and number of seasons.

| Law | For an answer with figures |
|---|---|
| `cropland_says` | A pixel of the images is in the list that the indices are means over exactly when its centre is in the outline there is land with a crop in the rains, and no other land is ahead of it. That is counted in the maps of 2017 to 2024 over the map pixels with their centre in it. Each pixel of the outline has data in eight years. |
| `least_says` | `least_known` is the number of a pixel of the watershed, and none has less. |
| `maps_say` | Map *j* of the cropland is map *j* of the crops, with the same bytes and the year 2017 + *j*. The centre of each of its pixels is one place for both, though the two stages have other units. |
| `onset_says` | The week that the classes of a year read is the one that native/onset defines for that year. Its day, mark and numbers of pixels are in the answer at that year. |
| `cells_say` | The rain cells of the onset are those of the indices, in the same order. |
| `rain_says` | Both records of rain have the same number in each cell on each day from 7 May to 26 August, in each year from 1981 that the indices read. |
| `class_says`, `label_says` | The class of a window is that of the exact indices over these pixels, and 0 before that onset. The label of a week is the class of the worst window with the week in it. |
| `not_both` | No refusal is right where figures are, for the same cropland, seasons and cells. It leaves out the two refusals that name a corner or a row of the watershed. |

Every refusal names something that does not hold (`refusal_right`): a number of a map given as a fraction, a condition of the cropland, the weather, the onset or the files, a pixel that is not seen, or other rain. The first one found is given.

## What is not proved

- That there is an answer. The program stops when an array that library code filled is not the one asked for. The stages do the same.
- That the bounds of the SPI decide each window. An open window is allowed, and counts as missing. It occurs in made-up rain where the past years are almost alike: one has a gamma shape of 21,900 and rain of 58% of the mean. It does not occur in Chintamani.
- That each image and setting goes to the argument of its name in `sky_of` and `files_of`, such as ET and PET. The definition says it and no law repeats it. `test.py` finds the exchanges.
- That the stations are of the days that their record names. The rain of the cells is compared with a second record, and theirs is not.
- Rain from 27 to 31 August is not compared between the two records.
- `through.ml`, the runner of `../whole`, and the files of soil, slope and climate.
- The ground areas and the rain and evapotranspiration of the watershed are given.

## With the ground areas

[../grounded](../grounded) works out the ground areas and stands on `Joined`, as this folder does. To have both:

1. Take `ground` out of `place`, and let `files_of` make a `Grounded_spec.input`, which has the same fields without it.
2. Call `Grounded_season.run` where `one` calls `Joined.run`. Its input is `{ files; sky }` with the same `sky`.
3. Its answer has `Not_ready` in addition, for a row without an area. It becomes one more refusal, and the refusals of files become those of `Grounded_spec`.
4. In `full_meaning.ml`, `files_good`, `maps_say` and the two laws of classes read `Source_spec.right`. They have to read `Grounded_spec.right`. The laws on cropland, cells, rain and onset stay as they are but for the name of the join.

The areas depend only on the outline and the maps, so neither the cropland nor the onset changes them.

## Tests

- **Chintamani**, `compare.py`, 114 watersheds and nine seasons. Against the run of `../season`, where the cropland and the onset are given: none of 25,650 weekly labels and 22,572 windows is another, and none of the 6,156 figures of crops, 746,928 of runoff and 480,168 of balance. The lists of cropland (4,843 pixels) and rain cells and all 1,026 weeks of onset are those of `reference/inputs/drought.py`. All marks are `Rain`.
- **Older results**: 12 labels and 3 windows differ from the finished pipeline, as in `../season`, for the SPI of the mean rain. Of 21,619 published weeks 21,582 have the class here.
- **Made-up input**, `test.py`: the second programs of cropland, season, onset, indices and join, one after the other. 1,600 inputs: 640 answered with 4,058,307 numbers, 960 refused for 27 reasons, no difference. All three marks and all four classes occur. In two windows the SPI is left open. Then the second program leaves it open too, if the shape is over 15,000.
- **Planted mistakes**, `breaks.py`: all 70 are found.
  - `code`, in the proved code alone: 20. Vox rejects 18, and two make the program stop, which the tests find.
  - `both`, in the definition, with the code where it says the same: 37. The proofs reject 29, 17 of them because the contract says less. `test.py` finds the 8 where another image, setting or file of the right kind is read.
  - `run`, in reading and writing: 13, all found by `test.py`.

## Size

By `experiments/reuse/count.py`: 136 lines of definition, 388 of law and 146 of proved code, 55 not proved and 354 of test. Of the 670 proved lines 58 are new content, for pixels without data and the least number of map pixels. The other 612, nine in ten, are glue: no line of them works out a figure that a stage does not have.
