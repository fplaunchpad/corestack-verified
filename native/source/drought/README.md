# From files to the weekly drought classes

The last join of the drought pipeline. It puts [native/cropland](../../cropland) and [native/onset](../../onset) in front of [grounded_season.ml](../grounded/grounded_season.ml), which puts the ground areas of [native/ground](../../ground) under [season/joined.ml](../season/joined.ml). All are used unchanged. Neither the cropland pixels, nor the week of onset, nor the ground areas, nor bounds of the gamma distribution are given.

## Run

    ./build.sh                                          # proofs and program, 55 s
    ../../../.tools/venv/bin/python compare.py          # Chintamani, 2 min
    ../../../.tools/venv/bin/python test.py             # 480 made-up inputs against second programs, 70 s
    ../../../.tools/venv/bin/python breaks.py KIND      # code 3 min, both 3 min, run 6 min

`compare.py` needs `../season/joined.sh` and `../season/prepare.py`. They use the files of `native/build`, two processes, and no server.

## The contract

`run : (g : region) -> (p : place) -> {z | right g p z}` in `full_kernel.ml`. The definition is `full_spec.ml`.

| Given | |
|---|---|
| `region`, once for all watersheds | the land cover maps of 2017 on, each with its grid; the grid of the images and the part of it that they have; NDVI, NDWI, ET and PET; the daily rain for the indices; the daily rain of cells and stations for the onset, from 1981 |
| `place`, for each watershed | name, outline, soil, slope, bins of slope, daily rain and evapotranspiration of the watershed for the water balance |

The answer has the drought classes, crops, runoff and balance of `grounded_season.ml`. Beside them are the day, week and mark of onset of each year, the lists of cropland pixels and rain cells, the weather, and the least number of map pixels with data in a pixel of the watershed. Or it has one refusal.

Each thing that two stages read is in the input once. So the maps of the cropland cannot be other maps than those of the crops, and the flags cannot be for another grid than that of the images. The seasons are not given: there is one for each map, from 2017 on.

## Pixels with little data

- **A watershed is refused when one of its 500 m pixels has data in fewer than eight of the years 2017 to 2024.** The refusal `Not_seen` names the place of the first such pixel. Without this, a pixel with no data at all would count as other land, and one with a few years would be judged by those.
- **Few map pixels with data are no reason to refuse.** `rule.md` of native/cropland has no limit for them, and one is not made up here. `least_known` in the answer is the least number in the watershed over the eight years. In Chintamani it is 6,120, where the median is 17,552.

In Chintamani no watershed is refused.

## What is proved

`full_meaning.ml` says it in other words, for any pixel, year, week and number of seasons.

| Law | For an answer with figures |
|---|---|
| `cropland_says` | A pixel of the images is in the list that the indices are means over exactly when its centre is in the outline, there is land with a crop in the rains, and no other land is ahead of it. That is counted in the maps of 2017 to 2024 over the map pixels with their centre in it. Each pixel of the outline has data in eight years. |
| `least_says` | `least_known` is the number of a pixel of the watershed, and none has less. |
| `maps_say` | Map *j* of the cropland is map *j* of the crops, with the same bytes and the year 2017 + *j*. The centre of each of its pixels is one place for both, though the two stages have other units. |
| `ground_says` | Each map pixel of the outline weighs the area of native/ground for its row, from the grid that every map has. It is from 1 to 2 · 10^9 cm², and is the number that Lean speaks of. |
| `sown_says` | The land sown in the rains that a class is judged by is the sum of these areas, for the year and for the first eight years. |
| `onset_says` | The week that the classes of a year read is the one that native/onset defines for that year. Its day, mark and numbers of pixels are in the answer at that year. |
| `cells_say` | The rain cells of the onset are those of the indices, in the same order. |
| `rain_says` | Both records of rain have the same number in each cell on each day from 7 May to 26 August, in each year from 1981 that the indices read. |
| `class_says`, `label_says` | The class of a window is that of the exact indices over these pixels, and 0 before that onset. The label of a week is the class of the worst window with the week in it. |
| `indices_read`, `onset_reads`, `files_read` | Which image, first year, setting and file each argument is, said once more at the far end: what the indices of a season, the onset and the figures of the files are asked. |
| `not_both` | No refusal is right where figures are, for the same cropland, seasons and cells. It leaves out the refusal that names a corner of the watershed. |

Every refusal names something that does not hold (`refusal_right`): a number of a map given as a fraction, a condition of the cropland, the weather, the onset or the files, a row of the outline without a ground area and why, a pixel that is not seen, or other rain. The first one found is given.

## What is not proved

- That there is an answer. The program stops when an array that library code filled is not the one asked for. The stages do the same.
- That the bounds of the SPI decide each window. An open window is allowed, and counts as missing. It occurs where the past years are almost alike, with a gamma shape over about 50,000, or very uneven, with one under 0.34. It does not occur in Chintamani.
- That a field of `region` or `place` holds what its name says, such as ET and not PET. `through.ml` fills them by name, and `test.py` finds an exchange there. A mistake made alike in the definition and in `indices_read` or `files_read` would need a reader.
- That the stations are of the days that their record names. The rain of the cells is compared with a second record, and theirs is not.
- That both records have the same rain from 27 to 31 August. The onset reads these days, and the record for the indices has only the total of week 35, up to 2 September. They matter only to a pixel without two wet days in a row between its first possible day and 26 August. Chintamani has none in any year since 1981: the latest first pair begins on 20 July.
- `through.ml`, the runner of `../whole`, and the files of soil, slope and climate.
- The rain and evapotranspiration of the watershed for the water balance. They are given, as are the bins of slope.

## Tests

- **Chintamani**, `compare.py`, 114 watersheds and nine seasons. Against the run of `../season`, where the cropland, the onset and the ground areas are given: none of 25,650 weekly labels and 22,572 windows is another, and none of the 6,156 figures of crops, 746,928 of runoff and 480,168 of balance. The lists of cropland (4,843 pixels) and rain cells and all 1,026 weeks of onset are those of `reference/inputs/drought.py`. All marks are `Rain`.
- **Older results**: 12 labels and 3 windows differ from the finished pipeline, as in `../season`, for the SPI of the mean rain. Of 21,619 published weeks 21,582 have the class here.
- **Made-up input**, `test.py`: the second programs of cropland, ground areas, season, onset, indices and join, one after the other. 1,601 inputs: 645 answered with 4,123,277 numbers, 956 refused for 28 reasons, 22 of them for a row without an area, no difference. All three marks and all four classes occur. No window of the SPI is left open.
- **Planted mistakes**, `breaks.py`: all 78 are found.
  - `code`, in the proved code alone: 21. Vox rejects 19, and two make the program stop, which the tests find.
  - `both`, in the definition, with the code where it says the same: 43. The proofs reject all, among them 14 that exchange an image, a first year, a setting or a file for another of the same kind, or leave one out.
  - `run`, in reading and writing: 14, all found by `test.py`.

## Size

By `experiments/reuse/count.py`: 140 lines of definition, 439 of law and 149 of proved code, 58 not proved and 370 of test. Of the 728 proved lines 58 are new content, for pixels without data and the least number of map pixels. The other 670, nine in ten, are glue: no line of them works out a figure that a stage does not have.
