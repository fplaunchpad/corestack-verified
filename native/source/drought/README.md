# From files to the weekly drought classes

The last join of the drought pipeline. It puts [native/cropland](../../cropland) and [native/onset](../../onset) in front of [grounded_season.ml](../grounded/grounded_season.ml), which puts the ground areas of [native/ground](../../ground) under [season/joined.ml](../season/joined.ml). All are used unchanged. Neither the cropland pixels, nor the week of onset, nor the ground areas, nor bounds of the gamma distribution are given.

## Run

    ./build.sh                                          # proofs and program, 60 s
    ../../../.tools/venv/bin/python compare.py          # Chintamani, 3 min
    ../../../.tools/venv/bin/python test.py             # 803 made-up inputs against second programs, 5 min
    ../../../.tools/venv/bin/python breaks.py KIND      # code 2 min, both 4 min, run 23 min

`compare.py` needs `../season/joined.sh` and `../season/prepare.py`. They use the files of `native/build`, two processes, and no server.

## The contract

`run : (g : region) -> (p : place) -> {z | right g p z}` in `full_kernel.ml`. The definition is `full_spec.ml`.

| Given | |
|---|---|
| `region`, once for all watersheds | the land cover maps of 2017 on, each with its grid; the grid of the images and the part of it that they have; NDVI, NDWI, ET and PET; the daily rain for the indices; the daily rain of cells and stations for the onset, from 1981 |
| `place`, for each watershed | name, outline, soil, slope, bins of slope, daily rain and evapotranspiration of the watershed for the water balance |

The answer has the drought classes, crops, runoff and balance of `grounded_season.ml`, and for each class whether it is certain. Beside them are the day, week and mark of onset of each year, the lists of cropland pixels and rain cells, the weather, and the least number of map pixels with data in a pixel of the watershed. Or it has one refusal.

A watershed without cropland has an answer too. Its VCI and MAI are missing.

Each thing that two stages read is in the input once. So the maps of the cropland cannot be other maps than those of the crops, and the flags cannot be for another grid than that of the images. The seasons are not given: there is one for each map, from 2017 on.

The greenness has to begin in 2000 and the rain for the indices in 1981, as the rules say. Any other year is refused (`Other_start`): with rain from 2016 alone the normal rain would be that of one year, and nothing in the answer would show it. Evapotranspiration has no such year, because only the season itself is read.

## Pixels with little data

- **A watershed is refused when one of its 500 m pixels has data in fewer than eight of the years 2017 to 2024.** The refusal `Not_seen` names the place of the first such pixel. Without this, a pixel with no data at all would count as other land, and one with a few years would be judged by those.
- **Few map pixels with data are no reason to refuse.** `rule.md` of native/cropland has no limit for them, and one is not made up here. `least_known` in the answer is the least number in the watershed over the eight years. In Chintamani it is 6,120, where the median is 17,552.

In Chintamani no watershed is refused.

## Certain classes

A missing index counts as normal. So class 0, and any class under severe, can also stand for "not known". The classes are as they are, and `certain` says for each window and each week whether its class would be the same whatever the missing indices were. The definition is in [season/certain.ml](../season/certain.ml): every missing number is put at its worst, and the class is certain when it is still the same. The laws there say what this means, in both directions. A certain class is that of every season that fills the gaps. For one that is not, there is a filling with another class.

A number is missing when it has no value: a week of rain with a day without any, a normal rain, an SPI that is missing or open, VCI or MAI without a pixel, and the share of sown land when one of the two areas is not known or nothing is usual. The onset is taken as given. A cloudy pixel that is left out of a mean is not a missing index.

**Certain says nothing about how much land was compared.** For the area sown, `certain` looks only at whether the two areas are there. A pixel without data is no gap here: it is left out of both sides. So a severe week can be certain with a small part of the land compared, and on the made-up input of `test.py` it was with 54 percent. There is no least share. Read the marks together with the common land and all land, which stand in the same answer for each season (`compared`: the area sown and the usual area, both 8 times, the common land, all land).

In Chintamani no index is missing: all 22,572 windows and all 25,650 weeks are certain. `compare.py` also takes an index away in all seasons:

| Missing in every season | When it occurs | Certain windows | Certain weeks | Milder class: windows | weeks |
|---|---|---|---|---|---|
| share of sown land | no map pixel has data in all the years compared, or nothing is usual | 22,205 | 24,314 | 36 | 129 |
| VCI and MAI | a watershed without cropland | 22,163 | 24,155 | 344 | 1,277 |
| SPI | open for every window | 4,315 | 5,048 | 125 | 371 |

Without the share, class 1 is never certain and class 2 only where VCI and MAI are both moderate. No class 3 is left. Without VCI and MAI only class 0 is certain, where nothing triggers a drought or the onset is still to come. Without the SPI most windows of class 0 are not certain, because a low SPI alone can trigger one.

## What is proved

`full_meaning.ml` says it in other words, for any pixel, year, week and number of seasons.

| Law | For an answer with figures |
|---|---|
| `cropland_says` | A pixel of the images is in the list that the indices are means over exactly when three things hold: its centre is in the outline, on the plane of the images and with the rule of `Cells_spec` for a centre on a side; there is land with a crop in the rains; and no other land is ahead of it. That is counted in the maps of 2017 to 2024 over the map pixels with their centre in it. Each pixel of the outline has data in eight years. |
| `least_says` | `least_known` is the number of a pixel of the watershed, and none has less. |
| `maps_say` | Map *j* of the cropland is map *j* of the crops, with the same bytes and the year 2017 + *j*. The centre of each of its pixels is one place for both, though the two stages have other units. |
| `ground_says` | Each map pixel of the outline weighs the area of native/ground for its row, from the grid that every map has. It is from 1 to 2 · 10^9 cm², and is the number that Lean speaks of. |
| `sown_says` | The area sown that a class is judged by and the usual area beside it are sums of these areas over the same map pixels: those with a class in each map of 2017 to 2024 and in that of the year. The area of these pixels and of all land stands beside each season ([AREA_SOWN.md](../AREA_SOWN.md)). |
| `onset_says` | The week that the classes of a year read is the one that native/onset defines for that year. Its day, mark and numbers of pixels are in the answer at that year. |
| `cells_say` | The rain cells of the onset are those of the indices, in the same order. |
| `rain_says` | Both records of rain have the same number in each cell on each day from 7 May to 26 August, in each year from 1981 that the indices read. |
| `marks_say`, `certain_says` | There is a list of marks for each season. A window or week that is marked certain has the same class in every season that fills its gaps. How much land was compared is not among the gaps. |
| `not_certain_class`, `not_certain_label` | For a window or week that is not marked certain there is a filling of the gaps with another class. |
| `class_says`, `label_says` | The class of a window is that of the exact indices over these pixels, and 0 before that onset. The label of a week is the class of the worst window with the week in it. |
| `indices_read`, `onset_reads`, `files_read` | Which image, first year, setting and file each argument is, said once more at the far end: what the indices of a season, the onset and the figures of the files are asked. |
| `place_says` | The outline is laid on the grid and the part of the images that the region has, and the cropland is worked out on the same. |
| `first_years` | The greenness begins in 2000 and the rain for the indices in 1981. |
| `not_both` | No refusal is right where figures are, for the same cropland, seasons and cells. It leaves out the refusal that names a corner of the watershed. |

Every refusal names something that does not hold. `refusal_says` says each reason a second time: a number of a map given as a fraction, another first year, a condition of the cropland, the weather, the onset or the files, a row of the outline without a ground area and why, a pixel that is not seen, or other rain. For a pixel that is not seen it speaks of the years alone, so few map pixels with data are no reason. It is the first such pixel, from north to south and from west to east. When more than one thing is wrong, the contract does not say which is named.

`beside_says` says what stands beside a refusal. It is nothing when the maps are refused. Otherwise it is the cropland, the seasons with the week of onset or with -1 when that is not worked out, and the rain cells once the outline has given them.

## What is not proved

- That the program ends. It stops when an array that library code filled is not the one asked for, as the stages do, and an endless loop is not excluded either.
- That the bounds of the SPI decide each window. An open window is allowed, and counts as missing. It occurs where the wet past years are almost alike, with a gamma shape over about 50,000, or uneven, near the limit: with a shape under about 0.35, or with dry years among them under about 0.9. It does not occur in Chintamani. `certain` shows where it matters.
- That a field of `region` or `place` holds what its name says, such as ET and not PET. `through.ml` fills them by name, and `test.py` finds an exchange there. A mistake made alike in the definition and in `indices_read` or `files_read` would need a reader.
- That the settings fit the place. The rule of the onset is the one for the southern peninsula, and other regions have other settings. A watershed elsewhere is not refused.
- That a class of 2017 is known in 2017. The cropland and the usual land come from the maps of 2017 to 2024, so the classes of the first seasons use later maps.
- That the stations are of the days that their record names. The rain of the cells is compared with a second record, and theirs is not.
- That both records have the same rain in the cells around the watershed. The onset also reads the stations and the 10 cells on each side of `rain_part`. The record for the indices has only the cells of `rain_part`, so only those can be compared. They are, on every day from 7 May to 26 August of each year from 1981 to the last season.
- That both records have the same rain from 27 to 31 August. The onset reads these days, and the record for the indices has only the total of week 35, up to 2 September. They matter only to a pixel without two wet days in a row between its first possible day and 26 August. Chintamani has none in any year since 1981: the latest first pair is 19 and 20 July.
- `through.ml`, the runner of `../whole`, and the files of soil, slope and climate.
- The rain and evapotranspiration of the watershed for the water balance. They are given, as are the bins of slope.

## Tests

- **Chintamani**, `compare.py`, 114 watersheds and nine seasons. Against the run of `../season`, where the cropland, the onset and the ground areas are given: none of 25,650 weekly labels and 22,572 windows is another, and none of the 6,156 figures of crops, 746,928 of runoff and 480,168 of balance. The lists of cropland (4,843 pixels) and rain cells and all 1,026 weeks of onset are those of `reference/inputs/drought.py`. All marks are `Rain`.
- **Older results**: 12 labels and 3 windows differ from the finished pipeline, as in `../season`, for the SPI of the mean rain. Of 21,619 published weeks 21,582 have the class here.
- **Made-up input**, `test.py`: the second programs of cropland, ground areas, season, area sown, onset, indices and join, one after the other. 1,603 inputs with 8, 9, 12 or 16 maps: 615 answered with 5,370,987 numbers, 988 refused for 29 reasons, 27 of them for a row without an area, no difference. All three marks and all four classes occur, and of 174,325 weeks 28,337 are not certain. In 1,499 seasons the common land is a part of the land and not all of it. In a third of the places the pixels of the images are oblong, and two inputs have one record of images and other maps. No window of the SPI is left open.
- **Pinned laws.** `build.sh` writes the statements of the 20 laws in the table above, of `refusal_says` and of `beside_says` out once more and compiles them against the laws. So a law that says less does not pass the build. [`emptied_laws.py`](../emptied_laws.py) gives each of the 22 the result `true`, one at a time: the build finds every one.
- **Planted mistakes**, `breaks.py`: all 93 are found.
  - `code`, in the proved code alone: 27. Vox rejects 24, and three make the program stop, which the tests find.
  - `both`, in the definition, with the code where it says the same: 50. The proofs reject all, among them those that exchange an image, a setting or a file for another of the same kind, that move the place of the images, or that ask for another first year.
  - `run`, in reading and writing: 16, all found by `test.py`.

## Size

By `experiments/reuse/count.py`: 193 lines of definition, 571 of law and 184 of proved code, 61 not proved and 434 of test. Of the 948 proved lines about 70 are new content, for pixels without data and the least number of map pixels. The other nine in ten are glue: no line of them works out a figure that a stage does not have. The certain classes are in `../season/certain.ml`: 41 lines of definition, 106 of law and 18 of proved code.
