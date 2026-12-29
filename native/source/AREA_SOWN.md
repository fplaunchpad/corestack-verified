# The area sown in a season, and the usual area

A drought class of a week uses, beside the weather, how much was sown. The area sown in kharif of a season is compared with the usual area, the mean of the eight years from 2017 to 2024. This page says which pixels are counted. [`whole`](whole/README.md), [`season`](season/README.md), [`grounded`](grounded/README.md), [`drought`](drought/README.md), [`../whole`](../whole/README.md) and entry 58 of [`../completions`](../completions/rule.md) follow it.

## The rule

There are maps of 2017, 2018 and so on, at least eight and with no year left out. The map of year *j* covers July of *j* to June of *j* + 1, and the season of year *j* is its kharif. A year without a map has no season.

1. A pixel of the watershed has data in a year when the map of that year has one of the classes 1 to 13 for it. Class 0, any other value, and a place beyond the map are no data.
2. The common land of the season of year *j* is all pixels of the watershed that have data in each of the eight years from 2017 and in year *j*.
3. The area sown is the area of the pixels of the common land with class 8, 10 or 11 in year *j*. These are one crop in kharif, two crops and three crops.
4. The usual area is the mean over the eight years of the area of the pixels of the same common land with class 8, 10 or 11 in that year.
5. With eight maps or more, both are missing when the common land has no area, and only then.
6. Beside each season stand the area of its common land and the area of all land of the watershed in year *j*, with data or without. All land is taken from the pixels of year *j*. Where the maps are read as files, those are the pixels inside the outline, the same in each year, also beyond the map. A program that is given the pixels of each year as a list can have other pixels in another year, and then all land differs too.

Both sides speak of the same pixels. So the usual area is not one figure of the watershed: it can differ from season to season, because the common land does.

There is no least share of the land that has to be compared. A season with one pixel of common land has an area sown and a usual area, and rule 6 shows the reader that it is one pixel. Whether there should be a least share is open.

With fewer than eight maps there is no usual area. Rule 5 does not speak of that case: drought is refused as a whole, with no season and no areas beside it. So it is when a watershed has more than 10,000 km2 in a year, or when a number of the weather is not valid. Entry 58 of `../completions` also gives no areas when more than 5,000 km2 of the common land are sown in one of the years. The limits are those of the drought classes: the area sown is compared with 75 and 85 percent of the usual area, with whole numbers and without rounding. For this, the programs give both sides 8 times: 8 times the area sown, and the sum of the eight years.

An area sown or a usual area that is missing counts as no sign of drought, and so does a usual area of 0.

## Examples

Each row is a pixel with its area and its values in the maps of 2017 to 2026. `-` is no data. Class 8 is one crop in kharif, 9 is one crop in another season, 10 and 11 are two and three crops, and 6 is trees. Areas are in any unit. `area_sown.py` in `../whole` reads these tables and works them out again.

### No pixel is missing

| Pixel | Area | 2017 | 2018 | 2019 | 2020 | 2021 | 2022 | 2023 | 2024 | 2025 | 2026 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| A | 100 | 8 | 8 | 8 | 8 | 8 | 8 | 8 | 8 | 9 | 8 |
| B | 100 | 10 | 10 | 9 | 9 | 11 | 11 | 10 | 10 | 10 | 10 |
| C | 50 | 6 | 6 | 6 | 6 | 6 | 6 | 6 | 6 | 6 | 6 |

| Season | Area sown | Usual area | Common land | All land |
|---|---|---|---|---|
| 2017 | 200 | 175 | 250 | 250 |
| 2019 | 100 | 175 | 250 | 250 |
| 2025 | 100 | 175 | 250 | 250 |

B has a crop in kharif in six of the eight years, so the usual area is 100 + 75. In 2025 A has class 9, which is not kharif.

### One pixel is missing in one of the eight years

| Pixel | Area | 2017 | 2018 | 2019 | 2020 | 2021 | 2022 | 2023 | 2024 | 2025 | 2026 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| A | 100 | 8 | 8 | 8 | 8 | 8 | 8 | 8 | 8 | 9 | 8 |
| B | 100 | 10 | 10 | - | 9 | 11 | 11 | 10 | 10 | 10 | 10 |
| C | 50 | 6 | 6 | 6 | 6 | 6 | 6 | 6 | 6 | 6 | 6 |

| Season | Area sown | Usual area | Common land | All land |
|---|---|---|---|---|
| 2017 | 100 | 100 | 150 | 250 |
| 2025 | 0 | 100 | 150 | 250 |
| 2026 | 100 | 100 | 150 | 250 |

B is left out of every season, on both sides. In 2025 nothing was sown on the land that is compared, although B had two crops.

### One pixel is missing only in the year of the season

| Pixel | Area | 2017 | 2018 | 2019 | 2020 | 2021 | 2022 | 2023 | 2024 | 2025 | 2026 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| A | 100 | 8 | 8 | 8 | 8 | 8 | 8 | 8 | 8 | 8 | 8 |
| B | 100 | 10 | 10 | 9 | 9 | 11 | 11 | 10 | 10 | - | 10 |
| C | 50 | 6 | 6 | 6 | 6 | 6 | 6 | 6 | 6 | 6 | 6 |

| Season | Area sown | Usual area | Common land | All land |
|---|---|---|---|---|
| 2018 | 200 | 175 | 250 | 250 |
| 2025 | 100 | 100 | 150 | 250 |
| 2026 | 200 | 175 | 250 | 250 |

B leaves the usual area of 2025 and that of no other season. If it stayed in the usual area, 2025 would have 100 of 175 and look like a drought, although A was sown as in each year.

### The year of the season is one of the eight

| Pixel | Area | 2017 | 2018 | 2019 | 2020 | 2021 | 2022 | 2023 | 2024 | 2025 | 2026 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| A | 100 | 8 | 8 | 8 | 6 | 8 | 8 | 8 | 8 | 8 | 8 |
| B | 80 | 8 | 8 | 8 | - | 8 | 8 | 8 | 8 | 8 | 8 |

| Season | Area sown | Usual area | Common land | All land |
|---|---|---|---|---|
| 2020 | 0 | 87.5 | 100 | 180 |
| 2021 | 100 | 87.5 | 100 | 180 |

The season of 2020 is part of its own usual area. A pixel that is missing in 2020 is missing in one of the eight years, so it leaves all seasons.

### No common land

| Pixel | Area | 2017 | 2018 | 2019 | 2020 | 2021 | 2022 | 2023 | 2024 | 2025 | 2026 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| A | 100 | - | 8 | 8 | 8 | 8 | 8 | 8 | 8 | 8 | 8 |
| B | 80 | 8 | 8 | 8 | 8 | 8 | 8 | - | 8 | 8 | 8 |

| Season | Area sown | Usual area | Common land | All land |
|---|---|---|---|---|
| 2018 | missing | missing | 0 | 180 |
| 2025 | missing | missing | 0 | 180 |

Each year has land with data, but no pixel has data in all of them.

### Common land without a crop in kharif

| Pixel | Area | 2017 | 2018 | 2019 | 2020 | 2021 | 2022 | 2023 | 2024 | 2025 | 2026 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| A | 100 | 6 | 6 | 6 | 6 | 6 | 6 | 6 | 6 | 8 | 6 |
| B | 80 | 8 | 8 | 8 | 8 | 8 | 8 | 8 | - | 8 | 8 |

| Season | Area sown | Usual area | Common land | All land |
|---|---|---|---|---|
| 2025 | 100 | 0 | 100 | 180 |
| 2026 | 0 | 0 | 100 | 180 |

Both areas are known here. A usual area of 0 has no percent, so it is no sign of drought.

## Where another rule stands

[`../join`](../join/README.md) and the page and browser programs that use it have the areas of classes and no pixels. Common land cannot be worked out from these. There a pixel without data makes the area sown of its year missing, and one in the eight years makes the usual area missing for each season. When no pixel of the watershed is without data, the two rules give the same figures (`as_in_join` in [`pixel_laws.ml`](../whole/pixel_laws.ml)).

## What a reader has to look at

**How much land was compared, and where the rest lies.** The area of the common land beside each season says how much. We made gaps in the maps of the 114 watersheds of Chintamani and counted the seasons, of 1,026, in which the level of the area sown changes:

| Pixels without data | Seasons with another level |
|---|---|
| The north third of each watershed, in 2019 alone | 38, of which 34 are of other years than 2019 |
| The same third, in any one of the other seven years from 2017 to 2024 | 38 for each |
| The same third, in 2025 alone | 1 |
| A third of the pixels, scattered, in 2019 alone | 0 to 3 in twelve random draws |
| All but the south fiftieth of each watershed, in 2019 alone | 194 |

So one cloudy year among the eight can move every season, and a gap in one place does more harm than as many pixels missing here and there.

**A season is part of its own usual area.** This holds for the seasons of 2017 to 2024. A bad season lowers the area that it is compared with, so it is severe only at 72.4 percent of the mean of the other seven years or less, and not at 75. Moderate begins below 83.2 percent of that mean and not below 85. A season from 2025 is compared with all eight years and has the limits as they are written. In Chintamani 31 of the 912 seasons from 2017 to 2024 would have a worse level if each were left out of its own usual area, and none a better one. Whether it should be left out is a question for a hydrologist.

**Which land the figures speak of.** The area sown is that of the common land and not of the watershed. The crop figures beside it use all land. So the two can differ for the same season.
