# Which 500 m pixels are cropland

The drought stage takes the mean of its vegetation and moisture indices over the cropland pixels of a watershed. This finds them from the land cover maps of 10 m for 2017 to 2024. The rule, its open points and what we found in CoRE Stack are in [`rule.md`](rule.md).

## Run

    ./build.sh                                          # proofs, runner and known answers, 30 s
    ../build/cropland/edges                             # 111 known answers
    ../../.tools/venv/bin/python compare.py             # Chintamani, 10 to 20 s, longer the first time
    ../../.tools/venv/bin/python test.py                # 2,000 made-up inputs, 6 s
    python3 breaks.py                                   # 128 mistakes, 8 min; or one of `code`, `both`, `run`, `reviews`
    PYTHON core_stack.py                                # CoRE Stack's own code, 10 s; needs rasterio, and compare.py first

| File | What it has |
|---|---|
| `cropland_spec.ml` | The definition, what is accepted, and when an answer is right |
| `cropland_laws.ml` | Which rows and columns of the maps an image pixel holds; counting only those is enough |
| `cropland_fill.ml` | Writes a list into an array, in a total function |
| `cropland_kernel.ml` | The code. `run` is the contract |
| `cropland_meaning.ml` | The definition in other words, and what the answer says of each pixel. Not run |
| `run.ml`, `data.py` | Reads and writes files. Not proved |
| `second.py`, `test.py`, `compare.py`, `edges.ml`, `breaks.py`, `core_stack.py` | Tests |

`cells_spec.ml` of `source/season`, with the projection, the files of `areas/` and `outline/`, and four of the Vox library are copied unchanged.

## What is proved

From the bytes of the maps, their years, the numbers of their grid as in the file (*m* × 2^*e* degrees), and the grid and rectangle of the images, to three numbers for each image pixel: whether it is cropland (`cropland`), in how many of the years it has data (`seen`), and how many map pixels in it have data, over all years (`known`).

- **Each pixel** (`each_pixel`, `lengths`). The flag at the place of row *r* and column *c* is 1 exactly when some of the land there has a crop in the rains and no other class is ahead of it. That is the most common class, or one level with it. It need not be most of the land. There are as many figures as pixels. The statement speaks of counts of map pixels by place and class, and of no array but the answer.
- **One map pixel with data in one year is enough for a flag.** `seen` counts years and does not show how much of the image pixel is covered. `known` shows it.
- **No map pixel is lost or counted twice** (`one_vote`, `every_map`). A map pixel counts for the one image pixel that holds its centre and for its own class. For each year, the pixels counted, those without data and those with a centre outside the images add up to the bytes of the map.
- **Where a map pixel is** (`its_place`, `every_centre`). For every row and column, the projected point is the middle between the four sides of that map pixel, with the cosine of the latitude of its own row. In an answer with figures every centre is less than 90 degrees from the equator and less than 180 from Greenwich.
- **Refusals** (`right`). A refusal names one of seven conditions, and that condition is false: the years, the numbers of the grid, one grid for all maps, a byte for each pixel, the latitudes, the longitudes, the size of the images.
- **What is enough** (`accepted`). Not refused are eight maps of 2017 to 2024 on one grid, whose numbers have exponents from -99 to 100, with 1 to 1,000,000 rows and columns, as many bytes as pixels, sides within 89 degrees of the equator and 180 of Greenwich, and images of 1 to 10,000 rows and columns that begin at most 1,000,000 of them from the corner of the grid. This is said in numbers and not by the conditions.
- **`run` is total.** It has an answer for every input, and it ends. It is given an array to write to, which `room` makes.
- **Nothing is rounded** except in the projection, which is part of the definition. Shares are compared as fractions of `Bigint`, whose denominators are products of up to nine numbers. Counts stay below 10^12 in a year.

The second description is proved equal to the first:

| Question | First | Second |
|---|---|---|
| Which image pixel holds a centre | between its four sides | distance from the corner in pixels, rounded down (`which_pixel`) |
| Where a centre is | half a pixel from the corner, projected | the middle between two sides, times metres per degree and the cosine of its row, rounded down (`its_place`) |
| Which classes are kharif | 8, 10, 11 | what grows in which season (`which_crops`, `its_crops`) |
| Mean over the years with data, ties | fractions, added and divided | how far kharif is ahead, summed over the years without a division; 0 is enough (`which_land`) |
| Years with data | the sum of the twelve classes is above 0 | maps with a pixel of any class there (`which_years`) |
| Map pixels with data | the sum of the twelve classes over the years | pixels of any class there, map by map (`which_known`) |

`which_land` also shows that the number of years cancels: whether the mean is over the years with data or over all eight does not change which pixels are cropland.

## What is given

- The bytes and grids of the maps, and the grid of the images. Python reads the files.
- The projection of `source/season`: its twelve terms of the cosine are a definition, and nothing says how near they are to the cosine.
- Vox, Z3, the C code of `Bigint`, the library functions on strings that `outline/` declares as total, and the arrays of the Vox library that are written in place (`borrow_iarray`).

## What the contract does not say

- That the maps are of the years and the place that are stated, or that the images are MODIS images. Maps of another place give 0 years with data, and that is all that shows it.
- How many map pixels a whole image pixel should have. `known` gives the number that has data. In Chintamani the least in a watershed is 6,120 over eight years, where the median is 17,552.
- That the machine has the memory. `room` makes the array for `run` with a library function that stops without it, and is the one function here that is not total. The lists in `run` use the stack, once for each image pixel.
- That maps with a side between 89 and 90 degrees from the equator are accepted. The known answers have such maps, and the law `accepted` stops at 89.

## Tests

- **Chintamani**, `compare.py`: all 11,858 pixels have the flag, the years and the number of map pixels of `drought.py`, and all 114 watersheds the same list (6,579 pixels, 4,843 of them cropland). One of them is exactly level: 8,444 pixels of kharif and 8,444 of trees over eight years. The next smallest gap between two shares is 6 × 10^-5.
- **CoRE Stack's code** on the same maps, `core_stack.py`: no difference in the 7,031 pixels with data.
- **Made-up maps**, `test.py`, against exact fractions: 1,397 answered, with 1,495 cropland pixels, 1,888 others and 10,974 without data; 207 level with another class; 2,101 with data in some years only; 584 centres on a line between columns and 5,529 between rows. 603 are refused, for all seven reasons. No difference. It fails when one of these never occurs.
- **Known answers**, `edges.ml`: among them maps of 1,000,000 columns and of 20,001 rows, rows at 60 and 30 degrees north, and maps from 91 to 440 degrees north, all refused.
- **`breaks.py`**: all 128 mistakes are found.
  - `code`, in the proved code alone: 34, all by Vox. Two of them make `run` stop or never end.
  - `both`, in the definition, with the code where it says the same: 47, all by the proofs. For the side on which a centre on a line falls, only the definition was changed.
  - `run`: 7 that Vox accepts, found by tests. Six are in `run.ml`, which is not proved, and one makes `room` stop.
  - `reviews`: the 40 changes of two reviewers. Vox rejects 38. It accepts the two in `run.ml` (A30, BC8), and `test.py` finds them.

`rule.md`, the program and `second.py` are by one author. Against a wrong reading of the rule there are the two older programs.

## How it goes on

**Into the drought argument of `source/season`.** `Cells_spec.site.cropland` is an array of 0 and 1 for each pixel of the images, row by row. `figures.cropland` is that array, for the same `grid` and `images`. A join takes the maps in place of `cropland`, calls `run`, and builds the site from the answer. `lengths` and `each_pixel` give what its condition `Land` asks for. Its definition `put` can then say `is_cropland (tallies ...)` where it reads the array. Two things are to be decided there: whether to refuse a watershed with a pixel that has data in fewer than eight years or in few map pixels, which `seen` and `known` show, and whether the 10 m maps of `classes_spec.ml`, cut to a watershed, are to be those given here.

**The area sown as a share of the usual area** can come from the same counts. For a watershed it is the sum of the kharif pixels of the season, over the sum of usual share × pixels with data. `tallies` has both for 2017 to 2024. Missing are: the map of a season outside these years, such as 2025, which may not enter the mean; a figure with a count for each pixel and year; and a quotient with a denominator that differs by pixel. There the number of years does not cancel, so leaving out years without data matters.

## Size and time

By `experiments/reuse/count.py`: 308 lines of definition (145 for the contract, the others for the second description and the laws), 656 of law, 238 of proved code, 29 not proved and 688 of test. Chintamani, 182 million bytes, takes 5 s of processor time. The times above are for a machine with other work on it, and `breaks.py` uses two processes.
