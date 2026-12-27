# Which 500 m pixels are cropland

The drought stage takes the mean of its vegetation and moisture indices over the cropland pixels of a watershed. This finds them from the land cover maps of 10 m for 2017 to 2024. The rule, its open points and what we found in CoRE Stack are in [`rule.md`](rule.md).

## Run

    ./build.sh                                          # proofs, runner and known answers, 20 s
    ../build/cropland/edges                             # 76 known answers
    ../../.tools/venv/bin/python compare.py             # Chintamani, 10 to 20 s, longer the first time
    ../../.tools/venv/bin/python test.py                # 2,000 made-up inputs, 6 s
    python3 breaks.py                                   # 70 mistakes; `code`, `both` and `run` can run side by side
    PYTHON core_stack.py                                # CoRE Stack's own code, 10 s; needs rasterio, and compare.py first

| File | What it has |
|---|---|
| `cropland_spec.ml` | The definition, what is accepted, and when an answer is right |
| `cropland_laws.ml` | Which rows and columns of the maps an image pixel holds; counting only those is enough |
| `cropland_kernel.ml` | The code. `run` is the contract |
| `cropland_meaning.ml` | The definition in other words, and what the answer says of each pixel. Not run |
| `run.ml`, `data.py` | Reads and writes files. Not proved |
| `second.py`, `test.py`, `compare.py`, `edges.ml`, `breaks.py`, `core_stack.py` | Tests |

`cells_spec.ml` of `source/season`, with the projection, and the files of `areas/` and `outline/` are copied unchanged.

## What is proved

From the bytes of the maps, their years, the numbers of their grid as in the file (*m* × 2^*e* degrees), and the grid and rectangle of the images, to two numbers for each image pixel: whether it is cropland, and in how many of the years it has data.

- **Each pixel** (`each_pixel`, `lengths`). The figure at the place of row *r* and column *c* is 1 exactly when some of the land there is sown in the rains and no other class is ahead of it. There are as many figures as pixels. The statement speaks of counts of map pixels by place and class, and of no array but the answer.
- **No map pixel is lost or counted twice** (`one_vote`, `every_map`). A map pixel counts for the one image pixel that holds its centre and for its own class. For each year, the pixels counted, those without data and those with a centre outside the images add up to the bytes of the map.
- **Refusals** (`right`, `answered`). A refusal names one of six conditions, and that condition is false: the years, the numbers of the grid, one grid for all maps, a byte for each pixel, between the poles, the size of the images. Input that meets all six is not refused.
- **Nothing is rounded** except in the projection, which is part of the definition. Shares are compared as fractions of `Bigint`, whose denominators are products of up to nine numbers. Counts stay below 10^12.

The second description is proved equal to the first:

| Question | First | Second |
|---|---|---|
| Which image pixel holds a centre | between its four sides | distance from the corner in pixels, rounded down (`which_pixel`) |
| Where a centre is | half a pixel from the corner | in the middle between two sides (`middle`) |
| Which classes are kharif | 8, 10, 11 | what grows in which season (`which_crops`, `its_crops`) |
| Mean over the years with data, ties | fractions, added and divided | how far kharif is ahead, summed over the years without a division; 0 is enough (`which_land`) |
| Years with data | the sum of the twelve classes is above 0 | maps with a pixel of any class there (`which_years`) |

`which_land` also shows that the number of years cancels: whether the mean is over the years with data or over all eight does not change which pixels are cropland.

## What is given

- The bytes and grids of the maps, and the grid of the images. Python reads the files.
- The projection of `source/season`: its twelve terms of the cosine are a definition, and nothing says how near they are to the cosine.
- Vox, Z3, the C code of `Bigint`, and the library functions on strings that `outline/` declares as total.

## What the contract does not say

- That the maps are of the years and the place that are stated, or that the images are MODIS images. Maps of another place give 0 years with data, and that is all that shows it.
- How much of an image pixel the maps cover. In Chintamani a pixel of a watershed at the border has 765 map pixels, where a whole one has about 2,190.
- That `run` ends: memory can run out, and it stops if `Iarray.of_list` fills an array wrongly.

## Tests

- **Chintamani**, `compare.py`: all 11,858 pixels have the flag and the years of `drought.py`, and all 114 watersheds the same list (6,579 pixels, 4,843 of them cropland). One of them is exactly level: 8,444 pixels of kharif and 8,444 of trees over eight years. The next smallest gap between two shares is 6 × 10^-5.
- **CoRE Stack's code** on the same maps, `core_stack.py`: no difference in the 7,031 pixels with data.
- **Made-up maps**, `test.py`, against exact fractions: 1,383 answered, with 1,486 cropland pixels, 1,971 others and 10,877 without data; 219 level with another class; 2,144 with data in some years only; 580 centres on a line between columns and 5,593 between rows. 617 are refused, for all six reasons. No difference. It fails when one of these never occurs.
- **`breaks.py`**: all 70 mistakes are found: 28 in the code, by the proofs; 37 in the definition, with the code where it says the same, by the proofs; 5 in `run.ml`, by `test.py`. For the side on which a centre on a line falls, only the definition was changed, and there the laws reject it.

`rule.md`, the program and `second.py` are by one author. Against a wrong reading of the rule there are the two older programs.

## How it goes on

**Into the drought argument of `source/season`.** `Cells_spec.site.cropland` is an array of 0 and 1 for each pixel of the images, row by row. `figures.cropland` is that array, for the same `grid` and `images`. A join takes the maps in place of `cropland`, calls `run`, and builds the site from the answer. `lengths` and `each_pixel` give what its condition `Land` asks for. Its definition `put` can then say `is_cropland (tallies ...)` where it reads the array. Two things are to be decided there: whether to refuse a watershed with a pixel that has data in fewer than eight years, which `seen` shows, and whether the 10 m maps of `classes_spec.ml`, cut to a watershed, are to be those given here.

**The area sown as a share of the usual area** can come from the same counts. For a watershed it is the sum of the kharif pixels of the season, over the sum of usual share × pixels with data. `tallies` has both for 2017 to 2024. Missing are: the map of a season outside these years, such as 2025, which may not enter the mean; a figure with a count for each pixel and year; and a quotient with a denominator that differs by pixel. There the number of years does not cancel, so leaving out years without data matters.

## Size and time

By `experiments/reuse/count.py`: 269 lines of definition (130 for the contract, the others for the second description and the laws), 470 of law, 211 of proved code, 29 not proved and 550 of test. Chintamani, 182 million bytes, takes 5 s of processor time. The times above are for a machine with other work on it; `breaks.py` took 20 s for `code`, 107 s for `both` and 12 s for `run`, with two at a time.
