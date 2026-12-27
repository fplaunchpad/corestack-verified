# Land cover on terrain: a second program, the project's code and the published layers

CoRE Stack labels the terrain of a watershed, and the land cover of its plains and slopes, by the nearest of fixed centres. `second.py` is the rule of [`terrain_draft.txt`](../../experiments/reuse/terrain_draft.txt) once more, in exact arithmetic. It was written without looking at the proved code, `native/terrain`. 27 December 2026; project code at d5cdc25d. Everything here is a test, not a proof.

## Results for Chintamani, 114 watersheds

| | Result |
|---|---|
| The draft, from 10 m pixels, against the published layers | all labels equal: 114 terrain, 114 plains, 5 slopes, and no slopes label for the other 109 |
| Published terrain shares | exact: the numbers of 30 m pixels behind them are ours in all 114 |
| Published shares of plains and slopes | exact in the 23 watersheds where every pixel has a landform, up to 0.16 points apart in the others |
| Years of the published layers | 2023, 2024 and 2025, with a tie going to the smallest class number. No other three years and no other tie rule fits |
| The project's code on the same files, numbers of pixels and exact centres | same labels, shares within 1.4e-14 points |
| The landform the project gives a 10 m pixel | the one in `landform.bin`, for all 14,565,718 pixels |
| The project's code on 2,133 random small watersheds, with the centres of all 20 zones | 1,880 the same. The other 253 are the fault below |
| The files of `inputs.py` and `class-areas clip` against the raw rasters and boundaries | no pixel, area or centre differs |

**The differences from the published shares.** The published landform raster is cut at the edge of the tehsil. 35,181 pixels of 10 m are inside a watershed but under a 30 m pixel whose centre is in none, so they have no landform here. Another 999 are under gaps in the raster. The published layers of plains and slopes count more pixels than we do, never more than these, in total and for each group of land. So they were probably made from the raster of the whole country, which the local code reads. We do not have that raster and could not check it.

**A fault: the order of the years matters** ([#968](https://github.com/fplaunchpad/core-stack-backend/issues/968), fix in [#969](https://github.com/fplaunchpad/core-stack-backend/pull/969)). If the first of the three years has no data, the project leaves the pixel out, also from the divisor. If the second or third has none, the pixel stays, with the class of the other two. Five pixels of kharif crop and five of trees, all plains, give 100% kharif crop when the trees have no data in the first year, and 50% when it is the second or third. The cause is `mask(..., filled=False)` on the first map (`lulc_on_plain_cluster_local.py:63` and `:72`, `lulc_on_slope_cluster_local.py:62` and `:71`), which also masks pixels without data. Chintamani has no missing data, so its labels are not affected.

**Land without a class in any year.** The draft counts it in the divisor. In the project it depends on the value: a pixel that is 0 in all years is left out, by the same mask, and a pixel with only values above 13 stays in the divisor. In `second.py` it is a choice for all such land, `empty='count'` or `empty='leave'`.

## What each CHOICE does to the labels

Watersheds of 114 whose label differs from the draft's:

| Choice | Terrain | Plains | Slopes |
|---|---|---|---|
| Landform 3 a valley, 9 a ridge, or both | 0 | 0 | 0 |
| A tie goes to the latest year | 0 | 50 | 0 |
| A tie gives no class | 0 | 31 | 0 |
| Divisor: the plains or slopes alone | 0 | 2 | 0 |
| Land without a class in any year left out | 0 | 0 | 0 |
| The last of equally near centres | 0 | 0 | 0 |
| Centres and shares not rounded | 0 | 0 | 0 |
| Each pixel counts the same, not by its area | 0 | 0 | 0 |
| More than 0 ha (the smallest has 501 ha) | 0 | 0 | 0 |
| More than 1,000 ha | 0 | 58 lose it | 2 lose it |
| Slopes labelled for every terrain | 0 | 0 | 109 get one |
| Years 2022 to 2024 | 0 | 21 | 0 |
| Other three years from 2017 on | 0 | 32 to 71 | 0 |
| 2025 alone | 0 | 76 | 0 |

The tie rule matters most. Of the pixels on plains, 16.7% have three different classes in the three years. The class numbers then decide: single kharif is 8 and double crop 10, so "smallest" makes 74 watersheds single-cropped and 21 double-cropped, and "latest" makes it 24 and 66.

Many plains labels are close to another one: in 13 watersheds a change of the shares by 1 point can be enough, in 52 by 5 points. The nearest is 2_31872, at 0.07 points. For the terrain the nearest is at 0.69, for the slopes at 29.

**Zone.** The polygons of the agro-ecological zones are not in the checkout, so we could not run the project's choice of a zone. Of the 20 zones only zone 8 has the numbers and names of the published labels. The choice was therefore zone 8.

**Equal distances.** With whole shares and the rounded centres of zone 8, a tie with label 0 cannot happen, for terrain, plains or slopes: twice a whole number would have to be odd. Between the other centres it can. The project works in floating point, and at an exact tie of rounded centres it took the first one in 105 of 200 cases.

## 30 m and 10 m

- The grids fit: a 30 m pixel is three by three pixels of 10 m, and no centre of a 10 m pixel is nearer to an edge than a sixth of a 30 m pixel. So "the landform under the centre" has one answer, and rounding cannot change it. This is so for the published raster of Chintamani. Another raster has to be checked again; `inputs.py` prints the numbers.
- What decides pixels is the edge of the watershed. At 30 m a pixel belongs where its own centre is, at 10 m each of the nine belongs where its own centre is.
- The terrain does not have to be counted at 30 m. From the 10 m pixels the shares differ by up to 0.33 points, 0.32 by ground area, and no label changes. For the published shares themselves it has to be 30 m pixels, by number.

## What this cannot show

- `second.py` is from the draft, and the draft is from the project's code. A wrong idea in both, such as landform 9 as a valley, shows no difference. That the centres are right is not tested.
- Fractions of the terrain from 10 m pixels are allowed to differ from the published ones by as much as the pixels at the edge of a watershed could change. This is a wide bound. The other bounds in `published.py` are tight.
- The landforms are taken from the published raster. How they are made from elevation is not looked at.
- The project's code and ours get the same rasters and the same polygons. An error in those is in both.
- `published.py`, `choices.py`, `project.py` and `native/terrain/compare.py` all read the files of `inputs.py`. A mistake in those can be on both sides of a comparison, so `check_inputs.py` makes them again in another way. Both read the rasters and polygons with rasterio and geopandas.
- The random watersheds for the project have pixels of one size. Rows of different areas and equal distances are tested only within `second.py`, by the two ways of adding up and by examples worked out by hand.
- One tehsil, where only two of four terrain labels and one of two slopes labels occur.

## Files

| File | What it does |
|---|---|
| `second.py` | The rule. `watershed` takes pixels one by one, `tally` arrays, `cases` makes random watersheds. `Choices` has every CHOICE. Run alone, it compares `watershed` with `tally`, and both with examples worked out by hand |
| `inputs.py` | Pixels of Chintamani and the table of centres, into `native/build/terrain`. The format is at the top of the file: 254 is outside, 255 has no landform |
| `check_inputs.py` | The files of `inputs.py` against the raw rasters and boundaries, without using `inputs.py` |
| `published.py` | Against the published layers |
| `project.py` | Against the project's functions from the checkout |
| `breaks.py` | 23 mistakes put into copies of `inputs.py` and `second.py`. Each has to be caught by the tests named for it |
| `choices.py` | The table of choices |

All but `choices.py` exit with 1 when something is not as it should be. `published.py` allows only what the missing pixels at the edge of the tehsil, rounding, and the change of pixel area with latitude can explain.

**Areas of rows.** The areas in `coarse.json` are the exact ones, worked out with 50 digits, rounded to whole square centimetres, in all 18,251 rows. Two rows of the raster, 150 and 402, are within 0.001 cm2 of where rounding turns. The usual formula with `log((1 + x) / (1 - x))` in floating point has errors of up to 0.002 cm2 and gets them wrong by 1 cm2, which is 21 rows of watersheds. With `arctanh`, as in `inputs.py`, the errors are below 0.0003.

To run, from the top of the repository, after `class-areas clip` as in [`native/whole`](../../native/whole/README.md). All but `second.py` need rasterio and geopandas. All together take about two minutes, without `breaks.py`, which takes eight.

```sh
P=native/build/whole/data/pixels.json; W=native/build/terrain; T=native/build/terrain-scout/published
L=native/build/india/layer.zip; C=.tools/core-stack-backend
python reference/terrain/second.py 3000
python reference/terrain/inputs.py $C $P $T $L $W
python reference/terrain/check_inputs.py $C native/build/india $L $P $W $T
python reference/terrain/published.py $P $W $T
python reference/terrain/choices.py $P $W
python reference/terrain/project.py $C native/build/india $L $P $W $T 2400 7
python reference/terrain/breaks.py $C native/build/india $L $P $W $T
```

`$W/centres.json` has the centres of all zones, taken from the checkout. It stays out of the repository.
