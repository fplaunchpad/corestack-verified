# From the heights of the land to the labels of terrain and land cover

One contract from the numbers of an outline, a raster of heights on its own grid, the slopes, three yearly rasters of land cover and the ground areas, to the terrain, plains and slopes figures of [`native/terrain`](../../terrain/README.md). It joins [`native/landforms`](../../landforms/README.md) to [`../terrain`](../terrain/README.md).

```
bash native/source/relief/build.sh          # about a minute, needs the Vox compiler in .tools/vox and z3
python native/source/relief/test.py made native/build    # 3,000 watersheds, 3 minutes, needs numpy
python native/source/relief/test.py real native/build    # 4 minutes, needs rasterio, geopandas and build/landforms/run
python native/source/relief/breaks.py       # 7 minutes, two at a time; breaks.py WORD runs a part
```

`run.ml` explains the arguments of `native/build/source-relief/run`.

| File | What it has |
|---|---|
| `relief_spec.ml` | Rings, positions, sums and slopes of `native/landforms`, said for the places of a grid without ends |
| `relief_source.ml` | What goes in, and the contract `right` |
| `relief_laws.ml` | A map that has the numbers of the places of a window has the rings and the sums of the plane |
| `relief_join.ml` | The program `labels` |
| `relief_meaning.ml` | What the contract says of figures, pixels and refusals, in other words than the contract |
| `run.ml` | Reads and writes files. Not proved |
| `real.py`, `test.py`, `breaks.py` | Tests |

## What is proved

`labels how source` gives an answer with `right how source answer`. For figures this says:

- **The zone** has the pixels of the landforms' grid with their centre in the outline, those that hold the centre of a land cover pixel that is in the outline, and no others (`zone_is`). So each land cover pixel of the watershed has a landform below it, or a code that says why not (`landform_below`). The terrain figure counts the pixels of the zone with their own centre in the outline. Plains and slopes count land cover pixels.
- **The height** of a pixel is the number of the raster of heights under its centre, as it is, also below the sea (`height_found`). A centre on a line belongs to the pixel south or east of it.
- **The position** is the height less the mean over the ring, added up over places of the grid. With `clip` the ring has heights of the zone alone, and without it all heights.
- **Mean, deviation and limit** are taken over the zone, as sums over the plane. They are reported with the figures.
- **The slope** is a given level for each pixel of the landforms' grid, or is worked out on the grid of the heights. Then it is the slope of the pixel of the heights that has the centre, from its own four neighbours in that raster and the size of a pixel in its row (`slope_is`). The neighbours can be outside the watershed. If one is missing there is no slope.
- **The landform** follows by the scale and the classes of `Landforms_spec`. Terrain, plains and slopes are then counted as in `../terrain`: codes and areas are proved to be those of its definitions, for any map that shows these landforms (`same_codes`, `same_areas`).
- **How much is there**: the pixels of the zone, and of these the ones with a landform, with 13 and with 14.

The statement names no map in between, no window and no first row. The definition of the figures takes the area of a row as an argument (`figures_right`), and so does the part of the program that works them out (`figures`). Here the areas come from the arrays that are given, and in [`../grounded`](../grounded/README.md) from the ellipsoid.

**A pixel without a landform** has 14 when it has no height, when a ring has none, or when the slope decides and is missing. It has 13 when the slope decides and is too near to 5, 6 or 20 degrees to tell. It counts in the whole area of the watershed, `total`. It is in no kind of terrain, so it is not in `whole`, by which shares are divided (`without_position`). A pixel of the land cover above it is on neither the plains nor the slopes (`on_no_side`).

**Said twice.** `relief_meaning.ml` says what each choice of the caller decides (`scale_is`, `figures_are`), which height, slope and landform a pixel has, and what each pixel counts, in other words than the contract. It is compiled before the program, so that a mistake that definition and program share can be rejected there.

**A refusal** has a reason that is true, and no figures. `refused_is`, here and in `../terrain`, says each reason in the numbers of the input. `accepted_when` says what is enough to be accepted. **Accepted input is answered** (`answered`), if the program ends, except for: a row without a ground area, a watershed with land cover pixels and none of the landforms by centre, a land cover pixel of the watershed that is above no pixel of the landforms' grid (`Nowhere`), a pixel that a slope comes from without a size, a watershed above 40,000 km2, one that begins before the first row or column of the landforms' grid, and one with more than 40,000 rows or columns together with the margin for the rings. Rows of heights of different length are refused (`Uneven`).

## What had to be proved about `native/landforms`

Its contract is about arrays, counted from their own first row. These were missing:

1. A ring sum and a position in an array are those of the places of the grid, when the array has the numbers of all places that the ring reaches (`rows_same`, `position_same`).
2. Without `clip`, a margin of the larger outer radius is enough. With it none is needed (`seen_there`).
3. A position is a function: its definition says when a number is right, and a statement by places needs the number itself (`Round.is_nearest`).
4. Number, sum and squares of an array are those of the plane, when nothing outside the window has a number (`sums_are`).
5. What the zone is, by places. `native/landforms` takes any map of 0 and 1. That one covers all pixels that the labels ask for had to be said on two grids (`zone_in`, `never_lacks`).
6. The class of an array is the landform of the place (`class_there`), and 15 outside the window (`landform_of`).

`Handover.hand_over` was not needed: the join writes the codes from the proved landform of each place. Of the hand-over it uses only `no_kind`.

## How to read the figures

- **`same_unrounded` says one thing**: the label would be the same if shares were not rounded. It is also true when nothing has a landform, or when the heights are of another place. `native/terrain` calls it `safe`. Read `zone`, `formed`, `untold` and `without` beside it: a label is worth as much as the part of the zone that has a landform.
- **Rings are circles in pixels, not in metres.** Where a pixel is not as wide as it is high, they are ellipses on the ground.
- **The edge.** With `clip`, a ring at the edge of the watershed sees one side of a hill alone. So an even slope gets ridges and valleys there.
- **Whole centimetres.** On almost level or quite even land, positions are of the size of the rounding, and the limit adapts to them. So land without any ridge can get ridges and valleys.
- **The landforms depend on the grid of the land cover**, since the zone does. Other land cover can change the limit and so the landform of a pixel.

## Slopes, and where they are taken

CoRE Stack takes the slope on the grid that its heights have, and moves it to other grids afterwards (`computing/terrain_descriptor/terrain_utils.py`, line 64: `ee.Terrain.slope` of the mosaic, before anything is clipped). This contract does the same. Line 9 there gives the heights a grid of 30 m in EPSG:3857 first. Its rows are not evenly spaced in degrees, so for the published map the slopes have to be given as levels, and the step to that grid is not in the proof.

Taking the heights one pixel of the landforms away on each side, and dividing by two such pixels, is wrong when the heights are on another grid. In Chintamani both heights are then of neighbours and not two apart in 82 of 1,398 columns and 108 of 1,814 rows, and that part of the slope is halved. It gives another landform to 7,936 of 1,665,860 pixels and changes 1,657 of 2,508 areas, a share by up to 0.74 points, and no label. With the slopes as in the published map, which come as levels, nothing depends on this.

## What is given, and what the contract does not say

- That the heights are in centimetres and of this place, and that all grids are in the same coordinates. The contract compares numbers of grids, not their meaning.
- The slopes, when they are given as levels. Earth Engine's slope for the published map is on a grid of 30 m in EPSG:3857, and that step is not in the proof. With slopes from the heights, the width and height of the pixels are given. Nothing compares them with the ground areas, which are of another grid, or with the degrees of the grid.
- The ground areas of the rows, and reading the files. The runner takes heights as whole numbers. `real.py` rounds FABDEM's metres to centimetres.
- That the zone is every pixel that the outline touches, as CoRE Stack has it. A pixel that the outline only cuts at a corner can be missing. That no other pixel is in it is likely and not proved. In Chintamani the two are the same: see below.
- A pixel of the watershed beyond the heights has no height, and no refusal.
- With two faults, which one is named is not said. That `labels` ends with an answer is not proved: `Iarray.append` is not known to be total, `Limits.tenth` of `native/landforms` stops when floating point is wrong by more than a millionth in a power of ten, and a `failwith` or an endless loop would pass the proof.
- That 5, 6 and 20 degrees are the numbers in `Landforms_spec` is proved in Lean. `build.sh` compares the numbers.

## The choice of the zone

`native/landforms` takes the zone as it is given, and mean, deviation, limit and rings are over it. CoRE Stack clips the heights to the outline, which keeps every pixel that the outline touches. `real.py` compares three zones over the 114 watersheds of Chintamani, with the slopes of the published map:

| Zone | Pixels | Without a landform, own centre in the outline | Divisors of plains and slopes together |
|---|---|---|---|
| by centre | 1,618,443 | 166 | 2,545.29 km2 |
| this one | 1,665,860 | 111, as many as in the published map | 2,570.43 km2 |
| every pixel touched | 1,665,860, the same pixels in each watershed | the same | the same |

Against the zone by centre, 1,905 of 2,508 areas change, a share by up to 0.93 points, and none of the 342 labels. In the row by centre, a pixel that is asked for and is not in the zone counts as one without a landform.

## Tests

- **Made-up input**: 3,000 watersheds with heights, landforms and land cover on three grids, other rings and limits, gaps, and slopes of both kinds, against a second program. It puts `native/landforms/second.py` and the second program of `../terrain` together. Some land is even with a slope near 5, 6 or 20 degrees, and some has pits with a rim, for landforms 3 and 9, which are rare all the same: 38 and 21 pixels. No figure, limit, sum, count or refusal differs. In 1,972 the zone has pixels that are not in it by their centre, and 70 have no pixel of the landforms by its centre. 2,311 inputs with one fault are each refused for that fault.
- **Files**: 25 made-up watersheds as files, with slopes from heights and from levels, so that reading, ground areas and sizes of pixels are tested. The heights are on a grid of their own, some are missing or above 10 km, and slopes are as close to the limits as whole centimetres come. None differs. A file with a byte too few or too many is not read.
- **Chintamani**, 114 watersheds, heights of FABDEM, by area and by number, with slopes as in the published map and with slopes from the heights: none of 2,850 fields in each of the four runs differs from `../terrain` with the maps that `native/landforms/run` makes for the same zones. 1,665,749 of 1,665,860 pixels of the zones have a landform, 111 have 14 and none has 13.
- **Published labels**: all three are the same for all 114 watersheds, with both slopes.
- **`breaks.py`**: a proof rejects 45 mistakes, and the second description 43 more that definition and program can share. The changes that two reviews made to both are among these. That is a list of mistakes, not a measure of what can still be wrong. 5 pass the proof, since the program stops or goes on for ever, and 19 are in reading. The made-up watersheds notice all 24. `lean/same.py` notices a limit of 5 degrees that is another angle.
