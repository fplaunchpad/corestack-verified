# A map on another grid

Step 2 of the [gaps between the raw data and the figures](../../experiments/coverage/README.md). A target pixel gets the value of the source pixel that holds its centre, and none outside the source. Or it gets the most frequent code of the source pixels whose centres it holds. The rule, its choices and examples are in [`rule.md`](rule.md). The first use is the published landforms of 30 m on the land cover grid of 10 m, for [`native/terrain`](../terrain/README.md).

```
bash native/regrid/build.sh                          # Vox compiler in .tools/vox and z3, 17 s
native/build/regrid/edges                            # checks with a known answer
python3 native/regrid/compare.py native/build random # made-up grids only, 10 s
PYTHON native/regrid/compare.py native/build         # with the real maps, 30 s; needs numpy and rasterio
python3 native/regrid/breaks.py                      # deliberate mistakes, a minute with 5 at once
```

| File | What it has |
|---|---|
| `grid_spec.ml` | The definition on one direction of a grid: centre, edge, source pixel, cuts |
| `grid_laws.ml` | What follows from it |
| `place.ml` | The code that finds source pixels and cuts, and checks lists of them |
| `regrid.ml` | Maps: the first form, what is accepted, what each place gets; `cell` and `take` for soil, slope and rain |
| `most.ml` | The most frequent code: votes, winner, the code in the map |
| `triple.ml` | Three by three: values and areas kept, and the way back |
| `terrain_from.ml` | The labels of `native/terrain` from the published landforms, in one contract |
| `run.ml`, `build.sh` | Reads and writes files. Not proved |
| `second.py`, `compare.py`, `edges.ml`, `breaks.py` | Tests |

## Exact numbers

Each number in a GeoTIFF is a binary number, so it is a whole number divided by a power of two. The runner brings the numbers of both grids to one unit and hands over whole numbers of any length (`Bigint`). Nothing is rounded from there on, and no place can overflow. `unit_free` and `unit_free_cut` prove that the unit changes neither a source pixel nor a cut. The north edge is handed over with the other sign, so that places grow with the rows.

This matters. The grid of 30 m is not three times that of 10 m: the ratio of the steps is 3.0000000000185 for the columns and 2.9999999999984 for the rows. Its corner is 0.0000004 of a 10 m pixel from a line of the other to the east or west, and 0.0000018 to the north or south. No fixed number of decimals is right for every pair of grids.

## What is proved

**First form.** `regrid edge input` gives an outcome with `right edge input outcome`. With status 0, for each pixel of the target:

- Its source pixel is the one that holds its centre, and it is -1 exactly when the centre is outside the source (`every_place`). There is only one (`unique`), and not both a pixel and -1 (`not_both`).
- In words without the lists: when source pixel (y, x) holds the centre, the target has the class of (y, x) (`arrives`). When none does, it has no data (`nothing_there`). The outline stays (`same_outline`). Beyond the target everything is outside.

Status 1 exactly when the input is refused. Steps above 0, and a map and an outline with a row for each row of their grid and a pixel for each column, are enough to be accepted (`enough`), and all of it is needed (`needed`). Without status 0 there is no map and no list (`nothing_given`).

`moved_from`, which is total, takes lists and a map that may hold anything, and gives an answer exactly when the input is accepted and they are right. Right in each place is all it asks for (`made_when`), and each value that `regrid` hands to `Iarray.init` is proved to be the right one for its place. That `Iarray.init` puts it there is not proved, so `regrid` checks. Vox has no array builder with a contract.

**Other values.** `take` gives the value of a sheet at the source pixel. That is the number at that place (`cell_inside`), and the missing value above, below and beside the sheet (`cell_outside`, `cell_beside`).

**Second form.** `most edge input codes` likewise. The source pixels that count for a target pixel are exactly those whose centres it holds, and no source pixel counts for two (`between_cuts`).

- Each source pixel has one vote, for its own code (`one_vote`), and the votes of two blocks add up, side by side or one below the other (`side_by_side`, `one_below`). So there is one way to count.
- The code in the map is one of the list. No code of the list has more votes, and none before it in the list has as many. The map has "no data" when no code of the list has a vote, or when code 14 is in the list and wins (`elected`; `wins` says it of the place in the list).
- A class in the result is that of a source pixel whose centre is in the target pixel (`seen`).
- Any list of codes from 1 to 14 is accepted, also an empty one, and no other (`list_enough`, `list_needed`).

**Laws of the grids.** A centre is at most half a source pixel from the centre of its source pixel (`within_half`). A grid on itself changes nothing (`itself`). A point on a line goes to the pixel that `first` or `last` says (`on_the_line`).

**Three by three.** All of this also holds for grids that fit only nearly: the drift between them, at both ends of the source, has to be below half a target pixel (`near`). An exact multiple has no drift (`exact`).

- Grids whose steps have just the ratio 3 and that begin together are such grids, for a source of up to 13,333 rows and columns (`by_three_when`).
- No value is lost: each part of a source pixel has its value (`kept`, for any whole ratio).
- When a source pixel has just the area of its nine parts, each class keeps its area (`areas_kept`). It is so for pixels of equal area. The areas are `Zone.area`, those of the pipelines.
- **Unequal areas.** They may differ from row to row. When a source pixel of a row and its nine parts differ by up to *d*, the area of a class differs by at most what it would have with pixels of the area *d* (`areas_near`). For Chintamani *d* is up to 2 cm2, only from rounding, and the areas of the landforms differ by at most 2 in 10^8.
- The most frequent code of the moved map, on the first grid, is the first map again (`back`).

**Sizes.** The laws hold for pixel numbers up to 10^15 and the code for sources of up to 10^12 pixels in a direction. Maps have at most 40,000 rows and columns, as in `Zone`. No sum overflows there.

**Landforms to labels.** `Terrain_from.labels` takes the published landforms once, with their grid, and the windows of a watershed on both grids. The window on the 30 m grid is given by its top row and left column, so it lies on the source's own pixels by construction. The program makes both maps that the labels need and calls `terrain_labels`. With labels:

- Each map, grid, area and year was used for what its name says (`counted_from`).
- The watershed's own 30 m pixels have the values of the source at `top + r` and `left + i` (`own_values`). Each pixel of the land cover was counted with the landform of the 30 m pixel that holds its centre (`counted_with`).
- The two windows are of one place. The own window is inside the source, and at each side the windows end at most one 30 m pixel apart (`joined`; `joined_when` for what is accepted). So the 30 m pixel under any pixel of the land cover is in the own window or next to it (`one_place`).

Otherwise there are no labels and no figures (`nothing_given`). For the 114 watersheds of Chintamani the sides are at most 2/3 of a 30 m pixel apart.

The areas are not tied to the grids. `own_ground` and `ground` are numbers by row that the caller gives, and nothing says that they are the areas of pixels at that latitude.

## Rain with the wrong edge

The published rain is about 4 km off, because its cells are said to begin elsewhere than they do ([#946](https://github.com/fplaunchpad/core-stack-backend/issues/946)). `moved` says what that does: with an edge that is wrong by a part of a cell, just that part of each cell gets the rain of the cell before or after it, for a move in either direction. `moved_somewhere` gives a point of each cell that does, with `first` and with `last`. For the move in the issue, 0.014 degrees west and 0.037 south, 37.9% of the rows and 14.9% of the columns of the 10 m map get another cell, so 47.1% of the pixels. With the edges of GSMaP, -180 and 90 with cells of 0.1 degree, `lists` agrees with `second.py`. We have only means of rain by watershed and not the cells, so no rain was moved.

No program can see from the numbers that an edge is wrong. The laws compare a grid with the true one.

## For a pipeline

| Use | Function | Units and missing values |
|---|---|---|
| Landforms to 10 m | `Terrain_from.labels`, or `regrid` with a year of land cover as outline | codes of `Zone`: 14 no data, 15 outside |
| Soil code, slope, rain | `sure_sources` for rows and columns, then `take` | any whole number; the caller names the missing one |
| Land cover to a coarser grid | `most` with the list of codes | 14 in the list lets missing data win |

Rows go from north to south and columns from west to east. A watershed is a window of the land cover grid: `Window.window` has the same centres (`same_centre`), so the window's own edge is never rounded, and the size that was asked for (`window_is`).

## Grids in metres

`GEE_Manager.py:604` moves forest maps of 30 m in degrees to 25 m in EPSG:6933. The two grids are parallel after all: in that projection *x* depends only on the longitude and *y* only on the latitude. So rows and columns stay separate questions. But the rows of the source are not evenly spaced in metres. *x* is the longitude times a constant with a root and π, and *y* has a sine and a logarithm of the latitude. A proof would need

1. `under` for a list of edges that only grow, in place of an even step. `unique`, `every_place` and `arrives` use no more than the order.
2. For each edge of a row two fractions with *y* between them, proved in Lean from bounds of the sine and the logarithm, and two for the constant of *x*.
3. A check that no target centre lies between the two fractions of an edge. Then the source pixel is certain, and otherwise the program says so.

A projection that turns the grid, such as UTM, mixes rows and columns. It needs the same for each pixel, in two directions.

Tried on the landforms of Chintamani: GDAL agrees with rows and columns taken by themselves for all 3,534,195 pixels, with its usual tolerance of 0.125 and with 0. `resample_raster` writes 0 where a target pixel has no source, here 3,883 pixels at the borders, and 0 is also a value of the forest maps. Every target pixel has the same area. A source pixel of 30 m gets one or two target pixels in each direction, so areas by class are not kept.

## What the contracts do not say

- That the grid of a file is right, or that both grids have the same datum. A shift in the input gives a shift in the result.
- That `regrid`, `most` and `labels` give a map. That `Iarray.init` fills in what it is given is not proved, nor that memory suffices. So they could stop, or answer with status 2 when the input is accepted. A program that always did so would pass the proofs. Neither was seen.
- That a map has values that make sense: a value other than 1 to 13 becomes "no data" without a word. The runner refuses such files.
- Which edge the publisher meant for a centre on a line. For the landforms, `first` and `last` give the same map.
- That the most frequent class stands for the pixel. Small losses disappear ([#950](https://github.com/fplaunchpad/core-stack-backend/issues/950)).
- That the area of a class in a *watershed* is kept. `areas_kept` is for whole rectangles. On the boundary, the outline on the two grids differs.
- That the outline of 30 m pixels and that of 10 m pixels are of the same watershed. Both are given, and only the sides of their windows are compared. Two watersheds with the same window would pass.
- That the areas are those of the pixels of the grids.

Trusted: the Vox compiler, Z3, the C code of `Bigint`, and `Iarray.Refined.get` and `Int.Refined.div`. No proof is assumed. The runner's conversion of numbers and its files are not proved.

## Tests

`compare.py`, with everything below at 0 differences:

- 700 made-up pairs of grids against `second.py`, which lists the edges with fractions and shares no formula with the program: source pixels, cuts, moved maps and most frequent codes, with `first` and `last`, 212 directions with a centre on a line, and grids that miss each other. Ten inputs are refused.
- 360 made-up windows for `windows` and `sheet`: outlines that change by year, a source that begins south of the window, and values above 65,535.
- The landform of all 28,925,949 pixels in the windows of the 114 watersheds against `landform.bin`, and of the 3,251,595 of 30 m against `coarse.bin`. [`check_inputs.py`](../../reference/terrain/check_inputs.py) found those files right in its own way.
- `Terrain_from.labels` on the real landforms, land cover of 2023 to 2025 and outlines of the 114 watersheds: every label and figure is that of [`native/terrain`](../terrain/README.md), weighed by area and by number, and the three published labels are the same for all 114. A window that is three rows off is refused. 3 s.
- Soil codes and slope bins of the same 28,925,949 pixels against `layers.bin`.
- The whole landform map on the 10 m grid, 22,804,480 pixels in 0.8 s, against GDAL's `nearest`, called with the arguments that matter in the local code of CoRE Stack.
- Land cover from 10 m to 30 m against GDAL's `mode`, without two pixels at the border: the only differences are 26,050 of the 50,101 pixels where classes have equally many votes. There slivers of the neighbouring pixels, up to 0.000002 wide, decide in GDAL. With steps that fit exactly and `MODE_TIES=MIN`, all 2,523,140 pixels are the same, ties too.
- Values, areas and the way back for 2,529,552 pixels of 30 m that lie wholly in the 10 m map.

`edges`: 49 checks, among them the last pixels of 10^12, places near 2^124, and 40,000 rows and columns. `breaks.py`: 68 deliberate mistakes are rejected, of them 32 in the definition and the code together and 4 in laws that claim too much. Six more are accepted by Vox: they give no answer where there should be one, and `edges` notices each. `compare.py random` notices the 15 mistakes in the runner that were tried. That is no measure of the mistakes that it would miss. For example, it does not run `labels`, which only the real maps test.

`rule.md`, `second.py` and the program are by one author. A wrong idea in the rule shows no difference, except where GDAL or the older files would show it.

## Lines

By [`count.py`](../../experiments/reuse/count.py): 228 of definition, 721 of law and 403 of proved code in the seven proved files.
