# The rule: a map on another grid

Written for step 2 of the gaps in [`experiments/coverage`](../../experiments/coverage/README.md). `second.py` is written from this file and not from the Vox code.

## Grids

A grid has a west edge, a north edge, a width and a height of a pixel, all in degrees, and a number of columns and rows. Column 0 begins at the west edge and row 0 at the north edge. The width and the height are above 0. A raster whose rows go from south to north is refused, and has to be turned first. The two grids are parallel, so the column of a source pixel depends only on the longitude and the row only on the latitude.

**The numbers of a file.** A GeoTIFF holds each of these as a binary number of 64 bits. Each such number is a whole number divided by a power of two, so it is an exact fraction. The rule uses that fraction. It does not round it, and does not replace it by the number that was meant. `8.983152841195215e-05` in a file is 3314198428730899 / 2^65, and three of them are not just `0.00026949458523751704`. A number that is not in a file can be given as a fraction: the elevation model SRTM begins at -1296001/7200 and has steps of 1/3600. The edge of pixel *j* is `edge + j * step` in exact arithmetic, not the sum that a program gets with rounding.

CHOICE, fixed: the file's own numbers, and not a repaired grid. Two grids that were meant to have a common line miss each other by about 10^-14 degrees. This matters only for a centre on such a line.

## First form: the source pixel under the centre

The centre of a target pixel is in the middle of its columns and rows. The target pixel gets the value of the source pixel that holds this point. When no source pixel holds it, the value is missing.

CHOICE, an argument: a centre just on the line between two source pixels belongs to
- `first`: the pixel that begins there, the eastern or southern one. The north and west edges of the source are then inside and its south and east edges outside. This is the usual rounding down of a place, and what GDAL does but for its 10^-10 of a pixel;
- `last`: the pixel that ends there, the western or northern one. The south and east edges of the source are then inside.

For maps of classes there is an outline as well: another map on the target grid that says which pixels are outside, such as a watershed. A pixel outside stays outside. A pixel inside gets the class, 1 to 13, of its source pixel. It is "no data" when it has no source pixel, or one that has no data, is outside the source's own outline, or has another value.

Limits: each side of a map up to 40,000 pixels. The lists of source rows and columns are for a source of up to 10^12 rows and columns; a longer one is refused with an error. The edges can be any fractions.

### Examples

Source: edge 0, step 3, 4 pixels. Target: edge -1, step 1, 14 pixels. The centres are at -0.5, 0.5, ..., 12.5. The sources are none, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, none.

Source: edge 0, step 1, 3 pixels. Target: edge -1/2, step 1, 4 pixels. The centres are 0, 1, 2 and 3, all on lines. `first`: 0, 1, 2, none. `last`: none, 0, 1, 2.

Source: edge 0, step 2, 2 pixels. Target: edge 0, step 3, 2 pixels. The centres are 1.5 and 4.5. The sources are 0 and none. Source pixel 1 goes nowhere: with a coarser target, values are lost.

## Second form: the most frequent value

For a target that is as coarse as the source or coarser. A source pixel belongs to the target pixel that holds its centre, by the same rule with the two grids exchanged, `first` and `last` too. So it belongs to one target pixel at most, and counts whole: parts of pixels are not weighed. The target pixel gets the code that most of its source pixels have.

CHOICE, an argument: a list of the codes that count. It says two things.
- Of codes with equally many votes, the one that comes first in the list wins.
- A code that is not in the list has no vote. "No data" is code 14 in the list. Without it the most frequent class wins however few pixels have one. With it, missing data can win.

A target pixel in which no listed code has a vote has no data. The outline works as in the first form.

### Examples

Codes in a target pixel: 3, 3, 5, 5, 14, 14, 14. With the list 1 to 13: 3. With 5 before 3: 5. With 14 anywhere in the list: no data.

A source of step 1 and a target of step 2.5, both from 0. The first target pixel holds the centres 0.5 and 1.5, and with `last` also 2.5; the second then holds 3.5 and 4.5. With `first`, 2.5 goes to the second.

## Labels from the landforms

The two windows of a watershed, on the 30 m grid of the landforms and on the 10 m grid of the land cover, have to be of one place. The window on the 30 m grid is given by its top row and left column in that grid.

CHOICE, fixed: at each of the four sides the two windows end at most one 30 m pixel apart. Otherwise there are no labels. For Chintamani they are up to 2/3 of a pixel apart, as a 30 m pixel is in the watershed when its own centre is.

## What holds for areas

The first form with a target whose pixels are just a third of the source's in both directions, on its lines, gives each source pixel to nine target pixels. So no value is lost. When the nine have together the area of the source pixel, each class keeps its area. On the ellipsoid the area of a pixel depends on its row. An exact band of latitude has just the area of the three bands that it is made of, so this holds for exact areas too, but not after each area is rounded to whole square centimetres. Then the area of a class differs by at most the sum of these differences over its pixels.

With another ratio of the steps no such thing holds. From 10 m to 25 m, a target pixel holds 4, 6 or 9 centres.

For a watershed it does not hold either. A source pixel on the boundary is inside or outside as a whole on the source's grid, and in parts on the finer one.

## Published methods

- GDAL's `near` takes the source pixel under the centre. It adds 10^-10 of a pixel before it rounds down. `rasterio.warp.reproject` places the centres of a row by an approximation that may be up to 0.125 of a pixel wrong, unless `tolerance` is set. For two grids in degrees it is a straight line, and right.
- GDAL's `mode` (3.12) weighs each source pixel by the part of it that the target pixel covers. The second form counts centres. In a tie the option `MODE_TIES` decides. `FIRST`, the default, gives the class that is the first to reach the highest weight while the pixels are read, and `MIN` the lowest code. On grids that do not fit exactly the option hardly matters: slivers of a millionth of a pixel break nearly every tie.
- Earth Engine takes the nearest pixel for `reproject` when nothing else is asked for. We know of no statement on a centre on a line. Not run here.

## CoRE Stack

- `lulc_on_plain_cluster_local.py:88` and `lulc_on_slope_cluster_local.py:89` move landforms of 30 m to the land cover of 10 m with `nearest`: the first form.
- The Earth Engine version combines the two images at the scale of the reduction, which is the first form for that scale.
- `overall_change_local.py:168` takes the `mode` from 10 m to 25 m, and loses a third of the tree loss ([#950](https://github.com/fplaunchpad/core-stack-backend/issues/950)).
- `hydrology_gpu/downloads/rainfall.py` places cells of rain with an edge that is not that of the cells ([#946](https://github.com/fplaunchpad/core-stack-backend/issues/946)).
- `forest_additionality/GEE_Manager.py:604` moves maps in degrees to metres in EPSG:6933. See "Grids in metres" in the README.
