# Shapes, grids and tables: what looks wrong in CoRE Stack

At `d5cdc25d`. "Known" was looked up in `reference/findings/findings.csv` and in the issues of our fork on 29 December 2026. The issues upstream were not searched. The runs use the project's own functions on made-up data: [faults.py](runs/faults.py), [order_zero.py](runs/order_zero.py), [thirty.py](runs/thirty.py). Since then 1 and 3 were reported.

## No issue found on 29 December

### 1. A site with two corners exchanged has an area of 0

Reported as [#1020](https://github.com/fplaunchpad/core-stack-backend/issues/1020).

`computing/plantation/utils/plantation_utils.py:194-195`. The area of an uploaded KML polygon is taken without a look at whether it crosses itself.

```
corners in order         area_ha 4.801   area inside the lines 4.801
two corners exchanged    area_ha 0.000   area inside the lines 2.400
```

The halves of a figure of eight run in opposite directions and cancel. Tried to refute: a KML file was written and read by `combine_kmls`, and nothing in it repairs or refuses the shape. How often sites are drawn so we do not know. Near [#573](https://github.com/fplaunchpad/core-stack-backend/issues/573) and [#330](https://github.com/fplaunchpad/core-stack-backend/issues/330), which are about other faults of these files.

### 2. The crop grid loses cells where the outline of the tehsil crosses itself

`computing/crop_grid/crop_grid.py:111-168`. The library raises an error, which is caught and printed for each cell.

```
square of 20 x 20 cells          400 cells
with a loop on its north side    378 cells, 42 messages
```

The loop is 0.6 by 0.4 of a cell. Tried to refute: the 22 cells are not outside, as the square alone has them. We have no tehsil outline that crosses itself, so no published grid is known to be wrong. The tehsil outlines were not all looked at.

### 3. A watershed with a blank stored area is left out

Reported as [#1019](https://github.com/fplaunchpad/core-stack-backend/issues/1019).

`computing/local_compute_helper.py:1500-1516`, `filter_large_watersheds`. If one stored area is known, the outline is used for none.

```
three of 1,080 ha, stored as 1080, blank and 1,080    kept: the first
all blank                                             kept: all three
```

Tried to refute: the 114 watersheds of Chintamani all have an area, so nothing is lost there. It needs a gap in the column.

### 4. Narrow water bodies of 900 m² or more get stream order 0

`computing/utils.py:819-842` and `867-916`. The margin of 15 m is for bodies below 900 m². A longer, narrow one can miss every centre of a 30 m pixel, and then gets 0, the same as no stream.

```
10 x 89 m    order 1
10 x 90 m    order 0
10 x 300 m   order 0
```

Of the 2,676 bodies of Chintamani some 15 to 31 have no centre and no margin, by the place of the grid. The largest has 1,643 to 8,598 m², a long and narrow one. This ran on a stand-in that takes a pixel when its centre is inside, as we read the documentation of Earth Engine for a largest value. If Earth Engine takes touched pixels as well, there is no fault. The local code takes them. [#995](https://github.com/fplaunchpad/core-stack-backend/issues/995) is about order and catchment that contradict each other, which is another matter.

### 5. A fire at the border of a watershed is no fire day

`computing/forest_fire/forest_fire.py:158-164`. A sum below 1 day in all years becomes 0. Pixels at the border count with the part inside.

```
one fire of 80 MW in 21 years, pixel inside   mean 1.2698   max 80   days a year 0.0476
the same with 6/10 of the pixel inside        mean 0.8791   max 80   days a year 0
```

The README of the folder describes the limit, so it is meant. What does not fit is a largest power of 80 MW beside no fire. Stand-in for Earth Engine, with parts of pixels as in its documentation. [#235](https://github.com/fplaunchpad/core-stack-backend/issues/235) and [#268](https://github.com/fplaunchpad/core-stack-backend/issues/268) are about what the figures are called.

### 6. A profile range from high to low makes everything above it suitable

`computing/plantation/utils/process_profile.py:130-229`.

```
'5-10, 30-20'     from 5 on, all is wanted
'5–10, 20-30'     (long dash) only 20-30 is wanted, with a line in the log
'5-10,20-30'      ValueError
```

`10-5` alone gives `negInf-posInf`. Tried to refute: no step before it checks the order. The texts are written by people. It would fit as a comment to [#339](https://github.com/fplaunchpad/core-stack-backend/issues/339) (one number) or [#989](https://github.com/fplaunchpad/core-stack-backend/issues/989) (negative numbers).

## Small

- **7. A cell is not 16 ha.** `crop_grid.py`: the names say 16 ha. By EPSG:6933 a cell has 19.5 ha at 8°, 19.2 at 13.5°, 17.3 at 28.6° and 16.4 at 34°. No issue found. No use of the 16 in a calculation was found.
- **8. Exactly 30% is not always enough.** `crop_grid.py:111-168`. A tehsil 1.3 cells wide gets one cell, and one of 1.301 gets two, at all three places tried, though the test is "at least 0.3". Rounding; it hardly ever matters.
- **9. A turned grid has pixels without area.** `local_compute_helper.py:1018-1036`. A grid turned by 90° gives 0. No layer of the project with such a grid is known, so this is a limit of the function and not a wrong figure.

## Known, and met again

| What | Issue |
|---|---|
| `buffer(0)` drops half of a figure of eight without a word | [faults of overlaps](../overlaps/faults.md), 1 |
| Crop grid counts classes 9 to 12, and not 8 to 11 | [#48](https://github.com/fplaunchpad/core-stack-backend/issues/48) |
| Numbers of grid cells repeat | [#242](https://github.com/fplaunchpad/core-stack-backend/issues/242), [#263](https://github.com/fplaunchpad/core-stack-backend/issues/263) |
| Ponds that meet several bodies are in none; first or closest census point | [#894](https://github.com/fplaunchpad/core-stack-backend/issues/894) |
| Identifiers of water bodies change with a new year. The issue mentions it, and is about layers that are not made again | [#288](https://github.com/fplaunchpad/core-stack-backend/issues/288) |
| `NA` in one column of the census | [#291](https://github.com/fplaunchpad/core-stack-backend/issues/291) |
| Census points without an area, unit of the capacity | [#977](https://github.com/fplaunchpad/core-stack-backend/issues/977), [#978](https://github.com/fplaunchpad/core-stack-backend/issues/978) |
| Pixel areas on a sphere | [#155](https://github.com/fplaunchpad/core-stack-backend/issues/155) |

## Suspected, not shown

- **The weight 0.2** (`cropping_frequency.py:374-379`, `hls_interpolated_ndvi.py:146-150`). If the weights are stored with 32 bits, "not equal to 0.2" is true for all, and no date is dropped. This needs Earth Engine.
- **Holes of water bodies** (`utils.py:822-829`). The comment says that `dissolve` removes them. We know of no such effect.
- **Curve number of dry soil** (`runoff.py:195`, `278-296`). It is worked out and not used. The next lines use another formula, 55.75 for 56.25 at 75. Either this is a remainder, or the wrong one is used.
