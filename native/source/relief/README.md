# From the heights of the land to the labels of terrain and land cover

One contract from the numbers of an outline, a raster of heights on its own grid, the slopes, three yearly rasters of land cover and the ground areas, to the terrain, plains and slopes figures of [`native/terrain`](../../terrain/README.md). It joins [`native/landforms`](../../landforms/README.md) to [`../terrain`](../terrain/README.md).

```
bash native/source/relief/build.sh          # about a minute, needs the Vox compiler in .tools/vox and z3
python native/source/relief/test.py made native/build    # 3,000 watersheds, 5 minutes on a busy machine, needs numpy
python native/source/relief/test.py real native/build    # 3 minutes, needs rasterio, geopandas and build/landforms/run
python native/source/relief/breaks.py       # 3 minutes, two at a time; breaks.py WORD runs a part
```

`run.ml` explains the arguments of `native/build/source-relief/run`.

| File | What it has |
|---|---|
| `relief_spec.ml` | Rings, positions, sums and slopes of `native/landforms`, said for the places of a grid without ends |
| `relief_source.ml` | What goes in, and the contract `right` |
| `relief_laws.ml` | A map that has the numbers of the places of a window has the rings and the sums of the plane |
| `relief_join.ml` | The program `labels` |
| `relief_meaning.ml` | What the contract says of single pixels, in other words than the contract, and which input is answered |
| `run.ml` | Reads and writes files. Not proved |
| `real.py`, `test.py`, `breaks.py` | Tests |

## What is proved

`labels how source` gives an answer with `right how source answer`. For figures this says:

- **The zone** has the pixels of the landforms' grid with their centre in the outline, and those that hold the centre of a land cover pixel that is in the outline. So each land cover pixel of the watershed has a landform below it, and it has none only where the rule gives none (`landform_below`). The terrain figure counts the pixels of the zone with their own centre in the outline. Plains and slopes count land cover pixels.
- **The height** of a pixel is the one under its centre, on the grid of the heights (`height_is_under`). A centre on a line belongs to the pixel south or east of it.
- **The position** is the height less the mean over the ring, added up over places of the grid. With `clip` the ring has heights of the zone alone, and without it all heights.
- **Mean, deviation and limit** are taken over the zone, as sums over the plane. They are reported with the figures.
- **The slope** is a given level for each pixel, or comes from the heights of the four neighbours, which can be outside the watershed.
- **The landform** follows by the scale and the classes of `Landforms_spec`. Terrain, plains and slopes are then counted as in `../terrain`.

The statement names no map in between, no window and no first row.

**A pixel without a landform.** When its own height is missing or a ring has none, a pixel has no position and gets 14. It counts in the whole area of the watershed, `total`. It is in no kind of terrain, so it is not in `whole`, by which shares are divided (`without_position`). A pixel of the land cover above it is on neither the plains nor the slopes (`on_no_side`). A slope that is missing or cannot be told, where it decides, does the same.

**A refusal** has a reason that is true, and no figures. **Good input is answered** (`answered`), if the program ends, except for: a missing ground area, a watershed with land cover pixels and none of the landforms by centre, a land cover pixel of the watershed that is above no pixel of the landforms' grid (`Nowhere`), a pixel of the zone without a size when slopes come from heights, a watershed above 40,000 km2, one that begins before the first row or column of the landforms' grid, and one with more than 40,000 rows or columns together with the margin for the rings.

## What had to be proved about `native/landforms`

Its contract is about arrays, counted from their own first row. These were missing:

1. A ring sum and a position in an array are those of the places of the grid, when the array has the numbers of all places that the ring reaches (`rows_same`, `position_same`).
2. Without `clip`, a margin of the larger outer radius is enough. With it none is needed (`seen_there`).
3. A position is a function: its definition says when a number is right, and a statement by places needs the number itself (`Round.is_nearest`).
4. Number, sum and squares of an array are those of the plane, when nothing outside the window has a number (`sums_are`).
5. What the zone is, by places. `native/landforms` takes any map of 0 and 1. That one covers all pixels that the labels ask for had to be said on two grids (`zone_in`, `never_lacks`).
6. The class of an array is the landform of the place (`class_there`), and 15 outside the window (`landform_of`).

`Handover.hand_over` was not needed: the join writes the codes from the proved landform of each place. Of the hand-over it uses only `no_kind`.

## What is given, and what the contract does not say

- That the heights are in centimetres and of this place, and that all grids are in the same coordinates. The contract compares numbers of grids, not their meaning.
- The slopes, when they are given as levels. Earth Engine's slope for the published map is on a grid of 30 m in EPSG:3857, and that step is not in the proof. With slopes from the heights, the width and height of the pixels are given.
- The ground areas of the rows, and reading the files. The runner takes heights as whole numbers. `real.py` rounds FABDEM's metres to centimetres.
- That the zone is every pixel that the outline touches, as CoRE Stack has it. It is at most that, and a pixel that the outline only cuts at a corner can be missing. In Chintamani the two are the same: see below.
- A pixel of the watershed beyond the heights has no height, and no refusal.
- With two faults, which one is named is not said. That `labels` ends is not proved, because of `Iarray.append`.

## The choice of the zone

`native/landforms` takes the zone as it is given, and mean, deviation, limit and rings are over it. CoRE Stack clips the heights to the outline, which keeps every pixel that the outline touches. `real.py` compares three zones over the 114 watersheds of Chintamani, with the slopes of the published map:

| Zone | Pixels | Without a landform, own centre in the outline | Divisors of plains and slopes together |
|---|---|---|---|
| by centre | 1,618,443 | 166 | 2,545.29 km2 |
| this one | 1,665,860 | 111, as many as in the published map | 2,570.43 km2 |
| every pixel touched | 1,665,860, the same pixels in each watershed | the same | the same |

Against the zone by centre, 1,905 of 2,508 areas change, a share by up to 0.93 points, and none of the 342 labels. In the row by centre, a pixel that is asked for and is not in the zone counts as one without a landform.

## Tests

- **Made-up input**: 3,000 watersheds with heights, landforms and land cover on three grids, other rings and limits, gaps, and slopes of both kinds, against a second program. It puts `native/landforms/second.py` and the second program of `../terrain` together. No figure, limit, sum or refusal differs. In 1,985 the zone has pixels that are not in it by their centre, and 65 have no pixel of the landforms by its centre. 2,226 inputs with one fault are each refused for that fault.
- **Files**: 25 made-up watersheds as files, with slopes from heights and from levels, so that reading, ground areas and sizes of pixels are tested. None differs.
- **Chintamani**, 114 watersheds, heights of FABDEM, by area and by number, with slopes as in the published map and with slopes from the heights: none of 2,850 fields in each of the four runs differs from `../terrain` with the maps that `native/landforms/run` makes for the same zones.
- **Published labels**: all three are the same for all 114 watersheds, with both slopes.
- **`breaks.py`**: a proof rejects 38 mistakes, and the second description 11 more that definition and code can share. 6 are in reading, and the made-up watersheds notice all six.
