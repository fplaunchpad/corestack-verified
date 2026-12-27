# Land cover on terrain, from the files to the labels

One contract from the numbers of an outline, three yearly rasters of land cover, the landforms on their own grid, and the ground areas, to the labels and figures of [`native/terrain`](../../terrain/README.md).

```
bash native/source/terrain/build.sh         # 21 s, needs the Vox compiler in .tools/vox and z3
cd native; I="build/india build/india/watersheds.json build/india/layer.zip build/terrain-scout/published/landforms.tif"
build/source-terrain/run labels $I 2023,2024,2025 build/terrain-vox/zone8.txt 8 lowest both count 400 area OUT.csv   # 10 s
python source/terrain/test.py made build    # 27 s, needs numpy
python source/terrain/test.py real build    # 17 s, needs build/terrain-vox/run
python source/terrain/breaks.py             # 46 s
```

In zsh write `${=I}`. `terrain_source.ml` has the contract `right` and what follows from it, and `terrain_join.ml` the program `labels`. The other files are as in [`../change`](../change/README.md).

## What is proved

`labels rule centres source` gives an answer with `right rule centres source answer`. The outline is one list of corners. It is placed on the grid of the land cover and on that of the landforms by the same definition, so the two maps cannot be of two watersheds.

**Figures.**

- The terrain has the areas of the landforms whose own pixel has its centre in the outline, on the landforms' own grid.
- Plains and slopes are counted on the grid of the land cover. A pixel has the three values of its own place, and the landform of the source pixel that has its centre (`under_is`). When there is such a pixel, it is found (`under_found`). A centre on a line belongs to the pixel south or east of it. Without a source pixel there is no landform.
- All areas are sums over the plane, as in `../change`. Shares, labels, gap, slack and `safe` are those of `Terrain_labels.figured` for these sums. No window or map in between is named.
- The least area is compared with the ground area of the watershed, also when shares count pixels.
- What is accepted: numbers without rounding, three years in order, one grid for the three years, as many bytes as pixels, centres as in `native/terrain`, a ground area for each pixel on both grids, and at most 40,000 km2.

**A refusal** has a reason that is true, and no figures. **Good input is answered** (`answered`): when the input is accepted and the outline fits in a window on both grids, what is left is a missing ground area or a watershed that is too large.

## Landforms from elevation

`landforms` is a raster as in its file, or `Map`: a `Zone.rows` with the row and column of the grid where it begins. This is the form that the hand-over of [`native/landforms`](../../landforms/README.md) has. The contract is the same for both, and 13, 14 and 15 count as no landform. The tests use made-up maps. No map from `native/landforms` has been through it.

## What is given, and what the contract does not say

- That a file is of its year, that landforms and land cover are of the same time, and that all are in the same coordinates.
- That the ground areas are those of the rows of the two grids.
- That a `Map` of landforms begins where it says. One of another place gives other landforms, or none, without a refusal.
- Landforms are looked for in the first 10^9 rows and columns of their grid.
- A pixel of the watershed beyond a raster counts as without data. An outline without a pixel gets no label and parts of 0.
- With two faults, which one is named is not said. `labels` is not known to be total, because of `Iarray.append`.

## Tests

- 3,000 made-up watersheds with other sizes and shifts of the second grid, holes, several parts, places beyond the rasters and missing data, against a second program in fractions: no difference in any figure. 1,199 have the landforms as a map. 2,721 inputs with one fault are each refused for that fault, and so are two bad tables of centres. Only 1 of the 3,000 has a label that is not `safe`, so that flag is hardly tested here.
- Chintamani, 114 watersheds, by area and by number of pixels: none of 2,850 fields each differs from `native/terrain`, and all three published labels are the same.
- `breaks.py`: a proof rejects 27 mistakes. 6 more are in a definition that the program shares, and 1 is in reading. The made-up watersheds notice all seven.
