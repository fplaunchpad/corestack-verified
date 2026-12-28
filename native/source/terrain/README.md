# Land cover on terrain, from the files to the labels

One contract from the numbers of an outline, three yearly rasters of land cover, the landforms on their own grid, and the ground areas, to the labels and figures of [`native/terrain`](../../terrain/README.md).

```
bash native/source/terrain/build.sh         # 40 s, needs the Vox compiler in .tools/vox and z3
cd native; I="build/india build/india/watersheds.json build/india/layer.zip build/terrain-scout/published/landforms.tif"
build/source-terrain/run labels $I 2023,2024,2025 build/terrain-vox/zone8.txt 8 lowest both count 400 area OUT.csv   # 10 s
python source/terrain/test.py made build    # 72 s, needs numpy
python source/terrain/test.py real build    # 37 s, needs build/terrain-vox/run
python source/terrain/breaks.py             # 2 minutes
```

In zsh write `${=I}`. `terrain_source.ml` has the contract `right` and what follows from it, `terrain_meaning.ml` says it a second time in other words, and `terrain_join.ml` has the program `labels`. The other files are as in [`../change`](../change/README.md).

## What is proved

`labels rule centres source` gives an answer with `right rule centres source answer`. The outline is one list of corners. It is placed on the grid of the land cover and on that of the landforms by the same definition, so the two maps cannot be of two watersheds.

**Figures.**

- The terrain has the areas of the landforms whose own pixel has its centre in the outline, on the landforms' own grid.
- Plains and slopes are counted on the grid of the land cover. A pixel has the three values of its own place, and the landform of the source pixel that has its centre (`under_is`). When there is such a pixel, it is found (`under_found`). A centre on a line belongs to the pixel south or east of it. Without a source pixel there is no landform.
- All areas are sums over the plane, as in `../change`. Shares, labels, gap, slack and `safe`, which the table calls `same_unrounded`, are those of `Terrain_labels.figured` for these sums. No window or map in between is named.
- The least area is compared with the ground area of the watershed, also when shares count pixels.
- What is accepted: numbers without rounding, three years in order from 0 to 9999, one grid for the three years, as many bytes as pixels, centres as in `native/terrain`, and a ground area above 0 for each pixel on both grids. Ground areas are in square centimetres. The watershed has at most 40,000 km2 of ground on each grid, also when shares count pixels.
- A watershed with pixels of the land cover has one of the landforms too. Without one there would be no terrain label, and it is refused (`Unseen`).

The definition of the figures takes the area of a row as an argument (`figures_right`), and so does the part of the program that works them out (`figures`). Here the areas come from the arrays that are given, and in [`../grounded`](../grounded/README.md) from the ellipsoid.

**A refusal** has a reason that is true, and no figures. **Good input is answered** (`answered`), if the program ends: when the input is accepted and the outline fits in a window on both grids, what is left is a missing ground area, a watershed that is too large or without a pixel of the landforms, or a map that lacks a pixel. A raster never has that last reason (`raster_reached`).

**Said twice.** `terrain_meaning.ml` and [`../shared_meaning.ml`](../change/README.md) say what is accepted, whose landform a pixel has, where a map begins, the order of the years, which ground area weighs what, when input is accepted (`accepted_when`, in both directions), and what each refusal means in the numbers of the input (`refused_is`). It is proved that they agree with the contract. A mistake that definition and program share is rejected there.

## Landforms from elevation

`landforms` is a raster as in its file, or `Map`: a `Zone.rows` with the row and column of the grid where it begins. This is the form that the hand-over of [`native/landforms`](../../landforms/README.md) has. 0 and 12 to 255 count as no landform.

The two forms differ where there is nothing. A place beyond a raster has no landform, as land cover beyond its raster has no class. A map has 15 for land outside its own zone, and it ends somewhere. If it says nothing of a pixel that is asked for, it was made for another area, and it is refused with that pixel (`Unreached`, `Own_unreached`): a pixel under the centre of one of the land cover in the outline, or one with its own centre in it. So a map that `native/landforms` makes for the pixels by their centre is refused for most watersheds. [`../relief`](../relief/README.md) makes one that reaches all (`all_reached`).

## What is given, and what the contract does not say

- That a file is of its year, that landforms and land cover are of the same time, and that all are in the same coordinates.
- That the ground areas are those of the rows of the two grids.
- That a `Map` of landforms begins where it says. One of another place gives other landforms, and it is refused only when it lacks a pixel.
- Landforms are looked for in the first 10^9 rows and columns of their grid.
- A pixel of the watershed beyond a raster counts as without data. An outline without a pixel on either grid gets no label (-1) and parts of 0, and `same_unrounded` is true: it says only that the label would be the same if shares were not rounded. One with a pixel of the landforms and none of the land cover gets a terrain label and none for the sides.
- With two faults, which one is named is not said. That `labels` ends is not proved, because of `Iarray.append`.

## Tests

- 3,000 made-up watersheds with other sizes and shifts of the second grid, holes, several or no parts, places beyond the rasters and missing data, against a second program in fractions: no figure and no refusal differs. 536 have the landforms as a map that reaches all pixels, 582 maps lack one, and 239 have no pixel of the landforms. 2,864 inputs with one fault are each refused for that fault, and so are two bad tables of centres. Only 2 of the 3,000 have a label that is not `same_unrounded`, so that flag is hardly tested here.
- 25 made-up watersheds as files, by area and by number, so that the readers, the ground areas and the runner are tested. A least area of 25 ha parts them, 28 of the 50 below it. None differs.
- Chintamani, 114 watersheds, by area and by number of pixels: none of 2,850 fields each differs from `native/terrain`, and all three published labels are the same.
- `breaks.py`: a proof rejects 35 mistakes, and the second description 23 more that definition and code can share. 1 is accepted, and 7 are in reading. The made-up watersheds notice all eight.
