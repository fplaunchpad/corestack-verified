# Change of land cover, from the files to the figures

One contract from the numbers of an outline, six yearly rasters as in their files, and the ground areas, to the areas by theme of [`native/change`](../../change/README.md). The outline is worked out by [`native/outline`](../../outline/README.md).

```
bash native/source/change/build.sh          # 16 s, needs the Vox compiler in .tools/vox and z3
cd native; I="build/india build/india/watersheds.json build/india/layer.zip"      # in zsh write ${=I}
build/source-change/run ellipsoid $I 2017,2018,2019,2022,2023,2024 OUT.csv        # 14 s for 114 watersheds
python source/change/test.py made build     # 13 s, needs rasterio and geopandas
python source/change/test.py real build     # 25 s, needs build/change/run
python source/change/breaks.py              # 40 s
```

| File | What it has |
|---|---|
| `change_source.ml` | What goes in, the figures, the answers, `right`, and what follows: `answered`, `changes_are` |
| `change_join.ml` | The program `change` |
| `../shared_terrain.ml` | Numbers of files, filled maps, sums over the plane, ground areas, rasters. Shared with [`../terrain`](../terrain/README.md) |
| `run.ml`, `../shared_files.ml` | Reading, ground areas, writing. Not proved |
| `test.py`, `breaks.py`, `../shared_made_up.py`, `../shared_breaks.py` | Tests |

## What is proved

`change source` gives an answer with `right source answer`. Each raster comes with its own year, corner, pixel size and bytes.

**Figures.** For each theme, the area of a code is the sum of the ground areas of all pixels of the plane, up to 10^12 rows and columns from the corner, that have this code. The code is `Change_spec.code` of six bytes: those that the six rasters have in the place of the pixel. A pixel whose centre is not in the outline has code 15 and counts nowhere. No window, map or list in between is named. Also:

- the total is the area of the watershed and the sum of its codes, those not counted (10) and without data (14) included;
- the numbers of the files are taken as they are, without rounding (`units_are`);
- the six rasters have the same corner, pixel size, width and height, and as many bytes as pixels;
- the years are three in a row and then three more in a row;
- each pixel of the watershed is in a row that has a ground area.

**A refusal** has a reason that is true, and no figures: a number that is not taken or a pixel without a size, the years, the grids, the number of bytes, an outline that is too wide, too high or too far, or a row of its window without a ground area.

**Good input is answered** (`answered`): when the input is accepted and the outline fits in some window of 40,000 by 40,000 pixels, the only refusal left is for a missing ground area.

## What is given, and what the contract does not say

- That a file is of its year, and that outline and rasters are in the same coordinates. No number shows this.
- That the ground areas are those of the rows of this grid. They are numbers that go in.
- A place of the watershed beyond the rasters counts as without data. It is no refusal.
- An outline without parts, or one that has no centre of a pixel, gets figures of 0.
- The ground areas are asked for in all rows of the smallest window of the corners, also in one without a pixel of the watershed.
- With two faults, which one is named is not said.
- `change` is not known to be total: it joins arrays with `Iarray.append`. What it returns is right.

## Tests

- 3,000 made-up watersheds, most with holes or several parts, corners on lines of centres, places beyond the rasters and missing data, against a second program that works in fractions: no difference. 2,879 inputs with one fault: each is refused for that fault.
- Chintamani, 114 watersheds, two pairs of periods, on the ellipsoid and on the sphere: 8,892 fields each, none differs from `native/change`.
- Published areas, 2017-2019 against 2023-2025: four themes within 0.2 m2. Deforestation and ShrubChange differ, because the published areas do not belong to the published rasters: see [`reference/change`](../../../reference/change/README.md).
- `breaks.py`: a proof rejects 26 mistakes. 9 more are in a definition that the program shares, so no proof can see them, and 1 is in reading. The made-up watersheds notice all ten.
