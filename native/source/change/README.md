# Change of land cover, from the files to the figures

One contract from the numbers of an outline, six yearly rasters as in their files, and the ground areas, to the areas by theme of [`native/change`](../../change/README.md). The outline is worked out by [`native/outline`](../../outline/README.md).

```
bash native/source/change/build.sh          # 25 s, needs the Vox compiler in .tools/vox and z3
cd native; I="build/india build/india/watersheds.json build/india/layer.zip"      # in zsh write ${=I}
build/source-change/run ellipsoid $I 2017,2018,2019,2022,2023,2024 OUT.csv        # 14 s for 114 watersheds
python source/change/test.py made build     # 25 s, needs rasterio and geopandas
python source/change/test.py real build     # 50 s, needs build/change/run
python source/change/breaks.py              # 2 minutes, of which two wait 45 s for a program without an end
```

| File | What it has |
|---|---|
| `change_source.ml` | What goes in, the figures, the answers, `right`, and what follows: `answered`, `changes_are` |
| `change_meaning.ml` | What the contract means, said a second time: years, themes in the names of the published columns, periods |
| `change_join.ml` | The program `change` |
| `../shared_sums.ml` | Sums over the plane. Shared with [`../whole`](../whole/README.md) too |
| `../shared_terrain.ml` | Numbers of files, filled maps, areas of codes, ground areas, rasters. Shared with [`../terrain`](../terrain/README.md) and [`../relief`](../relief/README.md) |
| `../shared_meaning.ml` | The same definitions said a second time, next to the numbers and bytes of the files |
| `run.ml`, `../shared_files.ml` | Reading, ground areas, writing. Not proved |
| `test.py`, `breaks.py`, `../shared_made_up.py`, `../shared_breaks.py` | Tests |

## What is proved

`change source` gives an answer with `right source answer`. Each raster comes with its own year, corner, pixel size and bytes.

**Figures.** For each theme, the area of a code is the sum of the ground areas of all pixels of the plane, up to 10^12 rows and columns from the corner, that have this code. The code is `Change_spec.code` of six bytes: those that the six rasters have in the place of the pixel. A pixel whose centre is not in the outline has code 15 and counts nowhere. No window, map or list in between is named. Also:

- the total is the area of the watershed and the sum of its codes, those not counted (10) and without data (14) included;
- the numbers of the files are taken as they are, without rounding (`units_are`);
- the six rasters have the same corner, pixel size, width and height, and as many bytes as pixels;
- the years are three in a row and then three more in a row, all from 0 to 9999;
- each pixel of the watershed is in a row that has a ground area above 0. Areas are in whole square centimetres.

**A refusal** has a reason that is true, and no figures: a number that is not taken or a pixel without a size, the years, the grids, the number of bytes, an outline that is too wide, too high or too far, or a row of its window without a ground area.

The definition of the figures takes the area of a row as an argument (`figures_right`), and so does the part of the program that works them out (`figures`). Here the areas come from the arrays that are given, and in [`../grounded`](../grounded/README.md) from the ellipsoid.

**Said twice.** Program and contract use the same functions for the numbers of the files, the grid and what is accepted, so a mistake there would be in both. Two files say these things again in other words, and it is proved that both agree for input of any size. A corner of the outline is the point whose longitude and latitude the file has, in each ring and part (`region_is`). The grid has the corner of the file, and two halves are the pixel (`grid_is`). Byte `r * across + c` is the value of row `r` and column `c` (`byte_is`), and number `i` of the areas is that of row `first + i` (`ground_is`). `change_meaning.ml` has a table of the six themes in the words of the published columns, such as water to built-up (`group_is`, `change_is`). A pixel gets the code of that table (`pixel_is`, `twice_is`). So exchanged classes in `native/change` are rejected here.

**Good input is answered** (`answered`), if the program ends: when the input is accepted and the outline fits in some window of 40,000 by 40,000 pixels, the only refusal left is for a missing ground area, and 0 is one that is missing.

## What is given, and what the contract does not say

- That a file is of its year, and that outline and rasters are in the same coordinates. No number shows this.
- That the ground areas are those of the rows of this grid. They are numbers that go in.
- A place of the watershed beyond the rasters counts as without data. It is no refusal.
- An outline without parts, or one that has no centre of a pixel, gets figures of 0.
- The ground areas are asked for in all rows of the smallest window of the corners, also in one without a pixel of the watershed.
- With two faults, which one is named is not said.
- That `change` ends. It joins arrays with `Iarray.append`, which is not known to be total. What it returns is right, but a program that stops with an error or goes on for ever would be accepted. The tests look for that.

## Tests

- 3,000 made-up watersheds, most with holes or several parts, some without any part, corners on lines of centres, places beyond the rasters and missing data, against a second program that works in fractions: no difference. 3,147 inputs with one fault: each is refused for that fault.
- 30 made-up watersheds as GeoTIFF, GeoJSON and shapefile, on two earths, so that the readers, the ground areas and the runner are tested: 360 themes, none differs. Years in a wrong order are refused.
- Chintamani, 114 watersheds, two pairs of periods, on the ellipsoid and on the sphere: 8,892 fields each, none differs from `native/change`.
- Published areas, 2017-2019 against 2023-2025: four themes within 0.2 m2. Deforestation and ShrubChange differ, because the published areas do not belong to the published rasters: see [`reference/change`](../../../reference/change/README.md).
- `breaks.py`: a proof rejects 26 mistakes. The second description rejects 24 more that definition and code can share. 5 are accepted by the compiler, four of them because the program does not end well, and 9 are in reading. The made-up watersheds notice all 14.
