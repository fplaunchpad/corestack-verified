# Change of land cover

The areas of land that changed between three early and three late years, for each watershed and six themes: urbanisation, loss of farmland, loss of trees, gain of trees, crops a year and change of shrub. It follows CoRE Stack's `computing/change_detection`. It is the second pipeline on the same library, built to see [how much the library gives](../../experiments/reuse/README.md).

```
native/change/build.sh                 # needs the Vox compiler in .tools/vox and z3
python3 native/change/breaks.py        # 57 deliberate mistakes, each has to be rejected
python3 native/change/copies.py        # the texts that are written twice are the same
cd native && build/change/run ellipsoid build/india build/india/watersheds.json \
  build/india/layer.zip 2017,2018,2019,2022,2023,2024 OUT.csv        # or sphere
```

The comparisons are run by `make change-test` in `native/`.

The table has a row for each watershed and theme: the areas of the codes 1 to 9, of pairs of groups that the theme does not count (`other`), of pixels without data, of the watershed, and of all changes together. Areas are whole square centimetres. Each period has three years in a row, and the late one comes after the early one. When a run fails, an older OUT.csv stays as it was.

| File | What it has |
|---|---|
| `change_spec.ml` | The definition: groups of classes, one group for three years, the code of a pair |
| `change_laws.ml` | What follows from the definition |
| `change_kernel.ml` | The fast code of a pixel, and the zone of these codes from six years of land cover |
| `change_table.ml` | The areas of one theme in one watershed: `areas_of_change` |
| `window.ml` | Places the pixels. 49 lines copied from `../areas/run.ml`, which is a program and cannot be linked |
| `run.ml`, `build.sh` | Reads the maps and polygons, writes the table |
| `breaks.py`, `compare.py` | The deliberate mistakes, and a comparison with CoRE Stack's own rules |
| `edges.py` | Made-up maps with a known answer |
| `copies.py` | Compares the rule here with its copy in [`Change.lean`](../../spec/Envspec/Change.lean), and `window.ml` with `../areas/run.ml` |

From the library, without a changed line: `areas/zone.ml`, `laws.ml`, `kernel.ml`, `table.ml`, `table.mli` and `input.ml`, and the readers `bounds.ml`, `geo.ml`, `raster.ml`, `export.ml`, `shape.ml`, `wcs.ml`, `inflate.c` and `vendor/`. `table.ml` is compiled because `input.ml` names it, but none of it runs here.

## What is proved

The six years go in as six zones of the library, each with a class from 1 to 13, 14 for no data or 15 for outside. When an answer is accepted (`ok`):

- Each pixel of the zone that was built has the code of `Change_spec.code` for its own six values and the theme (`holds`, `every_pixel`). The six zones have the same shape and agree on which pixels are outside, and each row has an area. A refused answer has the total -1.
- Each area in the table is the area of its code in that zone, `Zone.area` (`tells`). The area of the watershed is `Laws.below`, the library's sum over all pixels inside.
- The changed area is the sum over all codes that stand for a change (`changed_area`). Changed, unchanged, not counted and missing land add up to the watershed (`complete`), and the changed area is not more than that.
- A code counts as a change exactly when the theme counts the pair and the two groups differ (`changed_is_different`).
- Replacing the values of the maps by the library's codes makes no difference to the code of change (`code_meaning`).

About the definition:

- The group for three years is one of theirs, does not depend on their order, and is the common one when two years agree. A period has no data only when none of its years has, so one year with data is enough.
- When no two years with data agree, the smallest number wins, also when only two years have data. So the numbers of the groups decide: one year of built-up land among three different ones makes the period built-up.
- Trees, one crop and shrub in three years are farmland for the theme of farmland, and trees for the theme of trees. If the land is built-up later, the same ground is a loss of both (`lost_twice`).
- One crop, two crops and trees in three years are trees for the theme of crops a year, though two of the years have crops (`cropped_twice`).
- Land that keeps its trees is the same land in the themes of losses and of gains.
- A gain of trees is a loss of trees with the periods exchanged, code by code (`gain_is_loss_back`). Built-up land and water are the same groups in every theme (`built_and_water`), and the nine codes of crops a year are stated once more, as laws (`crop_pairs`).
- Class 5, cropland before its season is known, and numbers that are not classes are no data.

## What is not proved

- That the groups, codes and the rule for three different years are good choices. They are the definition. A mistake made in the definition and in the code can pass: a reviewer found 12 such pairs. Laws reject some of them, and the comparison of all codes with CoRE Stack's functions finds the rest.
- That the six zones hold the values of the maps. `Input.row` checks each value but is not proved to copy the right pixel. For the zone of changes the same function is used, and there proved code compares every pixel afterwards.
- That the years are given to the right places, and the names of the columns: `run.ml`.
- Reading the files, which pixels are in a watershed, and how large a pixel is: `window.ml` and the readers. This is as in [areas](../areas/README.md).
- That good input is always accepted. In the runs below nothing was refused.
- The tools: the Vox compiler and Z3.

## Tests

- `edges.py`: maps of one class with watersheds that are inside, half beyond the raster, wholly beyond it and smaller than a pixel, a period without data and one year with data, on the sphere and on the ellipsoid. All areas are as worked out by hand, with `other` and `missing` compared separately. Years with a gap, in another order or in another number, maps of two sizes, and values that are not a class are refused.
- All 7,529,536 combinations of the values 0 to 13 in six years, for each theme: 45,177,216 codes, none differs from CoRE Stack's functions. CoRE Stack writes 0 both for a pair it does not count and for missing data; here these are 10 and 14.
- Chintamani, 114 watersheds, 2017 to 2019 against 2022 to 2024 and against 2020 to 2022: 8,208 areas each, of which 2,521 and 2,578 are 0. None differs from CoRE Stack's rules on the same pixels. The pixels and their areas come from this repository in both, so this does not test the placing.
- Chintamani has no pixels without data in these runs.
- The maps and tables that CoRE Stack published for Chintamani are compared in [`reference/change`](../../reference/change/README.md).
- Two reviewers tried to break it and found no wrong figure. One found two contracts that were too weak: an answer without any areas and a comparison of outlines that did nothing both compiled. Both are fixed, and `breaks.py` has them.

## Where CoRE Stack differs

- The areas follow CoRE Stack's local pipeline. The Earth Engine version counts votes in another way, with 0 for no data as a vote, and measures on the ellipsoid.
- CoRE Stack aligns maps of different grids. This program refuses them. It reads one kind of GeoTIFF, in EPSG:4326.
- Land of a watershed beyond the raster is `missing` here. CoRE Stack leaves it out without a word.
- `changed` has only the pairs that a theme counts. Trees that became water, crops that became water or trees, and water that became trees are not in it.
- A pixel whose centre is exactly on the edge of a polygon can fall on the other side than with GDAL.

## Speed

Chintamani, all six themes, one process on a Mac mini (M4 Pro), from start to exit. Middle of five runs, with other work on the machine: 8.4 s for each of the two pairs of periods.
