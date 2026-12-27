# Area of each class of land in a watershed

The first stage of the pipeline whose shipped code is proved, and not only tested. It reads the published land cover and the watersheds, and gives the ground area of each of the 13 classes, of the pixels without data, and of the whole watershed, for each year.

```
make -C native class-areas     # needs the Vox compiler in .tools/vox and z3
make -C native areas-breaks    # 21 deliberate mistakes, each has to be rejected
make -C native areas-edges     # made-up rasters with known areas; needs rasterio and geopandas
```

A raster value from 1 to 13 is a class. Anything else inside a watershed is missing data, also a pixel beyond the edge of the raster. Areas are whole square centimetres.

## Files

| File | What it holds |
|---|---|
| `zone.ml` | The definition: what a raster value means, the area of a code in a row and in a zone. Bounds on every total. |
| `laws.ml` | The areas of the classes and of the missing data add up to the zone, and that sum does not overflow. |
| `kernel.ml` | The code that ships: it gives each pixel its code and adds up the areas. Its types say that it equals the definition. |
| `table.ml` | Hands out the areas of all codes, each with its own label, and the area of the zone. |
| `input.ml` | The only way in for data from files. Every value is checked when the program runs. |
| `run.ml` | Reads raster and polygons, decides which pixels belong to a watershed, and writes the table. |
| `../../spec/Envspec/ClassArea.lean` | The same definitions in Lean, related to the area of a list of pixels, and a bound on rounding. |
| `compare.py`, `edges.py`, `speed.py` | Runs against the CoRE Stack function, against known areas, and for time. |
| `breaks.py` | The deliberate mistakes. |

## What is proved

Vox checks each time the code is compiled:

- the code of a pixel is the one that the definition gives for its raster value (`Kernel.code`);
- each total is the sum of the areas of exactly the pixels with that code (`Kernel.totals`), and it is handed out with the label of that code (`Table.iter`);
- the classes and the missing data add up to the area of all pixels inside the watershed, and the program returns that area (`Laws.conserved`, `Table.iter`). Missing data has a code of its own, so it cannot be lost or read as a class;
- no total overflows, nor does their sum, for up to 40,000 by 40,000 pixels of up to 447 m;
- no index is out of range, there is one pixel area for each row, and the loops end.

Lean proves about the same definitions:

- a total is the area of the pixels with that code, in the sense of `Envspec.areaOf` (`areaTo_eq`);
- if the area of a row's pixel is rounded by at most `e`, a total is off by at most `e` for each pixel of the class (`near`). With whole square centimetres, `e` is half a square centimetre;
- the areas of two different classes add up to the area of both (`two_classes`).

## What is not proved

- **The link between Vox and Lean.** `part`, `area` and `pixels` are written twice and kept equal by hand. No tool compares them. Lean uses integers without a bound and codes that are natural numbers. This agrees with OCaml's integers only because Vox proves that nothing overflows and that codes are 0 to 15. The meaning of a raster value and the sum over codes are only in Vox.
- **Reading and placing.** Decoding the TIFF, the shapefile and the JSON; which pixels are inside a watershed (the centre of the pixel is); adding missing pixels beyond the raster; the position of a watershed in the grid.
- **The pixel areas.** The formula for the area of a row uses floating-point numbers. The proof takes the areas as given, so a caller with wrong areas gets wrong totals. The half square centimetre above assumes that the formula is exact.
- **The way in for the browser.** `areas_entry.ml` calls the kernel for three classes at a time and returns a list. The order of the list has no proof. It is tested against the native program on all 14,364 areas of Chintamani.
- **Copying and printing.** `input.ml` cannot pass a wrong code or a row that is too long, but it is not proved that it copies the right pixel. [`whole/`](../whole/README.md) proves that for the joined program. The columns of the CSV are written by `run.ml`.
- **The tools.** The Vox compiler, Z3, Lean and the run-time system are trusted. So are the types of library functions such as `Iarray.Refined.get`.

The tests below cover these parts. They are tests: they show that no fault was found in the cases tried, and no more.

## Comparison with the CoRE Stack

On the nine published land cover maps of Chintamani, with 114 watersheds and 13 classes, the program and `compute_categorical_raster_areas_for_watersheds` give the same 13,338 areas. 1,968 of them are 0 in both. The largest difference is 0.16 square metres, which is the rounding to whole square centimetres.

This uses the sphere of the CoRE Stack function (`class-areas sphere`). On the WGS 84 ellipsoid (`class-areas ellipsoid`) the areas are 0.60% smaller, so the local pipeline gives 0.60% too much in Chintamani. That is the one difference that is not rounding. The factor depends on the latitude.

No watershed of Chintamani has missing data. Missing data was tried only on made-up rasters.

Two pixels with data lie in two watersheds, because the published polygons overlap there. Each watershed is right, but the watersheds together are larger than the tehsil by these pixels.

## Speed

The same nine maps, seven runs of each in turn on an Apple silicon Mac mini, one thread:

| | Median | Range |
|---|---|---|
| This program, from start to exit | 3.50 s | 3.44 to 3.74 s |
| The CoRE Stack function alone | 5.75 s | 5.69 to 5.84 s |

The time of the program has reading the polygons and writing the table in it. The time of the function leaves out both, and the Python imports. The program is 1.6 times as fast on this one tehsil. Nothing has been tuned.

```
python areas/speed.py CORE_STACK_CHECKOUT RASTERS LAYER.zip ./class-areas
```

## Requirements that came from faults

| Fault | How it is excluded here |
|---|---|
| Missing data written as 0, or given a class ([#17](https://github.com/fplaunchpad/core-stack-backend/issues/17), [#320](https://github.com/fplaunchpad/core-stack-backend/issues/320), [#510](https://github.com/fplaunchpad/core-stack-backend/issues/510)) | Proved: missing pixels have their own code and total. |
| Class codes one too high ([#48](https://github.com/fplaunchpad/core-stack-backend/issues/48)) | Proved: the code is the raster value, and each area has its own label. Which codes are crops is the choice of whoever reads the table. |
| Map area, or 100 m² a pixel, taken for ground area ([#35](https://github.com/fplaunchpad/core-stack-backend/issues/35), [#324](https://github.com/fplaunchpad/core-stack-backend/issues/324), [#771](https://github.com/fplaunchpad/core-stack-backend/issues/771)) | In part: there has to be an area for each row, and one area for all rows does not compile. That the areas are right is not proved. |
| Areas on a sphere ([#155](https://github.com/fplaunchpad/core-stack-backend/issues/155)) | Tested: `ellipsoid` agrees with pyproj. |
| A part of a watershed left out ([#732](https://github.com/fplaunchpad/core-stack-backend/issues/732)) | Tested: polygons with parts and holes. |
| Area that depends on the direction of a ring ([#863](https://github.com/fplaunchpad/core-stack-backend/issues/863)) | Tested: the area is a count of pixels, and a reversed hole or part gives the same. |
| A water body counted twice in a total ([#896](https://github.com/fplaunchpad/core-stack-backend/issues/896)) | Checked when the program runs: a watershed listed twice is refused. The polygons can still overlap. |
| Square metres read as hectares ([#922](https://github.com/fplaunchpad/core-stack-backend/issues/922)) | Not excluded: the table is in square centimetres, but only this page says so. |
| A year without a map shown as 0 ([#589](https://github.com/fplaunchpad/core-stack-backend/issues/589)) | By construction: the year is a column. A year that cannot be read stops the program before the table appears. |
| Shares over the wrong total ([#90](https://github.com/fplaunchpad/core-stack-backend/issues/90), [#453](https://github.com/fplaunchpad/core-stack-backend/issues/453)) | The proved area of the whole watershed is in the table. This stage gives no shares. |

## What the reviews changed

Two reviewers tried to break it independently. One wrote 16 more wrong versions of the kernel, and all were rejected. Neither found a wrong figure in the proved part. The faults were around it: the meaning of a raster value and the labels of the columns were not proved, land beyond the raster was left out without a word, a pixel centre on an edge shared by two watersheds could count for both, a year could be given twice, and a run that stopped left half a table. All of these are repaired, and the first two are proved.
