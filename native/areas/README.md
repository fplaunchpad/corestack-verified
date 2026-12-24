# Area of each class of land in a watershed

The first stage of the pipeline whose shipped code is proved, and not only tested. It reads the published land cover and the watersheds, and gives the ground area of each of the 14 classes, and of the pixels without data, for each watershed and year.

```
make -C native class-areas     # needs the Vox compiler in .tools/vox and z3
make -C native areas-breaks    # 15 deliberate mistakes, each has to be rejected
```

## Files

| File | What it holds |
|---|---|
| `zone.ml` | The definition: area of a code in a row, in a zone. Bounds on every total. |
| `kernel.ml` | The loop that ships. Its types say that each total equals the definition. |
| `laws.ml` | The areas of the 14 classes and of the missing data add up to the zone. |
| `input.ml` | The only way in for data from files. Every value is checked when the program runs. |
| `run.ml` | Reads raster and polygons, and decides which pixels belong to a watershed. |
| `../../spec/Envspec/ClassArea.lean` | The same definitions in Lean, related to the area of a list of pixels, and a bound on rounding. |
| `compare.py` | Runs the CoRE Stack function on the same inputs and compares. |
| `breaks.py` | The deliberate mistakes. |

## What is proved

Vox checks each time the code is compiled:

- each total that `kernel.ml` returns is the sum of the areas of exactly the pixels with that code (`Kernel.totals`);
- no total overflows, for up to 40,000 by 40,000 pixels of up to 447 m;
- no index is out of range, and there is one pixel area for each row;
- the areas of the codes 0 to 14 add up to the area of all pixels inside the zone (`Laws.conserved`). Missing data has a code of its own, so it cannot be lost or read as a class.

Lean proves about the same definitions:

- a total is the area of the pixels with that code, in the sense of `Envspec.areaOf` (`areaTo_eq`);
- if the area of a row's pixel is rounded by at most `e`, a total is off by at most `e` for each pixel of the class (`near`). With whole square centimetres, `e` is half a square centimetre;
- the areas of two different classes add up to the area of both (`two_classes`).

## What is not proved

- The Lean and the OCaml definitions are kept equal by hand. No tool compares them.
- `run.ml`, `wcs.ml` and `shape.ml`: decoding the files, which pixels belong to a watershed (the pixel's centre is inside), and the floating-point formula for the area of a row.
- `input.ml` is checked for its types, so it cannot pass a wrong code or a row that is too long. That it copies the right pixel is not proved.
- The Vox compiler, Z3, and the run-time system are trusted.

## Comparison with the CoRE Stack

On the nine published land cover maps of Chintamani, with 114 watersheds and 13 classes, the program and `compute_categorical_raster_areas_for_watersheds` give the same 13,338 areas. The largest difference is 0.16 square metres, which is the rounding to whole square centimetres.

This uses the sphere of the CoRE Stack function (`class-areas sphere`). On the WGS 84 ellipsoid (`class-areas ellipsoid`) the areas are smaller by 0.60%, so the hectares of the local pipeline are 0.60% too large in Chintamani. That is the one difference that is not rounding.

## Requirements that came from faults

| Fault | How it is excluded here |
|---|---|
| Missing data written as 0 ([#17](https://github.com/fplaunchpad/core-stack-backend/issues/17)) | Missing pixels have their own code and total. |
| Map area taken for ground area ([#35](https://github.com/fplaunchpad/core-stack-backend/issues/35)) | A pixel area for each row. A fixed area does not compile. |
| Class codes one too high ([#48](https://github.com/fplaunchpad/core-stack-backend/issues/48)) | Taking the next code does not compile. The caller still chooses which codes are crops. |
| Shares of plains and slopes over the wrong total ([#90](https://github.com/fplaunchpad/core-stack-backend/issues/90)) | Not yet: this stage gives areas and no shares. |
