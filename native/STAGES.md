# The stages and what passes between them

From the published land cover maps and daily rain to figures for each watershed. The computation of every stage is proved in Vox. The `_entry.ml` functions that check raw input and order the results are tested, and most have no specification. The same source is compiled to the native program and to WebAssembly.

| Stage | Folder | From | To |
|---|---|---|---|
| Class areas | `areas/` | land cover map, watershed | area of each class and of missing data, each year |
| Cropping intensity | `crops/` | class areas | sown area, intensity, sown share of the largest sown area |
| Runoff | `runoff/` | daily rain, land units (cover, soil, slope) | daily runoff of a unit and of the watershed |
| Water balance | `balance/` | rain, runoff, evapotranspiration | change of storage each fortnight and year, running total |
| Drought | `drought/` | weekly rain, normal rain, vegetation and moisture indices, sown area and usual area | class of each week |

[join/](join/README.md) joins the stages after the class areas in one native program, with the units, dates, codes and hand-overs proved. The page runs the same joins in WebAssembly, through `join/join_entry.ml`. [whole/](whole/README.md) joins the class areas to the rest as well: one native program from the pixels of a watershed to its figures.

[change/](change/README.md) is a second pipeline, change of land cover, on the same class areas. [terrain/](terrain/README.md) is a third, land cover on plains and slopes. [library/](library/README.md) has blocks that are not tied to a pipeline.

The step from satellite images to the land cover map is not here. It runs in Earth Engine.

## Conventions

- All numbers are OCaml `int`, 63 bits. No floating point in a proved kernel.
- Depths of water are in micrometres (1 mm = 1000), areas in square centimetres as in `areas/zone.ml`. Shares and indices are in hundredths of a percent (100% = 10000).
- A missing value is `-1` for a quantity that cannot be negative. A quantity that can be negative is returned with a flag. For areas, runoff and the balance, missing input gives missing output, and that is part of what is proved. Two rules differ: crops take a permitted gap as an argument, and in drought a missing index counts as no sign of drought, as in the CoRE Stack code. A caller has to report gaps in those.
- Days are counted from 0 in a series. The caller keeps the date of day 0. Hydrological years run from 1 July to 30 June.
- A choice that the CoRE Stack team has not made is an argument of the specification. Treatment of water in runoff (issue 15) is one: `water_runs_off : bool`.

## Rules for code that also runs in the browser

- First-order code: no closures as values, no functions passed as arguments, no functors, no exceptions for ordinary results, no strings, no floats, no library calls other than integer operations and `Iarray.length` and `Iarray.Refined.get`.
- Results are ints, booleans, tuples, records, or lists of these.
- Each stage has an `entry.ml` (named `<stage>_entry.ml`) with the functions to export. They take raw `int` and `int iarray`, check every value against the types of the kernel when the program runs, and return a value that says that the input was refused. `areas_entry.ml` is the exception: it stops with an exception, which is a trap in the browser, and passes functions. They never trust the caller.
- Every folder has a `breaks.py` in the manner of `areas/breaks.py`: deliberate mistakes that Vox has to reject.
