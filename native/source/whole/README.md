# From files to crops, drought, runoff and balance

One contract for one watershed. It goes from the numbers of the files to the figures, and names no map, window or layer of the program. The contract is `right` in [source_spec.ml](source_spec.ml), and [source_kernel.ml](source_kernel.ml) has `run : input -> {a | right input a}`.

```sh
bash native/source/whole/build.sh                                  # proofs and program, 30 s
native/build/source_whole/edges                                    # input that has to be refused
.tools/venv/bin/python native/source/whole/test.py                 # Chintamani and 600 made-up inputs, 20 s
python3 native/source/whole/breaks.py                              # planted mistakes, 30 s
```

`run figures` in [run.ml](run.ml) takes the GeoTIFF of each year, the shapefile, the parts of soil and slope that [prepare.py](prepare.py) puts together, and the arrays of [reference/inputs](../../../reference/inputs). It takes 12 to 15 s for the 114 watersheds with 3 processes.

## What the contract says

**Input.** The outline and all grids as numbers m · 2^e or n / d. The bytes of the land cover maps with their years. Soil codes and slopes, each on its own grid. The first slope and the gradient of each bin. The ground area of a pixel for each row. Daily rain, evapotranspiration of each fortnight and the weather of the seasons.

**A pixel** is a row and a column of the grid of the maps.

- It is inside when its centre is inside the outline.
- Its class is the byte in the same row and column of the map. A pixel inside but beyond the map has no data.
- Its soil and slope are the cell that its centre is in. A centre on a line between two cells takes the eastern or southern one. `cell_under` in [shared_whole.ml](../shared_whole.ml) says this in degrees.
- Its slope becomes the gradient of its bin, the last one that begins at the slope or below.
- Its ground area is that of its row.

**Figures.** Each area is a sum over all pixels less than 10^12 rows and columns from the corner of the grid. No pixel of the outline is further away (`all_counted`). The figures of crops, drought, runoff and balance are defined from these sums as in the finished pipeline. [source_facts.ml](source_facts.ml) derives single figures from the contract alone: the areas of a year and the runoff of a day.

**Refusals.** A refusal has a reason and no figures, and the contract says that the reason is true. Good input is not refused for one of these reasons:

| Reason | It holds when |
|---|---|
| names | outline and climate have two names, or an empty one |
| numbers | a number is not a whole multiple of the unit, 1 / (9 · 2^100 · 5^20) of a degree, or a pixel has no size. Nothing is rounded |
| years | the maps are not those of 2017, 2018 and so on, 1 to 80 of them |
| frames | two maps, or maps and ground areas, are on two grids, or two maps have two sizes |
| bytes, cells | a map or a sheet has more or fewer values than it says |
| bins | the bins are not in order from 0, or one has no gradient |
| window | the outline has more than 40,000 rows or columns, or is too far away |
| area | a row of the outline has no ground area, or one that is not from 1 to 2 · 10^9 cm² |

## What it does not say

- **A missing part.** Crops with drought, and the runoff with and without rain on water, can each be missing. Then nothing is said, not even why. The contracts of the finished stages allow a refusal at any time, so a program that never gives crops satisfies this contract too. Only the tests find that.
- **Totality.** The program stops with an error when memory runs out or when library code fills an array wrongly. It gives no figures then.
- **What no number shows.** Rain, weather or ground areas of another watershed under the right name. A first day of rain other than 26 June 2017. A map with the wrong year on it. A grid with another datum or with its corner at the centre of a pixel. Soil and slope exchanged, when the values happen to be allowed in both. An outline with x and y exchanged that still meets the maps.
- **The definitions.** Three have no second form that a law could compare: the order of the corners, holes and parts in `region_of`, the limits of the conditions, and the years. The edge cases test them.

## Still given

- **Ground area of a pixel.** `run.ml` works it out in floating point, as `areas/run.ml` does. A proof needs the formula for the area between two latitudes on the ellipsoid (in Lean), bounds in whole numbers for pi, the sine and the inverse hyperbolic tangent, with an error of about 10^-16 of the value or less because two nearly equal areas are subtracted, and a check for each row that the given number is the nearest to every number between the bounds.
- **Bins of slope.** `prepare.py` works out the 100 numbers from 1 - exp(-13.86 tan s). The proof takes them as data. They are the same middles as in `reference/inputs`.
- **Slope.** The slopes come from Earth Engine, in hundredths of a degree. They are not worked out from elevation.
- **Drought indices.** `climate.weather` has the type `Season_spec.weather`, that of the finished join. The indices go there: a proof about them has to end in the arrays `spi`, `spi_known`, `vci` and `mai` of that record.
- Reading files, taking floats apart, the order of rows in the arrays of `reference/inputs`, and writing. `Outline_map` trusts that string functions are total.

## Tests

- **Chintamani.** All 1,283,526 figures equal those of the finished pipeline: 6,156 of crops, 50,274 of drought, 746,928 days of runoff and 480,168 numbers of the balance.
- **Published layer.** The weekly drought classes differ in 25 of 21,619 weeks. These are the 25 of [native/web](../../web/README.md), which explains 13 of them, and not the other 12. The sown land differs by 0.36 points in the median and 4.99 at most, because the project counts whole cells of 500 m.
- **Made-up input.** 3,000 inputs with 9,060,298 figures, none different. They have holes, several and overlapping parts, corners and cell lines on centres, pixels beyond the maps, missing data, 1 to 9 years, and grids of soil and slope that end too early. The pixels are counted in fractions in Python, and the figures come from `join/second.py`. Five changes of the Python side were each noticed.
- **Edge cases.** 51.
- **Planted mistakes.** Vox rejects 51 of 51, each with a counterexample. Seven more are ones that no proof speaks of, and the edge cases find all seven.

## Size

Lines without comments, by `experiments/reuse/count.py`: 259 of definition, 321 of law and 327 of code. About 420 of the 907 only join proved parts, and 53 repeat definitions of the finished stages for pixels of the plane. The finished folders are unchanged.
