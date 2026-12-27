# Landforms from elevation

From heights in whole centimetres, a zone and the size of the pixels to a landform, 1 to 11, for each pixel of the zone. The rule is in [`rule.md`](rule.md), with what we know about CoRE Stack's version in Earth Engine. The result goes to [land cover on terrain](../terrain/README.md), which takes landforms as given.

```
bash native/landforms/build.sh                   # needs the Vox compiler in .tools/vox and z3
native/build/landforms/edges                     # 66 checks with a known answer
python native/landforms/compare.py               # second program, Earth Engine's slopes, published map; 2 minutes, needs rasterio
python native/landforms/breaks.py                # 100 deliberate mistakes, a minute
bash native/landforms/lean/check.sh              # 15 minutes the first time: it builds a part of Mathlib in native/build
```

`compare.py` runs its five parts three at a time, the longest in 100 seconds. `compare.py PART` runs one. `run.ml` explains the arguments of `native/build/landforms/run`.

| File | What it has |
|---|---|
| `landforms_spec.ml` | The definition: ring, position, mean and deviation, limit, place on the scale, slope, class |
| `filled.ml` | Arrays with a proved value at every place |
| `ring.ml` | Sums over a ring from running sums of the rows |
| `measure.ml` | Positions, sums, the spread is not negative, places on the scale by two cuts |
| `limits.ml` | There is one limit; code that finds it |
| `landforms.ml` | `right` and `from_right`, the contracts; `landforms` and `from_elevation`, the programs |
| `landforms_laws.ml` | What follows from the definition, which maps are accepted, what an answer says place by place |
| `reach.ml` | Which heights a landform depends on |
| `handover.ml` | The result as `Zone.rows` |
| `lean/Landforms.lean` | What the whole numbers say about roots, tangents and logarithms |
| `lean/same.py` | The tangents are the same numbers in Vox and Lean |
| `run.ml` | Reads and writes files. Not proved |
| `second.py`, `compare.py`, `edges.ml`, `breaks.py` | Tests |

## What is proved

`from_elevation rule maps` returns an answer with `from_right`. There are two cases.

**Status 0**, exactly when the zone has the shape of the heights, and there is a width and a height above 0 for each row and no more (`enough`, `needed`). Then at every place of the map, for up to 40,000 rows and columns:

- A pixel of the zone has as its position the height less the mean over the ring, rounded, with sums that the definition takes place by place over the whole square around the pixel (`positions_at`). The code takes differences of running sums. Heights that are missing, off the map or, with `clip`, outside the zone are left out. One height on the ring is enough (`one_is_enough`). Pixels outside the zone have no position.
- The slope is that of the four neighbours, a level from 0 to 4 exactly where all four have a height (`slopes_at`).
- Mean and deviation are those of the positions of the zone. The limit is the given one, or that of the heights of the zone (`numbers`).
- The class follows from these (`class_of_places`). It is 15 exactly outside the zone, and 14 for a pixel of the zone without a position (`class_range`).

**Status 1** otherwise, without any map. There is no third case. Vox knows the length that `Iarray.init` gives, but not the contents. It knows both for `Iarray.append`. So `filled.ml` builds each map from halves, and nothing is left to look over afterwards. `landforms` is the same with slopes from another source.

**What a landform depends on** (`out_of_reach`, `ground_out_of_reach`): two maps of heights that agree in the zone, on the rings around its pixels and beside its pixels give the same limit and the same class everywhere. With `clip` the rings drop out. This law does not repeat a formula. A mean over the whole map in place of the zone breaks it.

About the definition:

- A pixel has one position (`one_position`), and the heights one limit (`one_limit`). A half goes up, and a place at the outer radius is on the ring while one at the inner radius is not.
- `n q - s²` is never negative, so its root exists (`spread_from_0`).
- A lower pixel than a low one is low, and a higher one than a high one is high. The pixel at the mean is in the middle. Where the root is whole, a position at a limit is low or high, not in the middle (`at_a_limit`).
- A deviation of `d` metres is within a step exactly when `1 + d` is (`Metres.deviation`).
- On a plane that rises `a` in 1,000 to the east and `b` to the south, the squared tangent is `(a² + b²) / 1000²`, for pixels of any size (`Plane.slope`). A slope is undecided exactly between the two numbers of an angle.
- The twelve rules of CoRE Stack in their order give the same class, and exactly one holds (`rules_agree`). A formula with numbers for the places and the slope gives it too (`numbered`). Without a slope there is a class wherever the slope decides nothing.
- For one pixel, adding the same amount to its height and to each height on its ring keeps its position (`datum`). This is about the formula and not about maps, where a height can leave the range.
- The handed-over zone has the same code at every place, and 15 beyond. 13 and 14 have no kind of terrain there.

In Lean, over the real numbers:

- Comparing squares is comparing the index with the limit, on both sides (`index_below`, `index_above`), and the deviation in metres with a step (`deviates`).
- The three brackets hold the squared tangents of 5, 6 and 20 degrees (`five`, `six`, `twenty`), and a smaller squared tangent is a smaller angle (`slope_less`). `lean/same.py` compares these numbers with those in Vox at every build.
- A limit above 0.3 and below 3 is at most 3 less the logarithm, and one thousandth more would be too much, up to a millionth in the deviation (`limit_is`). At 0.3, the floor, the theorem says nothing.

That the formulas in Lean are those in Vox is read, not proved.

## What the contracts do not say

- That heights, zone and sizes of pixels belong together or are right, or that the zone is the one that was meant. It changes classes.
- What rounding a position to a micrometre changes. No bound is proved.
- That the program ends. It can run out of memory. It stops if floating point is wrong by more than a millionth in a power of ten, which it is for none of the 2,701 steps. A `failwith` or an endless loop in `landforms` would pass the proof.
- That the map reaches far enough around the zone: one pixel for the slopes, and without `clip` the outer radius of the rings, 67 pixels. Places off the map are left out. `run` takes this margin around each window. A caller of the library has to do so.
- How a landform moves to another grid.
- That these classes are landforms that a person would see.

Trusted: the Vox compiler with what it knows about `Iarray`, Z3, Lean, and the primitives `Iarray.Refined.get`, `Int.Refined.div` and `Bigint`.

## Tests

- **`second.py`**, written from `rule.md`, adds up every place of each ring. No class, position, slope, sum or limit differs on 600 made-up maps with other rings, limits, gaps and zones; on 20 maps with four zones in windows, slopes from the map and rows of different widths; on SRTM for 114 watersheds (1,618,442 pixels) and for the tehsil as one, with and without `clip`; and on FABDEM for each watershed.
- **The runner** refuses a window that cuts its zone, a zone without a window, and a slope that is not 0 to 4 or 255.
- **Earth Engine's slopes of SRTM**, 3,666,421 pixels: 92 are on the other side of a limit, all within 0.00008 degrees of it. The sizes of pixels are rounded to a millimetre here. None is undecided.
- **`breaks.py`**: 88 mistakes in the code, the definition or both are rejected. Two that keep the program from ending with an answer pass the proof and are noticed by `edges`, and ten in the runner by `second.py`.
- `second.py` and the program come from the same rule. A wrong idea in it shows no difference.

## Against the published map

The published landforms of Chintamani come from FABDEM. The grids were fixed before the first comparison, and no number was fitted. The outline was not fixed: pixels by their centre left 166 without a landform and not 111, so the one that takes every pixel it touches was tried, and it gives exactly the published 111. The two last variants follow from the code of CoRE Stack and were found by two reviews. `compare.py centre` and `compare.py touched` print this table:

| Outline | Slope from | Same landform | Where the published one is not 5 | Without a landform (published: 111) |
|---|---|---|---|---|
| pixels by their centre | the published grid | 97.89% | 89.60% | 166, all 111 among them |
| pixels by their centre | 30 m of EPSG:3857, as if 30 m on the ground | 98.59% | 91.61% | 166 |
| pixels by their centre | 30 m of EPSG:3857, distances on the ground | 98.88% | 93.90% | 166 |
| all pixels touched | the same | 99.19% | 94.99% | the same 111 |
| and a pixel in several watersheds belongs to the last one | the same | **99.37%** | **95.80%** | the same 111 |
| and mean, deviation and limit come from 30 m of EPSG:3857 | the same | **99.52%** | **98.07%** | the same 111 |
| the tehsil as one zone | the same | 88.93% | 53.19% | 0 |

All but the row for EPSG:3857 are from the proved program, with rings on the published grid. In that row `second.py` puts the positions on the scale of other sums, which the proved program has no argument for.

- **The last one**: 34,611 pixels are touched by more than one outline. `terrain_raster.py:72` ends with `.mosaic()`, where the last image is on top. We take the order of `india/watersheds.json` for the order of the asset, which we have not seen.
- **EPSG:3857**: `terrain_utils.py:9` sets that projection with 30 m, and `reduceRegion` in lines 14 to 53 has no scale.

0.48% of the pixels still differ, and we do not know why. Only a run in Earth Engine that exports the two positions, their means and deviations can settle it. The published map is an asset for all of India, and we have not seen the script that made it.

**Class 9.** The published map has it at 88 pixels, and we agree at none. By the rule (`terrain_utils.py`, the last `where`) it is high land on the small ring and low land on the large one. All 88 pixels are touched by several outlines, and no watershed gives 9 there. At 86 of them one watershed gives a class below 9 and another one above, mostly 5 and 10. So these numbers look like a mean of two class numbers. The code in the repository does not make such a mean. [`class_nine.py`](../../reference/terrain/class_nine.py) runs its own function on Earth Engine for the neighbouring watersheds and merges them with `mosaic()`: at each of these pixels that we tried, in 4 of the 10 groups, one watershed gives 5, the last one 10 or 11, and the merged map has the last one. So the published map of all India was made in another way, and we have not seen its script. This concerns about 500 of 1.6 million pixels here.

With SRTM in place of FABDEM the same landform comes out for 85.4% of the pixels.

## Limits and times

Up to 40,000 rows and columns, rings up to 100 pixels, heights from -1 to 10 km. On an Apple M4 Pro, one thread, other work running: 114 watersheds with SRTM 7 s, the tehsil as one zone 5 to 7 s, the slopes of 3.7 million pixels 4 s. The C program in `native/build/gpu` does both rings of 16.8 million pixels in 0.5 s.

## Lines

By [`count.py`](../../experiments/reuse/count.py), without blanks and comments: 389 definition, 686 law, 534 code, 89 runner, 604 tests. Lean is not counted.
