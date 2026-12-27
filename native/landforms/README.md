# Landforms from elevation

From heights in whole centimetres, a zone and the size of the pixels to a landform, 1 to 11, for each pixel of the zone. The rule is in [`rule.md`](rule.md), with what we know about CoRE Stack's version in Earth Engine. The result goes to [land cover on terrain](../terrain/README.md), which takes landforms as given.

```
bash native/landforms/build.sh                   # needs the Vox compiler in .tools/vox and z3
native/build/landforms/edges                     # 51 checks with a known answer
python native/landforms/compare.py               # second program, Earth Engine's slopes, published map; 7 minutes, needs rasterio
python native/landforms/breaks.py                # deliberate mistakes, 2 minutes
bash native/landforms/lean/check.sh              # 15 minutes the first time: it builds a part of Mathlib in native/build
```

`run.ml` explains the arguments of `native/build/landforms/run`.

| File | What it has |
|---|---|
| `landforms_spec.ml` | The definition: ring, position, mean and deviation, limit, place on the scale, slope, class |
| `ring.ml` | Sums over a ring from running sums of the rows |
| `measure.ml` | Positions, sums, the spread is not negative, places on the scale by two cuts |
| `limits.ml` | There is one limit; code that finds it |
| `landforms.ml` | `right` and `from_right`, the contracts; `judge`, the total program on given parts; `landforms` and `from_elevation`, which fill the parts in |
| `landforms_laws.ml` | What follows, place by place |
| `handover.ml` | The result as `Zone.rows` |
| `lean/Landforms.lean` | What the whole numbers say about roots, tangents and logarithms |
| `run.ml` | Reads and writes files. Not proved |
| `second.py`, `compare.py`, `edges.ml`, `breaks.py` | Tests |

## What is proved

`from_elevation rule maps` gives an answer with `from_right`. **Status 0**: at every place of the map, for up to 40,000 rows and columns,

- the position is the height less the mean over the ring, rounded, with sums that the definition takes place by place over the whole square around the pixel (`positions_at`). The code takes differences of running sums, clamped at both edges. Heights that are missing, off the map or, with `clip`, outside the zone are left out;
- the slope is that of the four neighbours, or none, or undecided;
- mean and deviation are those of the positions of the zone, and the limit is the given one or that of the heights of the zone;
- the class follows from these (`classes_at`). It is 15 exactly outside the zone, and 14 wherever the height is missing (`class_range`).

**Status 1**, exactly when the shapes differ or a row has no size above 0. **Status 2**, exactly when the maps are accepted and a part that was filled in is wrong. It has not been seen. In both cases there are no classes. `landforms` is the same with slopes from another source.

About the definition:

- A pixel has one position (`one_position`), and the heights one limit (`one_limit`).
- `n q - s²` is never negative, so its root exists (`spread_from_0`).
- A lower pixel than a low one is low, and a higher one than a high one is high (`low_below`, `high_above`). The pixel at the mean is in the middle.
- The twelve rules of CoRE Stack in their order give the same class, and exactly one holds (`rules_agree`). Without a slope there is still a class wherever the slope decides nothing.
- Moving all heights by the same amount changes no position (`datum`). A ring at the height of the pixel gives 0.
- The handed-over zone has the same code at every place, and 15 beyond. 13 and 14 have no kind of terrain there.

In Lean, over the real numbers: comparing squares is comparing the index with the limit, on both sides (`index_below`, `index_above`); the three brackets hold the squared tangents of 5, 6 and 20 degrees (`five`, `six`, `twenty`); a limit below 3 is at most 3 less the logarithm, and one thousandth more would be too much, up to a millionth in the deviation (`limit_is`). That the formulas and the three numbers in Lean are those in Vox is read, not proved.

## What the contracts do not say

- That heights, zone and sizes of pixels belong together or are right, or that the zone is the one that was meant. It changes classes.
- What rounding a position to a micrometre changes. No bound is proved.
- That `from_elevation` ends with an answer. The code that fills in is not proved: it could stop, or give a wrong part and with that status 2.
- Without `clip`, that the map reaches 67 pixels beyond the zone. Places off the map are left out, and the caller has to give the margin.
- How a landform moves to another grid.
- That these classes are landforms that a person would see.

Trusted: the Vox compiler, Z3, Lean, and the primitives `Iarray.Refined.get`, `Int.Refined.div` and `Bigint`.

## Tests

- **`second.py`**, written from `rule.md`, adds up every place of each ring. No class, position, slope, sum or limit differs on 600 made-up maps with other rings, limits, gaps and zones; on SRTM for 114 watersheds (1,618,442 pixels) and for the tehsil as one, with and without `clip`; and on FABDEM for each watershed.
- **Earth Engine's slopes of SRTM**, 3,666,421 pixels: 92 are on the other side of a limit, all within 0.00008 degrees of it. The sizes of pixels are rounded to a millimetre here. None is undecided.
- **`breaks.py`**: 44 mistakes in the code or in the definition are rejected by Vox. Five in the definition, or in definition and code together, pass the proofs and are noticed by `edges` or `second.py`, and so are three in the runner.
- `second.py` and the program come from the same rule. A wrong idea in it shows no difference.

## Against the published map

The published landforms of Chintamani come from FABDEM. The grids were fixed before the first comparison, and no number was fitted. The last outline was not: pixels by their centre left 166 without a landform and not 111, so other outlines were tried, and the one that takes every pixel it touches gives exactly the published 111. `compare.py published` prints this table, with the proved program:

| Outline | Slope from | Same landform | Where the published one is not 5 | Without a landform (published: 111) |
|---|---|---|---|---|
| pixels by their centre | the published grid | 97.89% | 89.60% | 166, all 111 among them |
| pixels by their centre | 30 m of EPSG:3857, as if 30 m on the ground | 98.59% | 91.61% | 166 |
| pixels by their centre | 30 m of EPSG:3857, distances on the ground | 98.88% | 93.90% | 166 |
| all pixels touched | the same | **99.19%** | **94.99%** | **the same 111** |
| the tehsil as one zone | the same | 88.93% | | 0 |

The rings are on the published grid. The rest of this section comes from trials outside the program, which are not in this folder. With rings on the grid of EPSG:3857, or on that of FABDEM, 98.2% and 98.1% of the positions agree, against 98.9% (outline by centres).

**0.81% of the pixels still differ, and we do not know why.** Tried one at a time:

| Change | Same landform |
|---|---|
| mean and deviation from positions on the grid of EPSG:3857 | 99.32% |
| mean and deviation weighted by the part of a pixel inside | 99.33% |
| both of these | 99.24% |
| rings weighted by the part inside as well | 98.99% to 99.03% |
| places exactly on a circle counted in the other ways | 99.07% to 99.15% |

In the first of these, 10,636 of the 10,961 wrong pixels have another position, and at most 325 another slope. Pixels at an outline are wrong more often, 6.4% against 0.4%.

None explains the rest, and the two that help do not add up. `bestEffort` cannot: no watershed has more than 10 million pixels. Only a run in Earth Engine that exports the two positions, their means and deviations can settle it. The published map is an asset for all of India, and we have not seen the script that made it.

With SRTM in place of FABDEM the same landform comes out for 85.4% of the pixels.

## Limits and times

Up to 40,000 rows and columns, rings up to 100 pixels, heights from -1 to 10 km. On an Apple M4 Pro, one thread, other work running: 114 watersheds with SRTM 14 s, the tehsil as one zone 11 to 18 s, the slopes of 3.7 million pixels 5 s. Every map is worked out twice, once to fill it in and once to check it. The C program in `native/build/gpu` does both rings of 16.8 million pixels in 0.5 s.

## Lines

By [`count.py`](../../experiments/reuse/count.py), without blanks and comments: 295 definition, 349 law, 526 proved or filling code, 71 runner, 386 tests. Lean is not counted.
