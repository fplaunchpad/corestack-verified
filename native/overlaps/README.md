# The area that two shapes share, and what is made of it

From outlines and a layer of polygons or pixels: shared areas, shares, the largest, the list, yield, rocks and aquifer class, extraction stage, zones, villages, the mean of a raster and the cropping intensity. The rule in words is [rule.md](../../experiments/coverage/overlaps/rule.md).

```
native/overlaps/build.sh               # the proofs in Vox, the program and the examples; needs .tools/vox and z3
python3 native/overlaps/lean/check.py  # the proofs in Lean; unpacks Mathlib (3 GB) and removes it; `keep` leaves it
python3 native/overlaps/breaks.py      # deliberate mistakes; needs both of the above, the second with `keep`
python3 native/overlaps/speed.py       # time, and a comparison with Shapely, which it needs
```

## What the area is

[area_spec.ml](area_spec.ml) is the definition, and the program runs it as it stands. It cuts a strip of latitude at every corner and at every crossing of two edges, measures the length that is inside at the middle of each slab, and adds up length times height, in whole numbers of any size. That is a way to calculate. It would be worth little as a definition, so Lean proves that its value is the area of a set of points.

The set and its area are written in Lean in the words of sections 2 and 3 of the rule:

- `Crosses`, `InRing`, `InPart`, `InShape` ([Points.lean](lean/Points.lean)): a ray to the east crosses an odd number of edges; an odd number of rings; at least one part. `in_ring_by_rays` shows for a point on no edge that this is the ray that points slightly further north and meets no corner.
- `ground` ([Strips.lean](lean/Strips.lean)): the sum over all strips `j` of 100,000 · `K_j` · the area of the part of the set in the strip. The area in square degrees is `volume` of Mathlib on the plane, the Lebesgue measure.

| Proved in Lean, for every shape and every unit above 0 | |
|---|---|
| `area_is_area` | the value of `area` is that area of the points of the shape |
| `shared_is_area` | the value of `shared` is that area of the points that are in both |
| `measure_ok` | `whole` is A and `cover` is C; `each` has every key whose region shares an area above 0, once, in growing order, with I(k), and no other |
| `double_iff` | the sum of the I(k) is above C exactly when two regions share an area inside the shape |
| `pixels_ok` | the list has every pixel of the grid with a shared area above 0, once, row by row, with that area |
| `cell_nearest` | each of the 12,000 `K_j` from 60° south to 60° north is the whole number nearest to the area on the WGS 84 ellipsoid. It is calculated by the definition of [native/ground](../ground/README.md), and no table is stored |
| `measures_are_sound`, `pixels_are_sound` | what the laws in Vox take as given holds for every shape that the program accepts |
| `ground_union`, `rectangle_area`, `shared_comm`, `shared_self`, `shared_nonneg`, `shared_le`, `shared_and_rest` | areas of disjoint sets add up; a rectangle is width times height; shared area is symmetric, not below 0, at most each area; a shape shares its own area with itself; inside plus outside is the whole |

`area_is_area` holds however the shape is cut, so one more cut changes nothing.

**By reading, and not proved**: that these Lean definitions say what the rule says; that [translate.py](lean/translate.py) writes `area_spec.ml` in Lean faithfully. It works on the syntax tree of the compiler and stops at anything that it does not know.

## What Vox proves of the figures

[figures_spec.ml](figures_spec.ml) defines the figures from the areas, on exact fractions, with one rounding at the end. The laws say each of them again in other words. [whole.ml](whole.ml) has the contract of the whole result, `result_says`, and [program.ml](program.ml) that from characters to lines, `is_output`. Every function there is `@ total`: it ends and does not raise.

| Section | Said again | In |
|---|---|---|
| 5 | each line has its key in order, its area and its share as rounded values, no share above 1; open and double share | `shares_say` |
| 6 | the largest is met, all others come after it, `tie` exactly when another has the same area, `enough` exactly when reached; the list falls, all in it reach `least`, and none that reaches it is left out | `top_says`, `list_says` |
| 7 | the sum along the list of polygons by position; not known exactly when the known share is too small or 0; between the least and the greatest yield | `yield_says` |
| 8 | dominant by rock or by polygon, class 0 exactly without a dominant rock | `rocks_say` |
| 9 | the largest with its class, or no polygon reaches `enough` | `stage_says` |
| 10 | the laws of section 6: `list` with 1/1000, `largest` with 0 | |
| 11 | value by its place in the file; not known exactly when nothing counts or too little; within half a unit of the least and the greatest value | `mean_says` |
| 12 | codes in other words; the number of maps with a crop; from 0 to 30,000; one line for each map | `year_says` |
| 13 | every village is given, or has less than half a square metre | `villages_say` |
| 14 | the first cause that holds is named, and without a refusal none holds; one answer for each shape | `refusal_says`, `answer_says` |

The answer `unsound` is in the program because Vox does not see the proof in Lean. `measures_are_sound` and `pixels_are_sound` say that it is never given. That Vox asks for exactly what Lean proves is by reading: both name `sound`, `sound_pixels` and `shape_in` of `area_spec.ml`.

## Tests

- [edges.ml](edges.ml): all 47 examples of the rule, the table of `K_j`, and both sides of each limit; 143 checks from text to lines.
- [breaks.py](breaks.py): 85 deliberate mistakes. Vox rejects 59, Lean 21, and the examples find 5 that are in a figure and in its law. A proof in Lean that fails shows that it depends on the changed line, and not by itself that the statement is false.
- [speed.py](speed.py): 114 shapes of 160 corners and 1,000 polygons of 120 corners, made up, take 16 seconds. In degrees all 1,226 shares are within the rounding of those of Shapely.
- The same 114 shapes as one shape with 114 parts, and 20 keys of 50 polygons each, take 130 seconds. The time grows with the square of the number of edges in a strip.

No figures of real layers have been compared.

## Kinds of hole

| Kind | What holds it |
|---|---|
| Refuses everything | `refusal_says` and `answer_says` say when there is no refusal; two mistakes in `breaks.py` |
| Empty after a refusal | a refusal is a case of its own, without figures |
| Same mistake twice | the laws use other words, and areas are tied to sets of points. A mistake in both the figure and its law is found by the examples only: five in `breaks.py` |
| One direction | not known, none, tie, enough, left out: each says when, and when not. For reading see below |
| Length or outside | one answer for each shape, one line for each key and year; a map with too few or too many values is refused; pixels are proved to lie on the grid |
| Empty hypothesis | the contract of `run` has none. The hypotheses `sound` and `sound_pixels` are proved in Lean |
| Claims too much | nothing is said of positions beyond the file; the file does not say what datum it uses |
| Unlinked argument | `is_output` starts from the characters, and every input is read as it is written (`round`) |
| The runner is not proved | 26 lines in [run.ml](run.ml): bytes to a list, and lines to the screen |
| May stop or never end | all is `@ total`. Memory and the stack are not modelled |

**Nothing holds these:**

- **A text that is read though it should not be.** `round` says that every input can be written and is read back. It does not say that nothing else is read. Examples cover 25 texts.
- **The names in the lines.** The numbers and their order are in the contract. That `open` stands before the open share is the definition of `figure_lines`, and the examples show it.
- **Which polygons get a position.** Yield, stage and `by-polygon` give each polygon its place as key. That a key is a place of a polygon with a number is proved for the yield. The rest is by the definition `by_position` and the examples.
- **The sums of sections 11 and 12** have the same shape in the figure and in its law. Bounds, places and codes are said separately.

## Trusted

The Vox compiler and Z3, Lean and Mathlib, `translate.py`, `lean/check.py`, and the run-time system with its whole numbers of any size.

## Input and output

`run FILE` reads one text. Words stand between blanks or line ends, and every number is a whole number of any size.

A **position** is a whole number of units, and `u` units are a hundredth of a degree, so a position `p` is `p / (100 u)` degree. With 8 decimals, `u` is 1000000 and a position is the number without its point. For any fraction `a / b` degree take `u = b` and write `100 a`; for 64-bit numbers `b` is a power of two that fits all of them. Nothing is rounded on the way in.

```
CALCULATION steps u  POLYGONS  SHAPES  MAPS
```

| Calculation | Entries | Number of a polygon |
|---|---|---|
| `shares` | section 5 | key, 0 for none |
| `largest n d` | 342: `largest 0 1` | key |
| `list n d` | 245: `list 1 1000` | key |
| `yield n d` | 23 and 24: `yield 1 2` | yield, -1 for none |
| `rocks K by-rock` or `by-polygon`, K the key of alluvium | 25 | rock, 0 for a blank name |
| `stage n d` | 26 | class, 0 for none |
| `villages` | 287 | village, 0 for none |
| `mean n d` | 246, one map | not used |
| `intensity n d gap-known` or `gap-zero` | 250, one map for each year | not used |

`n d` is the fraction `n / d` of the argument `enough`, `least` or `known`. With `degrees` for `steps` every strip counts the same, and only shares are given.

- A polygon is `polygon NUMBER` and its parts, a shape is `shape` and its parts. A part is `part` and its rings, a ring is `ring x y x y ...`.
- A map is `map x0 y0 dx dy rows columns per` and then `row v v v ...` for each row. Values are whole numbers of `1 / per`, and below 0 where there is none.
- A corner or yield that is not a number has to be written as a number out of range. A missing value of a raster is -1 and a class that is not whole is 0. The caller does this.

Each line of the output begins with the number of the shape, from 1. Areas are square centimetres, for `villages` square metres. Shares and yields are millionths, means and intensities ten-thousandths. `-` is not known or not given.

| Lines | |
|---|---|
| `N area A` | the area of the shape |
| `N key K AREA SHARE`, `N rock ...`, `N village ...`, `N polygon ...`, `N largest ...`, `N dominant ...` | one line for each, in the order of the rule |
| `N open S`, `N double S`, `N none S` | shares without a key or in several. `N none` alone: nothing is met |
| `N tie yes`, `N enough no` | |
| `N whole Y`, `N known S`, `N over-known Y` | yield |
| `N class C` | `alluvium`, `hard-rock` or `no-data`; for `stage` its number, 0 for No Data |
| `N known S`, `N mean M` | mean |
| `N year T KNOWN CROPPED INTENSITY` | |
| `N refused corner`, `N refused no-area` | the shape is refused, and the others are not |
| `refused CAUSE` | the whole run: `unit`, `layer-corner`, `number`, `limit`, `degrees`, `no-map`, `no-pixel`, `grid-range`, `other-grid`, `unreadable` |

## How we read the words

- **Order of the causes of a whole run.** The rule leaves it open. It is that of the table above, except that `unreadable`, and `no-map` for a mean, come first.
- **`villages` with `degrees`** is refused, as there are no square metres.
- **`rocks`**: the key of alluvium has the range of the other keys, 1 to 10^9.
- **A grid at 60° or 180°** is within the ranges, and so is a corner there.
- **Section 9 without a largest or not `enough`** gives class 0 and nothing else.

## The library

No block of [native/library](../library/README.md) is used, for one reason: they work on `int`, with 63 bits, and a shared area is a fraction of numbers with up to hundreds of digits.

| Block | Where it would fit | Smallest change |
|---|---|---|
| `rounding`, `shares` | every rounded share | the same with `Bigint.t` for `n`, `d`, `part` and `q`. The bounds against overflow fall away |
| `best` | the largest with ties to the lower key | a comparison of two places as argument in place of a score in `int`, and `tie` as a result |
| `ratios` | yield, mean, intensity | weights that are fractions |
| `spelled` | the input | words that are `Bigint.t` |

From [native/ground](../ground/README.md) the definition of the area of a pixel and its proof in Lean are used unchanged. Vox and Lean are joined in the way of that folder.
