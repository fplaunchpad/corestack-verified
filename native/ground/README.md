# The ground area of a pixel

From the grid of a file to the area of a pixel of each row on the WGS 84 ellipsoid, in whole square centimetres. Every pipeline takes this number as given.

```sh
bash native/ground/build.sh                 # Vox proofs and program, 30 s
python3 native/ground/lean/check.py keep    # Lean proofs, 40 s; unpacks 3.1 GB, and without `keep` removes them again
native/build/ground/vox/edges               # input at the edge of what is taken
python3 native/ground/test.py               # all rows of Chintamani, 3,000 made-up grids and lines for run.ml, 15 s
python3 native/ground/breaks.py             # planted mistakes, 2 min on a busy machine
```

A grid of 1,000,000 rows takes about 25 minutes.

Nothing is downloaded. `check.py` takes the built parts of Mathlib from `~/.cache/mathlib`.

## What is proved

**The area in Lean, over the reals.** [Ellipsoid.lean](lean/Ellipsoid.lean) defines the point of the surface at a latitude and a longitude, the surface element as the length of the cross product of its two derivatives, and the area as the integral of the element over latitude and longitude.

- `on_ellipsoid` and `normal_at`: the points are those of the ellipsoid, and the latitude is the geodetic one, the angle of the normal.
- `surface_eq`: between two latitudes and over a width w, the area is w · a²(1 - e²) · (z(sin n) - z(sin s)), with z(x) = (x / (1 - e²x²) + artanh(e x) / e) / 2. This is the formula of `areas/run.ml`.

**The number.** [ground_spec.ml](ground_spec.ml) works the area out in whole numbers: pi to 20 places, the sine by its series to the power 27, z by its series to the power 21, each in units of 2^-80. [Ground.lean](lean/Ground.lean) proves for every pixel between the poles that is at most a degree wide:

- `pixel_near`: before rounding, the number is within 0.0002 cm² of the area for each degree of width. For a pixel of 10 m that is 2 · 10^-8 cm².
- `area_nearest`: when `sure` holds, no whole number is nearer to the area than `area`.
- `area_within`: in any case `area` is within 0.5002 cm².

**The program.** `run` in [ground_kernel.ml](ground_kernel.ml) meets the contract `right` in [ground_answer.ml](ground_answer.ml). It takes a `frame` of [shared_whole.ml](../source/shared_whole.ml), with exact numbers m · 2^e or n / d, a first row and a number of rows. It gives the area of each row, and `nearest`, which is true exactly when every row is `sure`. [ground_facts.ml](ground_facts.ml) derives from the contract alone what `cm2` has for row k, in the words of the Lean theorems, and that a good grid is answered. It also says a second time what is taken: rows up to 90 degrees on both sides of the equator alike, the limits on areas and rows in other units, and that `nearest` is true when, with the errors on either side, no row reaches the middle between two whole numbers.

A refusal has a reason, and no areas. The contract says that the reason is true:

| Reason | It holds when |
|---|---|
| not whole | a number of the grid is not a whole multiple of 1 / (9 · 2^100 · 5^20) of a degree, it is written with an exponent of 2 beyond 300 or a denominator that is not above 0 (so 0^400 and -10/-1 are refused), or a pixel has no width or height |
| too many | the rows are not from 0 to 1,000,000, or the first one is more than 10^12 from row 0 |
| no pixel | that row passes a pole, or a pixel is wider than a degree |
| no area | that row has a pixel of less than 1 cm² or more than 2 · 10^9 cm² |

**How Lean and Vox meet.** [translate.py](lean/translate.py) writes all of `ground_spec.ml` in Lean from the compiler's syntax tree, and the theorems speak of that text. So the constants and formulas are not compared: there is one source. It stops at everything but whole numbers, their operators, `let` and definitions of the same file. [voxlean](../voxlean/README.md) would tie them without a translator, but it needs a compiler that is not published, and natural numbers.

## A sphere instead of the ellipsoid

CoRE Stack uses a sphere with the equatorial radius in `compute_pixel_area_grid` ([#155](https://github.com/fplaunchpad/core-stack-backend/issues/155)). [Sphere.lean](lean/Sphere.lean) proves for every pixel:

- Between 45° south and 45° north the sphere never gives less than the ellipsoid, and at most 0.674% more (`sphere_to_45`).
- Between 13° and 14° north, where Chintamani is, it gives 0.59% to 0.61% more (`sphere_at_13`). In the rows of the raster it is 0.598% to 0.603%.

So 1,000 hectares are given as 1,006. Shares of a watershed change far less, because all its rows are too large by nearly the same factor.

## Into the pipelines

`ground` of [source/whole](../source/whole/README.md) has the fields `frame`, `first` and `cm2`, with the same types. `Areas f` of `run { frame; first = 0; rows }` gives `cm2 = f.cm2`, with the `frame` and `first` of the request. That replaces `ground_of` in its `run.ml`. Both contracts allow the same areas, 1 to 2 · 10^9 cm². `figure` then says what `ground_at` is for each row. This step is not made here. No figure of Chintamani would change, because no row differs.

## What is only read

- The two constants: 6378137 m and 1 / 298.257223563, in Lean and in Vox. The proofs fail when the two differ, not when both are wrong. Only the edge cases find that.
- The definition of the surface element and of the area.
- `translate.py`, the part of [vox2lean.py](../lean/vox2lean.py) that reads the syntax tree, and that Lean's and Vox's whole numbers divide alike (Euclidean, and n / 0 = 0). The solver and Lean each have their own.
- That `Exact.units x` over `Exact.degree ()` is the number x of degrees, which Lean's `angle d v` takes as the latitude v / d.
- That a grid is in degrees of WGS 84 latitude and longitude, and that its corner is the corner of a pixel. No number shows that. The height of the ground is left out: the area is that on the ellipsoid. At 900 m above it, an area is 0.03% larger.
- Reading and writing. The program stops with an error when library code fills an array wrongly.

`nearest` says nothing of which row is not sure. A pixel of 10 m is not sure in about 4 of 10^8 cases, so this is rare.

## Tests

- **Chintamani**, 5,440 rows from 965,700 to 967,624 cm²: the proved number equals the one that `areas/run.ml` works out in floating point in every row (its formula, written again in `test.py`), and the one of a calculation with 60 digits.
- **Made-up grids**, 3,000 from pole to pole: all equal the calculation with 60 digits, 1,800 answered and 1,200 refused for the reason that it gives.
- **`run.ml`**: 11 lines with both forms of a number, `within`, each refusal and 7,000 rows.
- **Edge cases**, 30, among them a pixel whose area is 123055164.50004 cm², which is not decided.
- **Planted mistakes**, 62: 29 are rejected by Vox, each with a counterexample, 20 by Lean and 7 by the translator. 3 are found by the edge cases only: another radius in both languages, and two that stop with an error. The last 3 are statements that hide a notation, put a name of their own in the place of a real one, or say less, each with a proof that fits. Lean finds nothing wrong in them, and the comparison with `Said.txt` refuses them. Lean's proofs follow the form of the definitions, so a harmless change to `ground_spec.ml` can stop them too.
- [`Results.lean`](lean/Results.lean) has the exact statements that `check.py` asks for, and other axioms than the three of Lean and Mathlib are refused.
- [`Said.txt`](lean/Said.txt) has what the theorems and the translated definitions say as Lean has read them, without notations and with the full names. It was read beside the files that it comes from, and `check.py` refuses any other text.
