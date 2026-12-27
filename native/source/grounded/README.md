# The ground area worked out, and not given

A layer on top of four joined programs: [whole](../whole), [change](../change), [terrain](../terrain) and [relief](../relief). Its input has no ground areas. The layer works them out with [native/ground](../../ground) from the grid of the maps, for the rows of the outline, and hands them on.

```sh
bash native/source/grounded/build.sh                          # whole and season: proofs and programs, 2 min
bash native/source/grounded/build_change.sh                   # change, 1 min
bash native/source/grounded/build_relief.sh                   # terrain and relief, 1 min
native/build/source_grounded/edges                            # input to refuse
.tools/venv/bin/python native/source/grounded/test.py         # whole and season: Chintamani and 600 made-up inputs, 5 min
python native/source/grounded/test_land.py                    # change, terrain and relief, 16 min; needs rasterio and geopandas
python3 native/source/grounded/lean/check.py keep             # the error of a sum, in Lean; unpacks 3.1 GB, 1 min
python3 native/source/grounded/breaks.py lean                 # planted mistakes, 1 min
```

`test.py` needs `native/build/inputs`, `native/build/india` and `native/build/chain.json`, and puts the images and the rain together itself. `test_land.py` needs what the tests of the three programs need, and the heights that `relief/test.py real` leaves. `breaks.py lean` needs what `check.py keep` leaves in `native/build/grounded`; without `keep` it is removed.

## What is proved for `whole`

**The contract** is `right` in [grounded_spec.ml](grounded_spec.ml), and [grounded_kernel.ml](grounded_kernel.ml) has `run : input -> {a | right input a}`. It names no array.

- A pixel weighs `Earth.cm2` of its row. That is a function of the grid of the maps and the row, and is the area of native/ground.
- Every other definition is that of `Source_spec`. The sums over pixels are written again with this weight.
- Every row of the outline has an area.
- A refusal carries no figures and its reason is true. Reasons are those of `whole`, and for a row without an area: it passes a pole, or its pixels are wider than a degree, or a pixel has less than 1 cm² or more than 2 · 10^9 cm².

**The same figures.** For any array that has the areas of the rows of the outline, figures are right for `Source_spec` with it exactly when they are right here (`same_figures` in [grounded_laws.ml](grounded_laws.ml)). So all that `source_facts.ml` of `whole` says of figures holds for these too.

**Laws from the contract alone**, in [grounded_facts.ml](grounded_facts.ml), for any year, day, row and number of pixels:

- the area of each class in each year, and the runoff of each day
- each pixel of the outline has the area that Lean speaks of
- the area of a class or of all land is, row by row, the number of its pixels times the area of one, with nothing lost to the size of a machine number
- what crops and runoff need, and the reasons why they are missing
- no input has both figures and a refusal for its names, numbers, maps or areas

**In square metres of the earth.** Lean proves in native/ground that each area is within 0.5002 cm² of the integral over the pixel on the WGS 84 ellipsoid. [lean/Sums.lean](lean/Sums.lean) carries this to sums:

- The area of any set of n pixels is within 0.5002 · n cm² of its integral.
- That is at most 0.5002 / a of the area, when no pixel has less than a cm². For pixels of 965,700 cm² and more, as in Chintamani, it is less than 0.00000052.
- A sum over a set of pixels is the sum over rows of number times area. This is the form of the last law in Vox.

The step from Vox to Lean is by reading: `Sum.area` in Vox and `by_rows` in Lean are the same expression, and `Grid.north`, `Grid.fits` and `Grid.area` are those of native/ground. No program compares them.

## With the drought indices

[grounded_season.ml](grounded_season.ml) puts this layer under [native/source/season/joined.ml](../season/joined.ml). Then neither ground areas nor weather are given, and no bounds of the gamma distribution for the SPI either: [native/gamma](../../gamma) works them out inside `season`. The maps and the images have to be of one watershed, by name, or the input is refused. It needs no change there: the array depends on the outline and the maps and not on the weather, so the array for the input serves for the input with the worked out weather too. Reasons for the areas come before those for the images.

## Change, terrain and relief

The part that all share is in two files. [earth.ml](earth.ml) has the area of a row, an array for the rows from any row on, and the reason when a row has none; `whole` uses it too. [plane.ml](plane.ml) takes it to the grids and sums of [shared_terrain.ml](../shared_terrain.ml). Each program then has one file with its contract, laws and code:

- [grounded_change.ml](grounded_change.ml): `change : input -> {a | is_answer input a}`
- [grounded_terrain.ml](grounded_terrain.ml): `labels`, with areas on the grid of the land cover and on that of the landforms
- [grounded_relief.ml](grounded_relief.ml): the same from heights. Its slopes come from the width and height of a pixel of the heights in millimetres, and those stay in the input.

The contracts say:

- A pixel weighs the area of its row on its own grid. By number it weighs 1.
- Codes, landforms, slopes, labels, shares, limits and the numbers of pixels with and without a landform are those of `Change_source`, `Terrain_source` and `Relief_source`.
- Each pixel of the watershed has an area, also when pixels are counted by number.
- A refusal carries no figures and names a true reason. For a missing area that is a row of the outline, and why it has none.

For `change`, `same_figures` says that figures are right with an array exactly when they are right without. For `terrain` and `relief` the same is proved for each part of the figures (`all_same`, `terrain_same`, `side_same`, and for relief `scale_same` and `counts_same`).

**Laws from the contracts alone**, in [plane_facts.ml](plane_facts.ml), [change_facts.ml](change_facts.ml) and [relief_facts.ml](relief_facts.ml), for any window, row and number of pixels:

- each pixel of a watershed with figures has the area that Lean speaks of, on both grids
- the area of each code is, row by row, the number of its pixels times the area of one, with nothing lost to the size of a machine number. So the error in Lean above holds for these areas too.
- what a refusal says is so, and what figures of terrain and relief need is there
- no input to `change` has figures and is refused for its numbers, years, grids or bytes

`frame_is` in `plane.ml` proves that the area and the outline speak of the same grid, though each has units of its own.

## What the contract does not say

- **An answer.** The programs may stop or never end, as those below them.
- **Which reason comes first**, when several are true. For `relief` it is not always the one of the program below.
- **The datum.** That the grid is in degrees on WGS 84 is taken from the file.
- **The bounds of runoff in Lean.** The error of the ground area is carried to areas, and not to runoff, which is a quotient of two sums.

## Still given

Bins of slope, slope itself, and the reading of files, as in `whole`. Without `grounded_season` the weather too. For `relief` the sizes of pixels in millimetres. [without.ml](without.ml), [without_season.ml](without_season.ml), [without_change.ml](without_change.ml) and [without_relief.ml](without_relief.ml) put the layers into the runners of the programs below and are not proved.

The runner of `change` can take the area on a sphere. This layer has the ellipsoid alone.

## Tests

- **`whole` and `season` on Chintamani**, 114 watersheds: `run` and `run_whole`, and `run_season` and `run_joined`, have 1,298,460 numbers each, and none differs. The given areas are those of `whole`'s runner. None of the 1,283,526 figures of the finished pipeline differs from `run`. The classes of drought in `run_season` differ from it in 12 weeks and 3 windows, for the reason in the README of [season](../season).
- **`whole` on made-up input**: 600 inputs with pixels of 0.2 to 450 m from pole to pole, against the second program of `whole` with the ellipsoid formula to 60 digits. None of 2,316,359 figures differs. 36 inputs have a row without an area.
- **`change` on Chintamani**: none of 10,260 fields differs from the program with given areas, for each of two pairs of periods.
- **`change` on made-up input**: 1,500 watersheds and 1,382 inputs with a fault, against its second program with the same formula. None differs. 172 have a row without an area.
- **`terrain` and `relief` on Chintamani**: no number differs from the programs with given areas, by area and by number: 6,523 numbers for `terrain`, and 8,127 for `relief`, with slopes from the heights and with given levels.
- **`terrain` and `relief` on made-up input**: 1,500 and 750 watersheds, and 1,139 and 509 inputs with a fault, against their second programs with the same formula. None differs. 136 and 94 have a row without an area.
- **Edges**: 17 for `whole`, 12 for `change` and 17 for `terrain`, at and past the poles and with pixels at the limits of size.
- **`breaks.py`**: Vox rejects 88 planted mistakes, 21 of them in the part for `change` and 28 in that for `terrain` and `relief`, and Lean 6. Two that make a program stop are not a matter of the contract, and the tests find both.

`run` takes 73 s for the 114 watersheds and `run_whole` 28 s, two at a time on a busy machine. The difference is the work on ground areas.

## Size

Lines without blanks and comments, by `experiments/reuse/count.py`:

| Part | definition | law | code | not proved | test |
|---|---|---|---|---|---|
| shared: `earth`, `rows` | 21 | 44 | 15 | | |
| `whole`: `grounded_spec`, `_laws`, `_kernel`, `_facts` | 144 | 406 | 41 | 11 | |
| `season`: `grounded_season` | 20 | | 47 | 13 | |
| shared by the next two: `plane`, `plane_facts` | 42 | 201 | 25 | | |
| `change`: `grounded_change`, `change_facts` | 34 | 106 | 21 | 5 | |
| `terrain` and `relief`: `grounded_terrain`, `grounded_relief`, `relief_facts` | 139 | 432 | 87 | 13 | |
| Lean: `Sums` | | 47 | | | |
| Tests | | | | | 427 |
