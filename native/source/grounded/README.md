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
- Every other definition is that of `Source_spec`, which takes the area of a row as an argument: here `Earth.area`, and in `whole` the area in the array that is given.
- Every row of the outline has an area.
- A refusal carries no figures and its reason is true. Reasons are those of `whole`, and a row without an area.

**The same figures.** The figures are right when they are right for `figures_right` of `Source_spec` with these areas (`answer_is`), and `whole` has the same condition with the areas of its array. What `source_facts.ml` of `whole` says of figures is proved there for any areas, so it holds for these too.

**Laws from the contract alone**, in [grounded_facts.ml](grounded_facts.ml), for any year, day, row and number of pixels:

- the area of each class in each year, and the runoff of each day
- each pixel of the outline weighs the area that Lean speaks of
- the area of a class or of all land is, row by row, the number of its pixels times the area of one, with nothing lost to the size of a machine number
- what crops and runoff need, and the reasons why they are missing
- each part of the input is read as it is given (`input_is`), so soil cannot stand for slope in contract and program together
- what a refusal says is so (`reasons_hold`)
- no input has both figures and a refusal for its names, numbers, maps or areas

**When a row has no area.** `because` in [earth.ml](earth.ml) says it in numbers, for all five programs. There are two reasons, and a refusal gives the row and the right one of them:

- a side of the row is more than 90 degrees from the equator, or a pixel is wider than a degree
- both are within those limits, and the area is less than 1 cm² or more than 2 · 10^9 cm²

A row has an area exactly when neither holds (`limits`).

**In square metres of the ellipsoid, for whole pixels.** Lean proves in native/ground that each area is within 0.5002 cm² of the integral over the pixel on the WGS 84 ellipsoid. [lean/Sums.lean](lean/Sums.lean) carries this to sums:

- The area of any set of n pixels is within 0.5002 · n cm² of its integral.
- That is at most 0.5002 / a of the area, when no pixel has less than a cm². For pixels of 965,700 cm² and more, as in Chintamani, it is less than 0.00000052.
- `number` and `Grid.sum` have the text of `number` and `Sum.area` in Vox, in [shared_sums.ml](../shared_sums.ml): row by row, the pixels that count times the area of one. `sum_those` proves that this is the sum over the pixels of the window that count, each once, and `sum_error` that it is within 0.5002 cm² for each of them.

[lean/Results.lean](lean/Results.lean) has each statement word for word, so a weaker theorem of the same name is not taken. [lean/Said.txt](lean/Said.txt) has what the theorems and the translated definitions say as Lean has read them, without notations and with the full names. It was read beside the files that it comes from, and `check.py` refuses any other text.

The step from Vox to Lean is by reading: that these two definitions are those of Vox, with "counts" for "has code g", and that `Grid.north`, `Grid.fits` and `Grid.area` are those of native/ground. No program compares them.

That error is a small part of the difference from the land itself:

| | share of the area |
|---|---|
| the sum of the pixels against the ellipsoid (proved) | less than 0.00000052 |
| the height of the ground, which is left out (native/ground) | about 0.03% at 900 m |
| whole pixels against the outline as drawn, over the 114 watersheds of Chintamani (measured) | median 0.024%, largest 0.15% |

The last is `run_change` against the area of each outline on the ellipsoid by PROJ.

## With the drought indices

[grounded_season.ml](grounded_season.ml) puts this layer under [native/source/season/joined.ml](../season/joined.ml). Then neither ground areas nor weather are given, and no bounds of the gamma distribution for the SPI either: [native/gamma](../../gamma) works them out inside `season`. The maps and the images have to be of one watershed, by name, or the input is refused. The areas depend on the outline and the maps and not on the weather, so those for the input serve for the input with the worked out weather too (`weather_apart`). Reasons for the areas come before those for the images.

`says` gives the contract in the words of `Joined` for the files and images as they are given: figures are for images of the same name and years, with the weather that these images give. `files_are` says that nothing but the weather differs from the files.

## Change, terrain and relief

The part that all share is in two files. [earth.ml](earth.ml) has the area of a row, an array for the rows from any row on, and the reason when a row has none; `whole` uses it too. [plane.ml](plane.ml) takes it to the grids and sums of [shared_terrain.ml](../shared_terrain.ml) and [shared_sums.ml](../shared_sums.ml). Each program then has one file with its contract, laws and code:

- [grounded_change.ml](grounded_change.ml): `change : input -> {a | is_answer input a}`
- [grounded_terrain.ml](grounded_terrain.ml): `labels`, with areas on the grid of the land cover and on that of the landforms
- [grounded_relief.ml](grounded_relief.ml): the same from heights. Its slopes come from the width and height of a pixel of the heights in millimetres, and those stay in the input.

The contracts say:

- A pixel weighs the area of its row on its own grid. By number it weighs 1.
- Codes, landforms, slopes, labels, shares, limits and the numbers of pixels with and without a landform are those of `Change_source`, `Terrain_source` and `Relief_source`.
- Each pixel of the watershed has an area, also when pixels are counted by number.
- A refusal carries no figures and names a true reason. For a missing area that is a row of the outline, and which of the two limits it is beyond.

The figures are right when they are right for `figures_right` of these three with `area_in`, the area of a row from the corner of a grid. There is one definition: the programs of [`../change`](../change/README.md), [`../terrain`](../terrain/README.md) and [`../relief`](../relief/README.md) take the area of each row as an argument, and have it from their arrays. So no part of the contract and no choice of the caller can be left out here. The code is one too: `figures` in `Change_join`, `Terrain_join` and `Relief_join` works for any area for each row, with a list of those of the outline.

**Laws from the contracts alone**, in [plane_facts.ml](plane_facts.ml), [change_facts.ml](change_facts.ml) and [relief_facts.ml](relief_facts.ml), for any window, row and number of pixels:

- each pixel of a watershed with figures has the area that Lean speaks of, on both grids
- the area of each code is, row by row, the number of its pixels times the area of one, with nothing lost to the size of a machine number. So the error in Lean above holds for these areas too.
- each part of the input is read as it is given
- by number a pixel counts 1, and by area the area of its row
- what a refusal says is so, and what figures of terrain and relief need is there
- no input to `change` has figures and is refused for its numbers, years, grids or bytes

`frame_is` in `plane.ml` proves that the area and the outline speak of the same grid, though each has units of its own.

## What the contract does not say

- **An answer.** The programs may stop or never end, as those below them: `Ground_kernel.run` and `Source_kernel.run` stop when library code fills an array wrongly. A program that never ends for some input would be accepted by the proofs, and the tests have to find it.
- **Which reason comes first**, when several are true. For `relief` it is not always the one of the program below.
- **`nearest`.** native/ground says of an array whether each area is the nearest whole number. This layer drops that, and has the bound of 0.5002 cm² alone.
- **A grid that goes round the earth.** Longitudes have no limit. On a grid wider than 360 degrees the same land can have two pixels in an outline, and both count.
- **A part of the outline without a pixel** counts for the rows. When a sliver without a pixel reaches a row that passes a pole, the watershed is refused.
- **The datum.** That the grid is in degrees on WGS 84 is taken from the file.
- **The bounds of runoff in Lean.** The error of the ground area is carried to areas, and not to runoff, which is a quotient of two sums.

## Still given

Bins of slope, slope itself, and the reading of files, as in `whole`. Without `grounded_season` the weather too. For `relief` the sizes of pixels in millimetres.

[without.ml](without.ml), [without_season.ml](without_season.ml), [without_change.ml](without_change.ml) and [without_relief.ml](without_relief.ml) put the layers into the runners of the programs below. It is proved that they hand on the input as it is, without its ground areas (`taken`), and that the answer is right for it. Not proved are the words of a refusal, and how `without_season` finds the images of a watershed. A refusal for a missing area gives the row and the limit, and one of `run_season` says what was wrong with the images. The tests look at both.

The runner of `change` can take the area on a sphere. This layer has the ellipsoid alone.

## Tests

- **`whole` and `season` on Chintamani**, 114 watersheds: `run` and `run_whole`, and `run_season` and `run_joined`, have 1,296,636 numbers and words each, names of fields not counted, and none differs. The given areas are those of `whole`'s runner. None of the 1,283,526 figures of the finished pipeline differs from `run`. The classes of drought in `run_season` differ from it in 12 weeks and 3 windows, for the reason in the README of [season](../season).
- **`whole` on made-up input**: 600 inputs with pixels of 0.2 to 450 m from pole to pole, against the second program of `whole` with the ellipsoid formula to 60 digits. None of 3,037,545 figures differs, and in 2,088 seasons the common land is a part of the land and not all of it. 33 inputs have a row without an area, and each refusal names such a row and the limit it is beyond.
- **`run_season` on input to refuse**: images of no watershed, of another one, of other years or of another place, and a row without an area. Each refusal says which it is.
- **`change` on Chintamani**: none of 8,892 numbers differs from the program with given areas, for each of two pairs of periods.
- **`change` on made-up input**: 1,500 watersheds and 1,382 inputs with a fault, against its second program with the same formula. None differs. 172 have a row without an area, and row and limit are right in each refusal for it.
- **`terrain` and `relief` on Chintamani**: no number differs from the programs with given areas, by area and by number: 6,384 numbers and words for `terrain`, and 7,980 for `relief`, with slopes from the heights and with given levels.
- **`terrain` and `relief` on made-up input**: 1,500 and 750 watersheds, and 1,139 and 509 inputs with a fault, against their second programs with the same formula. None differs. 136 and 94 have a row without an area, and grid, row and limit are right in each refusal for it.
- **Edges**: 17 for `whole`, 12 for `change`, 17 for `terrain` and 4 for `relief`, at and past the poles and with pixels at the limits of size.
- **Pinned laws.** `build.sh` and `build_change.sh` write the statements of `limits`, `answer_is`, `input_is`, `reasons_hold`, `weather_apart`, `says`, `files_are` and `frame_is`, with the two of `change_facts.ml`, out once more and compile them against the laws. So a law that says less does not pass the build. [`emptied_laws.py`](../emptied_laws.py) gives each of the 10 the result `true`, one at a time: the build finds every one.
- **`breaks.py`**: Vox rejects 121 planted mistakes, 26 of them in the part for `change` and 43 in that for `terrain` and `relief`, and Lean 9. 3 more are statements that hide a notation, put names of their own in the place of real ones, or say less, each with a proof that fits; the comparison with `lean/Said.txt` refuses them. Two that make a program stop are not a matter of the contract, and the tests find both.
- **Two reviews** made 40 changes each, half of them to definition and program together. Of these 80 the proofs reject 74. The other six are three programs that stop or never end, and three mistakes in the words of a refusal or in finding the images. The tests find all six.

`run` takes 46 s for the 114 watersheds and `run_whole` 18 s, two at a time on a busy machine. The difference is the work on ground areas.

## Size

Lines without blanks and comments, by `experiments/reuse/count.py`:

| Part | definition | law | code | not proved | test |
|---|---|---|---|---|---|
| shared: `earth`, `rows` | 37 | 55 | 15 | 3 | |
| `whole`: `grounded_spec`, `_kernel`, `_facts`, `without` | 49 | 131 | 48 | 7 | |
| `season`: `grounded_season`, `without_season` | 16 | 30 | 37 | 14 | |
| shared by the next two: `plane`, `plane_facts` | 51 | 98 | 24 | | |
| `change`: `grounded_change`, `change_facts`, `without_change` | 21 | 53 | 26 | 2 | |
| `terrain` and `relief`: `grounded_terrain`, `grounded_relief`, `relief_facts`, `without_relief` | 73 | 138 | 92 | 4 | |
| Lean: `Sums`, `Results` | | 104 | | | |
| Tests | | | | | 530 |

[shared_terrain.ml](../shared_terrain.ml), which `change`, `terrain` and `relief` use too, has 68 lines of definition, 188 of law and 88 of code. Not proved are the words of refusals and the search for images.
