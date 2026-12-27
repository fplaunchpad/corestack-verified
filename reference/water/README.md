# Water areas by season: a second program, the published layer and the project's code

From the yearly land cover inside each water body to its area under water in each season, its extent, its size class, and the figures of the reports for each watershed. `second.py` is the rule of [`rule.md`](../../experiments/pipelines/A/rule.md) in whole numbers, written from the words of the rule and of [`boundary.md`](../../experiments/pipelines/A/boundary.md), without looking at `native/water`. 27 December 2026; project code at d5cdc25d. Everything here is a test, not a proof.

## Results for Chintamani, 2,676 bodies, 114 watersheds, nine years

| What | Against what | Result |
|---|---|---|
| `second.py` | the 15 worked examples of the rule | no difference in 45 comparisons |
| `second.py` | every result worked out alone, by fractions (`truth` in `cases.py`), on 4,010 made-up inputs | no difference. All 48 branches are reached. 118 wrong inputs are refused for the right reason, and 76 inputs at the good side of a limit pass |
| 393,345 pixels, the lists, the cropped land and the numbers of the layer from `inputs.py` | the raw files, read in another way | no difference |
| Our cropped land, with pixels measured on a sphere | the published layer of watersheds | the same 4,104 areas within 1 m² |
| Bodies from the pixels | the published layer | 2,652 agree: areas within half a cm² for each pixel, shares within one unit (0.0001 percentage points), size classes equal. The other 24 are explained below |
| Watersheds from the layer (section 4) | the project's functions, run on the layer | all 114 and the left-over agree within the bound of rounding. Shares are at most 16 units apart |
| Watersheds from the pixels | the same | the 93 without a cut body agree: shares within one unit, the ratio within 4, areas within 86 cm² |
| `layer`, on 600 made-up layers | the project's functions | 287 agree, 313 differ only by missing values that the project reads as 0 |

**The 24 bodies** have fewer pixels in their shape than the layer says. Their outlines leave the edges of the pixels, which no whole body does, so something cut the shapes, and the layer kept the areas of the whole body. This also holds for `5850180` and `5850006`, which list only watersheds of the tehsil and which `boundary.md` leaves open. 29 bodies are cut like this; five of them lose no pixel. If what the 24 lack is added back in equal parts, the areas of all 114 watersheds and the left-over agree with the project's.

**Shares from a layer are less exact in dry years.** The rule takes an area as extent times a share of four decimals. In `2_30156`, a year with 3 pixels of water in an extent of 3,296 moves the mean share in zaid by 16 units. From the pixels the difference is at most one unit.

**The project's rounding** to 0.01 ha is switched off in these comparisons. With it, shares of water differ by up to 1.38 percentage points and shares of cropped land by up to 0.37, in zaid in `3_6673`, and 0.07 in the next watershed. `boundary.md` has 0.06, which is what the published crop areas give.

**What the project does with missing values**, and the rule does not:

- a missing share, crop area or extent becomes 0;
- `_swb_ored_area` does not use the total area, and gives 0 where nothing is known;
- `add_area_ored_to_gdf` keeps an extent of 0 and a total area of 0. It also takes an extent of 0 from a year that has a share above 0 and an area of 0, and does not look at older years then.

**Arguments.** With `split` = 1 the mean kharif area moves by more than 10% in 28 watersheds. Both sides are from pixels here; against the project's sheet, which has the whole areas of cut bodies, it is 32, as in `faults.md`. `gaps` and `bare` change nothing in Chintamani: no pixel lacks data, and every watershed has a body.

## Where the rule was unclear, and how it is read here

1. **The left-over with `split` = 1.** A pixel may have watershed 0 although the list of its body has no 0. The body then has a part in the left-over, so a year that is missing for the body is missing there too. A 0 in the list is a part even if it holds no pixel. A body with neither has no part. Another reading would give 0 or a sum where this gives -1.
2. **"The extents add up to more than 10^14"** is read as the extents that are used, so also those found from a year or from the total area. A missing one counts as 0. The other reading, only the given ones, lets an extent of up to 10^20 through.
3. **Numbers of a layer that are not used**, such as a total area beside a given extent, still have to be in range.
4. **The order of the shares** is checked only in a year that has all three. Kharif missing and zaid above rabi is accepted.
5. **An extent of 0 in a layer** counts as unknown. A body that was never wet, with 0 everywhere, is therefore missing and not dry, and makes every year of its watersheds missing. From pixels the same body has an extent of 0. This follows the words, but may not be meant.
6. **Several faults in one input.** The rule does not say which is named. The tests have one fault each.
7. **A list of more than 100 watersheds** is refused as a number out of range.

## What this cannot show

- `second.py`, `truth` and the examples have the same reader or the same source, the rule. A wrong idea in the rule, or a sentence misread twice, shows no difference. The seven points above are of this kind.
- `base` = 1, `split` = 1, `gaps` and `bare` have no counterpart in the project. They are compared only with `truth` and the examples.
- The project's functions and `layer` get the same layer, and both sides get our cropped land. The code that made the layer runs on Earth Engine and was not run.
- The land cover, the shapes and the lists are taken as given. The good agreement of the bodies says that the layer was made from these maps, not that the maps are right.
- Cropped land is on the ellipsoid here. The published one is 0.6% larger, on a sphere ([#155](https://github.com/fplaunchpad/core-stack-backend/issues/155)), so shares of cropped land in the project's reports are lower than here for this reason too.
- The bounds in `published.py` are worked out from the rounding of the inputs. They are wide in years with little water. The table gives the differences that were found.
- One tehsil. Missing data and watersheds without a body occur only in made-up inputs.

**Shapes of the watersheds.** `inputs.py` takes them from `layer.zip`. `watersheds.json` has the same shapes rounded to eight decimals. Edges of watersheds run through centres of pixels, and the rounding moves 71 of them across an edge, counting each watershed alone. With `layer.zip` all published crop areas are met, with `watersheds.json` 210 of them are a pixel off. Two pixels, not of any body, are in two watersheds, and count in the cropped land of both.

## Files

| File | What it does |
|---|---|
| `second.py` | The rule: `pixels`, `layer`, `Refused` with its reasons. The text format of inputs is at the top of the file. With a file it prints the results, one item a line |
| `examples.py` | The 15 worked examples. `second.py` without a file runs them |
| `inputs.py` | Makes `pixels.txt`, `layer.txt` and `names.json` |
| `check_inputs.py` | The same numbers from the raw files with its own reading of TIFF and shapefile, its own test of a point in a shape, and areas by integration |
| `cases.py` | Made-up inputs, `truth`, the largest numbers, and the refusals. With a folder it also writes the inputs and the results, for other programs |
| `published.py` | Against the layer and the project's functions, which it reads out of the checkout |
| `breaks.py` | 57 mistakes put into copies of `second.py` and `inputs.py`. Each is caught, those in `second.py` by `cases.py` and those in `inputs.py` by `check_inputs.py` |

All exit with 1 if something is not as it should be. From the top of the repository; `inputs.py` and `breaks.py` need rasterio and geopandas, `published.py` needs pandas, the others at most numpy. `breaks.py` takes four minutes, the others together half a minute.

```sh
L=native/build/pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json
C=.tools/core-stack-backend; M=native/build/india; D=native/build/water-data
python reference/water/second.py
python reference/water/cases.py 4000 1
python reference/water/inputs.py $M $L $D
python reference/water/check_inputs.py $M $L $D
python reference/water/published.py $C $L $D
python reference/water/breaks.py $C $M $L $D
```
