# Areas of classes in a watershed

The rule in words, for revision `d5cdc25d` of CoRE Stack. Draft of 28 December 2026. A decision that the team has to confirm is marked **CHOICE**.

One rule with a table. The rule gives the area of the pixels that a *selection* takes, and its share of the area of another selection. A selection asks for the classes of a pixel on one or more maps. The tables of ten catalogue entries are in section 4. What they do not cover is in [boundary.md](boundary.md).

## 1. Numbers

- Every input and result is a whole number. **`M` = -1,000,000 means missing**, in maps and in results. No area is negative, so no result can be equal to `M` by accident.
- Areas are in cm². 1 ha is 100,000,000 cm².
- Shares are in millionths: 1,000,000 is all, 250,000 is 25%, and an intensity of 1.5 is 1,500,000.
- `R(a, b)`, for a ≥ 0 and b > 0, is a / b rounded to the nearest whole number, a half up: the largest whole number that is at most a / b + 1/2.

## 2. Inputs

| Input | Range |
|---|---|
| `W`, number of watersheds | 1 to 1,000,000 |
| grid: `H` rows and `D` columns | each 1 to 1,000,000, at most 1,000,000,000 pixels |
| `a`, area of a pixel for each row, cm² | 1 to 100,000,000,000. D × the sum of `a` is at most 10¹⁶ (1,000,000 km²) |
| `id` of each pixel | 1 to W, 0 for a pixel in no watershed |
| maps 0 to `K` - 1, a class for each pixel | K from 1 to 20. A class is -32,768 to 32,767, or `M` |

All maps are on the same grid. "Watershed" stands for any polygon: a zone around a water body, a farm, a district. A pixel is in one of them at most. Polygons that overlap need one run each, or one run for each group without overlap.

**The table** is an input too:

- `fill` for each map: a class, or `M`. It replaces a missing class before anything else.
- 1 to 200 *figures*. A figure has 1 to 20 *terms* and, if it wants a share, one selection called `below`.
- A *term* is a weight from 1 to 10 and a selection.
- A *selection* is the word `all` or `any` and 0 to 20 *tests*.
- A *test* is the number of a map and 1 to 64 ranges `lo` to `hi`, both ends included, with -32,768 ≤ lo ≤ hi ≤ 32,767. A single class is a range with lo = hi. Ranges may overlap.

## 3. The rule

**Step 1. Fill.** If a pixel is missing on a map whose `fill` is not `M`, it has the class `fill` there.

**Step 2. A test on a pixel** is *open* if the class is missing, else *yes* if the class lies in one of the ranges, else *no*. A missing class is open for every test, also for one that takes all classes.

**Step 3. A selection on a pixel.**

| | `all` | `any` |
|---|---|---|
| no | if some test is no | if every test is no |
| yes | if every test is yes | if some test is yes |
| open | otherwise | otherwise |

With no test, `all` is yes and `any` is no. So `all` with no test takes the whole watershed.

**Step 4. The figures of a watershed.** Take its pixels. If there are none, all results are `M`. Otherwise:

- `whole`: the sum of the areas of all its pixels.
- For each figure, `area`: the sum over the terms of weight × the area of the pixels where the term is yes. A pixel counts once for each term that is yes.
- `open`: the area of the pixels where one or more of the terms, or `below`, is open. Each pixel counts once and without weight.
- `under`: the area of the pixels where `below` is yes. `M` without `below`.
- `share`: `M` if there is no `below` or if `under` = 0. Otherwise R(1,000,000 × s, `under`), where s is the sum for `area` over only those pixels where `below` is yes.

For a figure with one term of weight 1, the true area lies between `area` and `area` + `open`, whatever the missing classes are.

> **CHOICE, a watershed without pixels** has missing figures. The local code gives 0.0, which reads as "none of this class". An area of 0 is right only when there are pixels.
>
> **CHOICE, `open`.** The code counts a missing class as "not in the set" and says nothing. `area` does the same, so the figures agree, and `open` says how much of the land was not known. With a limit on `open`, a figure could be `M` instead. That is for whoever reports it.
>
> **CHOICE, `any` with a gap.** A crop in one year is enough, also if another year is missing. The local code does the same. The Earth Engine code drops the pixel, as we read it, and the intensity can then be above 3 (fault 1).
>
> **CHOICE, `under` = 0.** Missing. The local code gives 0 for the intensity, the percent and the gain of forest. For the intensity 0 means "cropped before, but not this year", and that is another thing than "never cropped".
>
> **CHOICE, only pixels of `below` count in the share.** In all tables here each term lies inside `below`, so it changes nothing. It keeps a share within the sum of the weights when somebody writes another table.
>
> **CHOICE, a pixel is in or out.** The local code takes the pixels whose centre is inside. Earth Engine weights the pixels on the edge by the part that is inside.

**Refused.** The whole input, with no figures, if a number is outside its range, a list has the wrong length, or a test names a map that is not there. Missing data is never a reason to refuse.

## 4. The tables

`j: 8, 9` is a test on map j. Shares are given as "of ...". Without them a figure has no `below`. Every weight is 1 unless said.

**31, stream order.** Map 0: order of the stream, fill 0. Eleven figures: `all` 0: k, for k = 1 to 11, of the whole watershed.

> **CHOICE, of the whole watershed.** The orders do not add up to 100%. The rest is land without a stream. Both codes do so.

**117 and 118, crops.** Maps 0 to n - 1: land cover of the years from 2017 to the last one. No fill.

- *ever*: `any` 0: 8 to 11, 1: 8 to 11, and so on for all years. This is entry 117.
- For each year j that is wanted: 8, 9, 10, 11 and 8 or 9, each as `all` j: ....
- *intensity* of year j, of *ever*: weight 1 for `all` j: 8, 9, weight 2 for `all` j: 10, weight 3 for `all` j: 11. This is entry 118.

> **CHOICE, which years are in *ever*.** All from 2017 to the last year, also those before the first year that is wanted, as in the code. A new last year changes the intensity of all years, so all have to be worked out again (issue 21).

**201, gain of forest.** Maps: 0 forest at the start (0 or 1), no fill; 1 jurisdiction, fill 0; 2 gain, no fill. *Eligible*: `all` 0: 0; 1: 1 to 32,767; 2: any class. *Gained*: *eligible* and 2: 1, of *eligible*.

**208, loss and degradation at the edge of forest.** Maps: 0 change of large tree patches, no fill; 1 overall change of trees, no fill; 2 trees in most years, fill 0; 3 fringe, fill 0.

- fringe: `all` 3: 1, of the whole watershed.
- loss: `all` 0: 6, 7; 2: 1. Degradation: `all` 1: -1; 2: 1.
- both in the fringe, with 3: 1 as well, of the fringe.

> **CHOICE, area of the fringe.** Here it is the area of its pixels. The code takes the area of the drawn ring for the fringe, and pixels of 30 m for what lies in it. The ring is 50 m wide, so the two can differ. The code has the shares only as comments.

**211, trees among shrubs.** Maps: 0 context at the start, 1 context at the end (0 none, 1 tree among shrubs, 2 shrub near such a tree), 2 most frequent land cover at the start, 3 at the end. Fill 0 for all, as in the code.

- shrubland: `all` 2: 12. Isolated shrub: `all` 2: 12; 0: 0. Trees and shrubs: `all` 0: 1, 2. Trees among shrubs: `all` 0: 1.
- *loss*: `all` 0: 1; 1: 0, of trees among shrubs.
- what it became, `all` 0: 1; 1: 0; 3: ..., of *loss*: barren 7; built 1; water 2; 3; 4; crops 5, 8 to 11; shrubs 12; trees 6; **other 0, 13**.

> **CHOICE, `other`.** The code has no place for plantation (13, issue 283) and land without a class (0). With `other` the nine parts add up to the loss. Plantation could go to trees.

**214, tree classes.** One map in each case, fill -9,999: a pixel that is not forest is missing in the file, and that is known.

- density of a year: 0 low, 1 high, 2 missing data.
- height of a year: 0 short, 1 medium, 2 tall, 3 missing data.
- overall change: -2; -1; 0; 1; 2; 3 or 4; 5 missing data.

> **CHOICE, missing data is a class of its own here.** So `open` is 0, and the area without data is a figure.

**241, crops and trees of soil health.** Map 0: most frequent land cover of the last three years, no fill. Crops: 8 to 11. Trees and shrubs: 6, 12, 13.

> **CHOICE, which grid.** The code works on the grid of the soil map. The rule takes any grid. See fault 2.

**337, any classes of one map**, `all` 0: ..., of the whole watershed. **338, any classes in any of several years**, `any` 0: ...; 1: ...; and so on.

## 5. Examples

All were worked out by [runs/examples.py](runs/examples.py). A pixel has 1,000,000 cm² unless said, and all are in watershed 1. Figures are `area` / `open` / `share`.

1. *One class.* Classes 8, 8, 6, `M`, figure `all` 0: 8 of the whole: 2,000,000 / 1,000,000 / 500,000. `whole` is 4,000,000: a pixel without a class is part of the watershed.
2. *Fill.* The same with fill 0: 2,000,000 / 0 / 500,000.
3. *Rows, outside, empty.* Two rows with pixels of 1,000,000 and 999,993. Classes 8, 6, 8 and 8, 8, 6, ids 1, 1, 0 and 1, 2, 2, W = 3. Crops of the whole: watershed 1 has 1,999,993 of 2,999,993, share 666,666. Watershed 2 has 999,993 of 1,999,986, share 500,000. Watershed 3: all `M`, also `whole`.
4. *Ever, with gaps.* Three years: 8, 6, 6, 6; then 6, 10, 6, `M`; then `M`, 6, 6, 6. Crops in any year: 2,000,000 / 1,000,000. Pixel 1 is yes in spite of its gap, pixel 4 is open.
5. *Intensity.* 2017: 8, 9, 10, 6. 2018: 11, 11, 11, 6. 2019: 6 everywhere. *Ever* is 3,000,000. The intensities are 4,000,000 of 3,000,000 = 1,333,333, then 3,000,000, then 0.
6. *Never a crop.* 6, 6, then 7, 1: *ever* 0, and both intensities are `M`.
7. *Intensity with a gap.* 11, 11, then 11, `M`: *ever* 2,000,000 with nothing open. 2017: 3,000,000. 2018: area 3,000,000, open 1,000,000, share 1,500,000.
8. *Gain.* Start 0, 0, 0, 0, 1, `M`; jurisdiction 1, 1, 1, 0, 1, 1; gain 1, 0, `M`, 1, 0, 0. Eligible 2,000,000 / 2,000,000. Gained 1,000,000 / 2,000,000 / 500,000. Pixels 3 and 6 are open, pixel 4 is outside.
9. *Fringe.* Patches 6, 7, 6, 3, 6; change -1, -1, 0, -1, -1; trees 1, 1, 1, 1, `M`; fringe 1, `M`, `M`, 1, 1. Fringe 3,000,000, share 600,000. Loss 3,000,000, degradation 3,000,000. In the fringe: loss 1,000,000, share 333,333, degradation 2,000,000, share 666,667.
10. *No fringe.* One pixel 6, -1, 1, `M`: fringe 0, share 0. Loss 1,000,000. Loss in the fringe 0, share `M`.
11. *Trees among shrubs.* Start context 1, 1, 1, 1, 2, 0; end 0, 0, 0, 1, 0, 0; land cover 6, 6, 6, 6, 12, 12, then 8, 6, 13, 6, 7, 12. Shrubland 2,000,000, isolated 1,000,000, trees and shrubs 5,000,000, trees among shrubs 4,000,000. Loss 3,000,000, share 750,000. Crops, trees and other: 1,000,000 each, share 333,333.
12. *Change of trees.* -2, -1, 0, 3, 4, 5, `M`: 1,000,000 for -2, -1, 0 and 5, 2,000,000 for 3 or 4, and 0 for 1 and 2. Nothing is open.
13. *Soil health.* 8, 11, 6, 12, 13, 5, `M`: crops 2,000,000 / 1,000,000, trees and shrubs 3,000,000 / 1,000,000. Class 5 is in neither.
14. *Streams.* 1, 1, 3, `M`, `M`, `M`: order 1 has 333,333, order 2 has 0, order 3 has 166,667.
15. *Rounding.* One of three equal pixels: 333,333. Two: 666,667. A pixel of 1 cm² beside one of 1,999,999: 0.5 millionths, so 1.
16. *No test.* On 8, `M`: `all` takes 2,000,000, `any` takes 0, and nothing is open.
17. *Outside `below`.* Classes 8, 8, 6 and a second map 1, `M`, 1 with fill 0. Crops of second map: 1. Area 2,000,000, `under` 2,000,000, share 500,000 and not 1,000,000.
18. *Two terms on one pixel.* 8, 6 with weight 1 for crops and weight 2 for class 8, of the whole: area 3,000,000, share 1,500,000.
19. *Refused.* An id of 2 with W = 1, class 40,000, a pixel of 0 cm², two ids for one pixel, a map that is not there, a range 9 to 8, a test without a range, weight 0, a table without figures, and 100,001 pixels of 10¹¹ cm².

## 6. Points that are easy to leave open

1. **A test never sees a missing class as yes or no**, also not when its ranges take every class. So in example 8 a missing gain is open and not eligible.
2. **A missing class behind a `fill`** is an ordinary class in every test. A map can have the class of `fill` in its own data too. The rule does not tell them apart.
3. **The limits are on the input and not on the watershed.** The sum D × `a` counts pixels with id 0 as well.
4. **The same map, or the same test, may come twice** in a selection, and the same figure twice in a table.
5. **`area` is given also when `under` = 0**, and it is not limited to the pixels of `below`. Only `share` is.
6. **`open` of a share** contains pixels where only `below` is open, and those where a term is open but `below` is no.
7. **Order.** The results come by watershed from 1 to W, and in each by figure in the order of the table. The order of the pixels in a row has no effect.
8. **`area` is at most 2 × 10¹⁸**: 20 terms, each with weight 10, on 10¹⁶ cm². A share is at most 200,000,000. The product 1,000,000 × s can be far larger, up to 2 × 10²⁴, and the result still has to be exact.
9. **Refused comes first.** One bad number in a map that no figure uses refuses the input.

## 7. Settled readings

Questions that came up when a second program was written from these words ([reference](../../../reference/class_areas/README.md)).

1. **337 and 338** give one figure for all their classes together. 337 is a share of the whole watershed; 338 is an area without a share. Neither has a fill, so a missing class is open. 338 takes the same classes in every year.
2. **117 and 118, order of the figures**: *ever*; then for each wanted year the classes 8, 9, 10, 11 and "8 or 9"; then the intensity of each wanted year. A wanted year lies from 2017 to the last one, and the last one is at most 2036.
3. **211 and 214**: a class that no part names is in no part. So the nine parts of 211 can add up to less than the loss.
4. **A word other than `all` or `any`** refuses the input, and so does a number that is not whole.
