# Trees: patches, fringes, trees among shrubs, canopy and change

The rule in words, for revision `d5cdc25d` of CoRE Stack. Draft of 28 December 2026. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible, it is an argument, with a name in `code letters`. *Code* says what CoRE Stack does. What is covered is in [boundary.md](boundary.md), what looks wrong in [faults.md](faults.md).

Four parts, each with results of its own:

- **A, trees** (section 3): which pixels have trees.
- **B, patches** (section 4): large and small patches, the ring along the edge of large ones, and the change between two periods.
- **C, trees among shrubs** (section 5).
- **D, canopy and overall change** (section 6), pixel by pixel.

B is the largest. If only one part is made, take A and B.

## 1. Numbers and codes

- All inputs and results are whole numbers. **`M` = -1,000,000 means missing**, as in [class_areas](../class_areas/rule.md). **`N` = -9,999 means "known to be no forest"**, only in part D.
- Lengths are in mm, areas in cm². 1 ha is 100,000,000 cm².
- Land cover: 1 built-up, 2 to 4 water, 6 trees, 7 barren, 8 to 11 crops, 12 shrubs, 13 plantation. 5 is allowed and is no tree. **0 is no data and is read as `M`.**

| Result | Codes |
|---|---|
| trees | 1 yes, 0 no, `M` |
| size of the patch | 1 large, 0 small, 2 no trees, `M` |
| ring | 1 in the ring, 0 not, `M` |
| change of patches | 0 to 7 as in the code, 8 no trees in either period, `M` |
| context | 1 tree among shrubs, 2 shrub near such a tree, 0 neither, `M` |
| density, height | the class, `N`, `M` |
| overall change | -2 loss, -1 degraded, 0 no change, 1 improved, 2 gain, 3 and 4 partly degraded, 5 no health data, `N`, `M` |

## 2. The grid and distances

A grid has `H` rows and `D` columns. Row 0 is the northern one, column 0 the western one. For each row `r` three numbers are given:

- `w[r]` and `h[r]`, the width and height of its pixels on the ground, in mm, each from 1,000 to 1,000,000;
- `a[r]`, the area of a pixel, 1 to 10¹¹ cm², from `native/ground`.

For a grid in degrees with steps `dx` and `dy`, `w[r]` is the nearest whole number to `kx · dx` and `h[r]` that to `ky · dy`. `kx` and `ky` are the mm in a degree at the latitude of the centre of row `r`, from section 2 of [zones/rule_1.md](../zones/rule_1.md). A pixel of 30 / 111,319.49 degrees is 29.18 m wide and 29.82 m high at 13.5°, and 24.60 m by 29.90 m at 35°.

**Every distance asked for a pixel in row `r` uses `w[r]` and `h[r]`**, for the other pixel too. Over 100 m the width changes by less than one part in 50,000 below 40°. For two pixels that are `i` rows and `j` columns apart (both 0 or more):

- **centre to centre**: `√((j·w)² + (i·h)²)`
- **centre to pixel**, from the centre of the first to the nearest point of the second: `√(x² + y²)`, where `x = (j - 1/2)·w`, or 0 if `j` = 0, and `y = (i - 1/2)·h`, or 0 if `i` = 0.

Nothing is rounded. Compare squares: `(j·w)² + (i·h)² ≤ R²`, and for the second `((2j - 1)·w)² + ((2i - 1)·h)² < (2F)²`, with 0 for a term whose `j` or `i` is 0.

> **CHOICE, distance on the ground.** *Code*: two answers. The ring is drawn with `buffer` in metres on the ground. The circle is a kernel of 100 "meters", and we do not know whether Earth Engine takes the true width of a pixel or its nominal 30 m. Both give 37 pixels up to 27.0° north. From 27.1° the ground gives 41, from 33.7° 43.
>
> **CHOICE, which grid.** The rule takes any grid, and all maps of a step are on the same one. *Code*: 25 m for the patches (2.5 pixels of the land cover), 30 m for the ring and the context, 25 m for canopy and change. The 30 m are asked for as a scale without a grid. The images are made from several years, so as we know the documentation the grid is that of degrees with steps of 30 / 111,319.49 from 0° and 0°. Each such pixel takes the value of one pixel of the stored image, or of its copy in 20 m. If somebody exported the context as a map, or looked at it at another zoom, the circle would hold other pixels and the result would differ. We propose 10 m or 25 m for part B, for the reason under "Area of the ring".
>
> In Chintamani, 2017 to 2019, ha:
>
> | | 10 m | 25 m | 30 m, every third pixel |
> |---|---|---|---|
> | large patches | 27,418 | 27,584 | 28,522 |
> | small patches | 8,335 | 5,999 | 7,193 |
> | ring | 26,013 | 23,837 | 26,673 |
> | trees among shrubs, shrubs near them, 2017 | 464, 3,426 | | 475, 2,908 |

**Two arguments for what is not known.**

- `gaps`, for a pixel without data inside the grid: `none`, it counts as land without trees or shrubs; `open`, it stays `M`.
- `outside`, for everything beyond the four sides of the grid: `none` or `open`, the same.

> **CHOICE.** *Code*: `none` for both. Missing data next to a forest then makes a fringe, and the border of the tile too. With `open` the result says `M` where the answer hangs on what is not known. We propose `open`, and maps with a margin of 200 m around the land that is reported.

## 3. Part A: trees

A pixel has **trees** if its class is 6 or 13. `M` stays `M`.

**Most of three years** (entries 206 and 215). `vote`:

- `tree`: ask each year for trees. Two or three yes: 1. Two or three no: 0. Otherwise `M`.
- `class`: if two of the three classes are equal, take that one, otherwise that of the middle year. Then ask it for trees. `M` is a class like the others here.

> **CHOICE, `vote`.** *Code*: `tree` for the ring, `class` for the patches. Trees, single crop, plantation (6, 8, 13) are trees for one and not for the other. In Chintamani 624 ha are trees only by `tree` and 310 only by `class`, of 35,753 (2017 to 2019). The loss in the ring is taken from the patches and counted on trees of the ring, so the two should agree. We propose `tree`.
>
> **CHOICE, one known year.** With two years missing the rule gives `M`. *Code*: the ring takes the year that is known.

**From 10 m to 25 m** (entry 216). A pixel of the new grid is 2.5 old ones wide and high. The first corners of both grids are the same, and there are `⌈H / 2.5⌉` rows and `⌈D / 2.5⌉` columns. An old pixel has as weight the part of it that lies in the new one. For columns: new column `2k` holds old columns `5k`, `5k + 1` and half of `5k + 2`. New column `2k + 1` holds half of `5k + 2`, and `5k + 3` and `5k + 4`. Rows alike. So the weights are 4, 2 and 1 quarters, and 25 quarters in all. Old pixels without data, or beyond the last row or column, have no weight. If nothing has weight, the result is `M`.

- `vote` = `class`: the class with the largest weight, at a tie the smallest one. Then ask it for trees.
- `vote` = `tree`: 1 if the trees have more than half of the weight that is known, else 0.

> **CHOICE.** *Code*: `class`. Trees and plantation then vote against each other. A pixel with 56% trees of the two classes and 44% of one crop is no tree. The code for the overall change joins its classes before the vote, for just this reason. We propose `tree`.
>
> **CHOICE, a tie of classes.** In the code it hangs on the order of reading and on parts of a millionth of a pixel. 512 of 76,800 made-up pixels had a tie.

**From the global land cover map GLC-FCS30D** (entry 182). Its classes are 10, 11, 12, 20, 51, 52, 61, 62, 71, 72, 81, 82, 91, 92, 120, 121, 122, 130, 140, 150, 152, 153, 181 to 187, 190, 200, 201, 202, 210 and 220. Forest is 51, 52, 61, 62, 71, 72, 81, 82, 91, 92 and 185 (mangrove). The other classes are 0. Every number that is not a class is `M`.

> **CHOICE, 0.** 0 is the fill value of the map. *Code*: it is land without forest, and every other unknown number has no data. Then a gap in the later year is a loss of forest.
>
> **CHOICE, mangrove.** It is forest here. The code for the hazards leaves it out.

## 4. Part B: patches

**Inputs**: a map of trees, `w`, `h`, `a`, and the arguments `join`, `least` (from 1 to 10¹⁶ cm²) and `width` (from 1 to 1,000,000 mm). *Code*: 8, 1 ha, 50 m.

**Patch** (entry 217). Two tree pixels are joined when one can walk from one to the other over tree pixels, each a neighbour of the one before. A patch is the set of all tree pixels that are joined to one of them. `join` = 8: neighbours share a side or a corner. `join` = 4: they share a side. This is the definition of a water body in [zones/rule_1.md](../zones/rule_1.md), section 3, with trees for water.

**Its area** is the sum of `a` over its pixels.

**Its size**:
1. `least` or more: large. This is certain, whatever is missing.
2. Otherwise, if one of its pixels has a neighbour (by `join`) that is `M`, or lies beyond the grid with `outside` = `open`: `M`.
3. Otherwise small.

> **CHOICE, `join`.** With 4 the large patches of Chintamani have 25,290 ha and not 27,418.
>
> **CHOICE, `least`.** The limit is met by equal areas. The number of pixels in 1 ha changes with the latitude: 17 pixels of 25 m at 13.5°, 18 at 24°. *Code*: the area of the drawn patch, in a UTM zone for the size and on the ground for the ring. The scale of UTM is 0.9996 in the middle of a zone, so areas are up to 0.08% too small there and up to 0.2% too large at its edge.
>
> **CHOICE, borders.** A patch is all of it, also what lies in another watershed or district. *Code*: patches are cut at the district for the size, and 100 m outside the watershed for the ring. See faults 2 and #477.

**The ring** (entry 207). For a pixel of a **large** patch, look at all pixels, and all places beyond the grid, whose distance centre to pixel is **less than `width`**:
1. if one of them has no trees: 1;
2. otherwise, if one of them is `M`: `M`;
3. otherwise 0.

A pixel of a small patch, or without trees, has 0. A pixel that is `M`, or whose size is `M`, has `M`.

This is the ring that one gets by drawing the patch and taking away all points that are 50 m or more from its edge: a pixel is in the ring when its centre is. The nearest point outside a patch always belongs to a pixel without trees, so other patches need no thought. Holes have a ring too. In pixels of 10 m the ring has 5 rows along a straight edge, in those of 25 m or 30 m it has 2.

> **CHOICE, small openings.** One pixel without trees makes a ring around it. In Chintamani 26,673 of the 28,522 ha of large patches are ring, 94%. If openings below 1 ha made no ring it would be 23,299. So the ring is nearly the forest, and loss "in the fringe" is nearly all loss. The team should say what a fringe is meant to tell. The rule keeps the openings, as the code does.
>
> **CHOICE, area of the ring.** The rule gives pixels, and the area is the sum over them. *Code*: the area of the drawn ring for the fringe, and pixels of 30 m for what is lost in it. Two rows of 30 m are 60 m and not 50. For a square forest of 1.2 km the drawn ring has 23.00 ha and its pixels 27.36. With 10 m or 25 m both are equal along straight edges.

**Change of patches** (entry 218), from the sizes in period 1 (lines) and 2 (columns):

| | small 0 | large 1 | no trees 2 |
|---|---|---|---|
| **small 0** | 0 | 2 | 6 |
| **large 1** | 3 | 1 | 7 |
| **no trees 2** | 4 | 5 | 8 |

If either is `M`, the result is `M`. 6 and 7 are the loss of entry 208.

> **CHOICE, 8.** *Code*: 255, no data. So land without trees cannot be told from missing data. The table for 208 asks for 6 and 7 only, so 8 is a plain no there.
>
> **CHOICE, a cut patch.** 3, large to small, is no loss in entry 208, though the patch may have lost most of its trees. The lost pixels themselves have 7.

## 5. Part C: trees among shrubs

**One year** (entry 209). Inputs: a map of classes, `w`, `h`, and `circle`, from 1 to 1,000,000 mm. *Code*: 100 m.

**The circle** of a pixel holds all pixels whose distance centre to centre is at most `circle`, the pixel itself too, and the places beyond the grid. Let `n` be their number, `s` the number of those that are shrubs, and `u` of those that are `M`.

- A tree pixel is *among shrubs* if `2s > n`. It is not if `2(s + u) ≤ n`. Otherwise this is `M`. A pixel that is `M` is `M` here too, and so is a place beyond the grid with `outside` = `open`. All other pixels are not.

Then:
1. A pixel that is not shrub has 1 if it is among shrubs, `M` if that is `M`, else 0.
2. A shrub pixel has 2 if its circle holds a tree among shrubs. Otherwise `M` if its circle holds an `M` of the line above. Otherwise 0.

> **CHOICE, a half is not enough.** Of 37 pixels 19 have to be shrubs. The tree itself counts in `n`, and never as shrub, and so do its neighbours in the same patch. So trees in the middle of a belt wider than about 80 m are never among shrubs.
>
> **CHOICE, which land.** For a watershed, `n` and `s` are those of the whole land around, and trees outside its line count for shrubs inside. The rule needs 200 m around the watershed for that. *Code*: 110 m. See fault 3.

**Three years** (entry 210). If two or three of the contexts are equal, and not `M`, take that one. Otherwise `M` if one of them is `M`. Otherwise they are 0, 1 and 2, and `tie` = `smallest` gives 0, `middle` the middle year. *Code*: the mode of Earth Engine, which gives the smallest according to [#949](https://github.com/fplaunchpad/core-stack-backend/issues/949).

## 6. Part D: canopy and overall change

**Density and height** (entry 212). Inputs: a class `v`, 0 to 2 for density (0 low, 1 high, 2 no data) and 0 to 3 for height (0 short, 1 medium, 2 tall, 3 no data), or `M`; and trees of the same year on the same grid. Trees `M`: `M`. No trees: `N`. Trees and a class: the class. Trees and `v` = `M`: `N` with `blank` = `drop`, the class for no data with `blank` = `name`.

> **CHOICE, `blank`.** *Code*: `drop`. The land then leaves the layer as if it had no trees. We propose `name`. The same question for the overall change is [#475](https://github.com/fplaunchpad/core-stack-backend/issues/475).
>
> **CHOICE, a fraction is refused.** *Code*: Earth Engine takes the mean where images overlap, 0.5 for low and high, and no later step counts such a pixel. See fault 5.

**Overall change** (entry 213). Inputs on one grid: `loss` and `gain`, the codes of entries 110 and 111, 0 to 5 or `M`; `health`, -2 to 5 or `M`. 1 means trees in both periods, and 2 to 5 trees in one of them only. In this order, later lines replacing earlier ones:

1. the result is `N`;
2. `gain` = 1: 0;
3. `loss` from 2 to 5: -2;
4. `gain` from 2 to 5: 2;
5. `gain` = 1 and `health` one of -1, 1, 3, 4, 5: `health`;
6. `gain` = 1, `health` = `M` and `blank` = `name`: 5;
7. with `clash` = `open`, if the two maps contradict each other: `M`. They do when just one of them is 1, or when both are from 2 to 5;
8. if `loss` or `gain` is `M`: `M`.

> **Does the order matter?** Not for `loss` and `gain` made from the same years on the same grid: at most one of them is from 2 to 5, and if one is 1 both are. Then lines 2 to 5 never meet. It matters when the two are from different years ([#489](https://github.com/fplaunchpad/core-stack-backend/issues/489)), or at a tie when they are brought to 25 m one by one.
>
> **CHOICE, `clash`.** *Code*: `order`, lines 1 to 5. So "lost" and "stays" at once becomes degraded if the health says so, and lost if not. We propose `open`.
>
> **CHOICE, health against land cover.** `health` -2, 0 or 2 where the land cover has trees in both periods: 0. Health outside such land is not used at all.
>
> **CHOICE, `M`.** *Code*: a gap in `loss` or `gain` reads as "no such change".
>
> **CHOICE, which vote brings `loss` and `gain` to 25 m** is not part of this rule. See [#950](https://github.com/fplaunchpad/core-stack-backend/issues/950) and fault 4.

## 7. Refused, and what follows

**Refused**: the whole input, with no result, if a number is out of its range, the maps differ in size, a grid has no pixel or more than 1,000,000,000, or an argument is none of its words. Missing data is never a reason. A map without trees is an answer: size 2 everywhere.

**Hand-over to the areas** (`native/class_areas`), tried in [runs/fit.py](runs/fit.py):

| Entry | Its maps | From here |
|---|---|---|
| 208 | change of patches; overall change; trees in most years, fill 0; ring, fill 0 | sections 4, 6, 3, 4, all on one grid |
| 211 | context at the start and at the end, land cover at both, fill 0 | section 5. The most frequent land cover is not made here |
| 214 | density, height or overall change, fill -9,999 | section 6. `N` is the fill |

Three things get lost there. 208 fills a missing ring with 0, so `M` counts as "not in the ring". 211 fills a missing context at the end with 0, so a tree whose end is unknown counts as lost. 214 fills `M` as it does `N`. With `open`, the fills of 208 and 211 should go.

## 8. Examples

Worked out by [runs/examples.py](runs/examples.py). `?` is `M`. Pixels are 30 m by 30 m, 0.09 ha, `gaps` = `open` and `outside` = `none`, unless said.

1. *Three years*, `tree` and `class`: 6 13 8 gives 1, 1. 6 8 13: 1, 0. 8 10 6: 0, 0. 6 ? 13: 1, ?. 6 ? 8: ?, ?. ? ? 6: ?, ?.
2. *GLC*: 51 and 185 give 1; 184 and 120 give 0; 0, 250 and 15 give ?.
3. *25 m, votes that differ.* Rows 8 6 6, 13 8 13, 8 13 8, the third row and column with half weight. Quarters: crop 11, plantation 8, trees 6. `class`: 0. `tree`: 14 of 25, so 1.
4. *25 m, votes that agree.* 6 6 8, 13 13 10, 8 10 10: trees 8, plantation 8, class 10 has 5, class 8 has 4. `class`: a tie of 6 and 13, so 1. `tree`: 1.
5. *Limit.* Twelve pixels in a block of 4 by 3 are 1.08 ha: large, all in the ring. Without one corner 0.99 ha: small, ring 0.
6. *Equal.* 16 pixels of 6,250,000 cm² are 1 ha: large. One cm² less: small.
7. *Corner.* Two blocks of six that touch at a corner: large with `join` 8, small with 4.
8. *Seven by seven.* The two outer rows are ring, 40 pixels. The nine in the middle are not: they are 75 m or more from the edge.
9. *A hole* of one pixel in its middle: all 48 pixels are ring. The corner pixels of the inner 3 by 3 are at √(15² + 15²) = 21.2 m from it.
10. *A gap* there and not a hole: the 40 outer pixels are ring, the 8 around the gap are ?.
11. *At the border of the grid.* Seven rows of six trees, then a column without. `outside` = `open`: columns 5 and 6 are ring, columns 3 and 4 are 0 in the three middle rows, the rest is ?. With `none`: ring everywhere but in those six pixels.
12. *Small beside a gap.* Four trees, and ? at a corner of one: size ?, ring ?.
13. *Rows along a straight edge*: 5 of 10 m (centres at 5 to 45 m), 2 of 25 m, 2 of 30 m.
14. *Change*, period 2 being 0, 1, 2, ?: from 0: 0, 2, 6, ?. From 1: 3, 1, 7, ?. From 2: 4, 5, 8, ?. From ?: always ?.
15. *Circle* of 100 m, 30 m in degrees: 37 pixels at 0° and 13.5°, 41 at 28.6°, 43 at 35°.
16. *Trees among shrubs.* One tree, `n` = 37. 18 shrubs: 0. 19 shrubs: 1, and those 19 shrubs have 2. 18 shrubs and one ?: ?. 17 and one ?: 0, as 36 ≤ 37. 19 shrubs and 17 ?: 1.
17. *Plantation* with shrubs all around: 1.
18. *Three contexts*, `smallest` and `middle`: 1 1 0 gives 1, 1. 1 2 0: 0, 2. 1 ? 1: 1, 1. 1 ? 0: ?, ?.
19. *Density*, trees 1: 0, 1, 2 stay. No trees: `N`. Class ? on trees: `N` with `drop`, 2 with `name`. Trees ?: ?.
20. *Overall change*, `loss` `gain` `health`: 1 1 0 gives 0. 1 1 -1: -1. 1 1 5: 5. 1 1 -2: 0. 3 0 -1: -2. 0 4 1: 2. 0 0 1: `N`. ? ? 1: ?. 1 1 ?: 0 with `drop`, 5 with `name`.
21. *Contradictions*, `order` and `open`: 3 1 0 gives -2, ?. 3 1 -1: -1, ?. 2 2 0: 2, ?. 1 0 -1: `N`, ?.
22. *A map without trees*: size 2 and ring 0 everywhere, and change 8 from it to itself.

## 9. Points that are easy to leave open

1. `gaps` = `none` changes the input: every `M` in a map of trees becomes 0, and in a map of classes it becomes land that is neither tree nor shrub. The rest of the rule is the same. In part A, `M` stays.
2. The ring asks for less than `width`, the circle for at most `circle`.
3. The ring measures to the nearest point of the other pixel, the circle to its centre. A pixel that shares a corner is at √((w/2)² + (h/2)²) in the ring.
4. A place beyond the grid has the size of a pixel of row `r` too, and counts in `n`.
5. A small patch has ring 0 also beside a gap, once its size is known. Its size is known only if no neighbour is `M`.
6. The size asks for neighbours that are `M` by `join`: with 4 a corner does not count.
7. In section 5, line 2 comes after line 1 is done for the whole map. Being near a shrub with 2 gives nothing.
8. In section 6, `loss` = 1 alone has no effect in lines 1 to 5. Only `gain` = 1 says that trees stay.
