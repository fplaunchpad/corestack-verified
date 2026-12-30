# Whole chains from the images to the figure, part 2: the rule in words

For the four dearer chains of CoRE Stack at revision `800ff992`: the evapotranspiration half of 35, then 93, 57 in its local form with a gamma distribution, and 87. The cheaper ones are in [rule_9.md](rule_9.md). Draft of 30 December 2026.

This file adds few steps. Where a step has a section in rule 1 to 9, the section is named and holds as it stands there. A line with **CHOICE** is a decision that the team should confirm. *Code* marks what CoRE Stack does, with file and line.

## 0. What one question takes and gives

The order is from cheap to dear.

| Entry | One question takes | New here | The full figure? |
|---|---|---|---|
| 35, evapotranspiration | eight numbers of each Landsat image, the weather, the place, the stored trees | the mean over the images of a month, each with its own weather | yes, with the trees as an input, as in 34. With section 5 of rule 9, all of 35 |
| 93 | two bands and the quality of each image, the MODIS values, the table of centres | nothing but the joining | yes. The centres are a stored table |
| 87 | the label of the classifier, five heights and the row of their cell, the Sentinel-2 images | a slope against 30° without an angle | yes, with that label as an input. The slope was compared with Earth Engine, see section 4 |
| 57, local | the daily rain of each cell and the pixels of each cell | the mean of scores with a gamma distribution | yes **if** the bounds of rule 7 are proved. [GAMMA.md](../../../native/image_scores/GAMMA.md) says why that is hard |

## 1. Numbers

Section 1 of rule 9 holds: whole numbers, decimals (N, e) where it is said, `M`, exact fractions, no rounding between two steps, one rounding with a half up at the end, and one name for a refusal. Section 4 of this file has the one rounding between steps, which the code makes too.

## 2. A month of evapotranspiration from stored trees (35)

**Input.**

- Windows by rule 1, section 2. `zone` is 0.
- 0 to 400 *scenes*, in any order and two can have one time, each with a time from 0 to 10^13 and the eight numbers of rule 8, section 3.
- 0 to 5,000 weather images, each with a time in the same range, later than that of the one before. For each of the 17 quantities it has four *corners*, in the order of rule 8. A corner is a list of `side` · `side` numbers in billionths, from -10^18 to 10^18 or `M`. `side` is from 1 to 4.
- The *place*, `right` and `up`, as in rule 9, section 6.
- One forest: 1 to 1,000 trees as in rule 8, section 3, as nodes or as text.
- `short` and the scale.

**Rule.**

1. For each scene, take the weather images with a time t with T₀ - 12 h ≤ t < T₀ + 12 h, where T₀ is the time of the scene. A weather image can serve several scenes.
2. For each quantity, each of these images has a number at a corner: the mean of those of its `side` · `side` numbers that are there, and `M` when none is. The number of the corner is the mean over those of these images that have one, and `M` when none has. With `side` = 1 this is step 2 of rule 8. The cells of an image come first, as in Earth Engine (rule 8, section 3, *Missing cells of GLDAS*). With two images, one with 0 and 30 at two cells and the other with 0 and `M`, the corner is (15 + 0) / 2 = 7.5. The mean over the images for each cell first would give (0 + 30) / 2 = 15. The order has no effect when each cell has a number in all of these images or in none, as in GLDAS where we looked.
3. Steps 3 to 6 of rule 8, section 3, with the weights of rule 9, section 6, give the value of the scene: the mean m of its trees, in the unit of a millionth, as an exact fraction and **before** the scale. It is `M` when one of the eight numbers is `M`, when step 1 finds no image, or when a quantity is missing.
4. For each window: no scene, `M`, reason 1. None with a value, `M`, reason 2. Else the mean of the values of its scenes, with the scale, reason 0.

**Answer.** For each window the figure, the reason, the number of scenes and that of those with a value.

**Refused**, in this order: *Window*. *Size*: scenes, weather images or `side`. *Scene*. *Time*. *Weather*. *Place*. *Tree*, also no tree or more than 1,000. *Scale*. The number of windows belongs to *Size*. A `side` that does not fit the number of numbers makes no question.

The model gives tenths of a mm per day, so `a` = 1 and `b` = 10^4 give thousandths. *Code* puts the factor 0.1 after the filling of gaps (`aet.py:72`), which changes nothing in exact numbers.

*Code.* `et_downscale/aet.py:207-242` for the month, `:162-204` for one scene. Windows `months`, 14 from June. The forest is an argument there (`classifier`), so which zone it belongs to is no step of this entry. For the numbers of the code `side` is 4, as the four corners are means of 16 cells of GLDAS each ([#1034](https://github.com/fplaunchpad/core-stack-backend/issues/1034)). Leaving out those of the 16 without a number was run for rule 11, section 4: Earth Engine leaves them out, and weighs the groups of 2 by 2 a little differently (`code` there). We recommend `side` = 1.

> **CHOICE, each scene counts once.** A mean over the scenes stands for a month only as well as the scenes are spread over it. *Code*: the same, with Landsat 8 alone (`:51`), which passes every 16 days. So a month has one or two days with scenes, and more where two paths overlap. Neighbouring rows of one path overlap as well, by what is known of Landsat and not measured here. There one pass gives two scenes a few seconds apart. The code picks scenes by place and date alone, so that day counts twice. Clouds are not taken out ([#51](https://github.com/fplaunchpad/core-stack-backend/issues/51)), so a cloudy scene counts as much as a clear one. In the other half of 35, the NDVI, they are. Here the caller gives `M` for a cloudy pixel. The month then stands on its clear days, which are fewer in the monsoon.
>
> **CHOICE, one place for all scenes.** *Code*: the weather is put on the grid of each scene (`:174`, `:191`), so the place can differ a little when scenes lie in two zones of UTM (read, not run).

The period of the code, 14 months, has about 3,400 weather images of 3 hours. The numbers of GLDAS are fractions of 32 bits, and the caller rounds them to billionths. For the humidity near 0.012 this is about the distance between two such fractions. For the rain, near 10^-5 kg per m² and second, such fractions lie about 1,000 times closer, so there the rounding is the coarser one; a billionth is about 0.0001 mm in a day. A number within half a billionth of a limit of a tree can go the other way.

## 3. The kind of crop from the images (93)

**Input.**

- The dates A, B, S, L and `end` of rule 6, section 3.
- Sensors and images of rule 9, section 2, with `below` and `zero`.
- MODIS images as in rule 6, section 3, with `before`, `after`, `quality`, `fit to`, and its `least`, here called `pairs`.
- `mark`, from 0 to 10, `reach` and `single`: the arguments of rule 2 for `line`.
- The centres, each with a class and a number for each date: whole, a decimal, or `M`, in the unit of the index itself, so 1/2 is (1, 1). N is from -10^16 to 10^16 and e from 0 to 149, or it is *Value*. `leave` and `least` as in rule 4, section 5.
- A scale `a`, `b` for the series, and `c`, `d` for the distances.

**Rule.** Nothing is rounded before step 5.

1. The value of an image is its index by rule 9, section 2. It stands in the place of (p - q) / (p + q) in rule 6, section 3, step 2. Steps 1 to 5 there give each date a value, a way and a mark, as exact fractions.
2. A value with a mark below `mark` becomes missing. A date without a value has the mark `M`, and is missing whatever `mark` is. (Rule 2 asks for a number as mark there; here none is needed.)
3. The series is filled by rule 2, section 2, `line`.
4. The nearest centre is that of rule 4, section 5, with the exact series and the exact centres. The limits on the size of the numbers there do not hold here, but those of the input above.
5. The two distances are given as nearest(D · c / d), and the series as nearest(v · a / b). They are for the reader; the class does not depend on them.

**Answer.** The class, the reason (0, or 1 and 2 of rule 4), the place of the centre in the list, its D, the next class and its D, and the number of dates in use. Without a class all are `M` but the reason and the last. For each date: the value after step 3, the way and mark of rule 6, from step 1, and the way or reason of rule 2.

**Refused**, in this order: *Dates*. *Size*: more than 400 dates, 10,000 MODIS images, 1,000 centres or 256 in `leave`, and then those of rule 9, section 2. *Sensor*. *Time*, *Quality* and *Value* of the images. *Time* of MODIS. *Value*: of MODIS, or in a centre. *Quality*: of MODIS, or `fit to`. *Class*. *Mark*. *Reach*. *Least*: `pairs` or `least`. *Scale*: `a`, `b`, `c` or `d`. A centre with another number of numbers than there are dates makes no question. When *Dates* is refused, the number of dates is not known, and the answer is *Dates*.

**The arguments of the code.** `cropping_frequency.py`. A = 1 July, B = 30 June, S = L = 16, `cut` (`:243`, `:228`), so 23 dates, the last with a window that is cut to 12 or 13 days. The sensors of 227 in rule 9. ±8 days, `median` (`:263-273`), `fit to` 3, `pairs` 2. `mark` 3 (`:374`), `reach` 120, `copy` (`:397-481`). `leave` 12 (`:587`), and the least square distance over all dates (`:543`, `:570-580`), so `least` 23.

*The value of MODIS* is that of the cell in which the centre of the pixel lies (rule 6). The caller gives it, as Earth Engine takes it. *The centres* are properties of a table of the project. We do not know how many digits they have, so they are taken as they are stored.

> **CHOICE, a gap at the end** and all other CHOICEs of rule 2, 4 and 6 hold here. The one with the largest effect is `fit to` with `pairs`: *code* 3 and 2.

*Rounding the series to millionths* changed no class in 60 made-up years with 37 centres ([rounding.py](runs/9/rounding.py)). Example 26 shows that it can.

## 4. A slope against a limit, and crops and trees corrected (87)

**Input.** Five heights: those of the cell itself and of its neighbours west, east, south and north, whole metres from -1,000 to 10,000 or `M`. `per`, cells in a degree, from 1 to 10^6. `edge`, the latitude of the north edge of the grid, a whole number of degrees from -59 to 60. `row`, the row of the cell in the grid, counted from 0 at the north edge. The cell has to end at 60° south or north of it, so `row` is below (`edge` + 60) · `per`. `degree`, the length of a degree of a great circle in mm, from 1 to 112,000,000. The limit as t = `top` / `under`, both from 1 to 10^9: the square of the tangent. For 30° it is 1/3.

**Rule.**

1. The latitude of the centre of the cell is φ = `edge` - (2 · `row` + 1) / (2 · `per`) degrees, exactly.
2. If one of the five is `M`, `steep` is `M`. The reason stands beside `steep`: 0 with an answer, 1 for a missing height, 5 when the slope is not decided. The height of the cell itself has no other effect.
3. s = 2 · `degree` / (1,000 · `per`) is the distance in m from the south to the north neighbour. From west to east it is s · cos φ. Let x = east - west, y = north - south, and c = cos² φ.
4. `steep` is 1 when x² + y² · c ≥ t · s² · c, and else 0. This says (x / (s cos φ))² + (y / s)² ≥ t, so the slope is at least the limit.

**How it is decided.** No angle is worked out. c = (1 + cos 2φ) / 2, and φ is a fraction of a degree. In this range c is a fraction only for φ = 0, ±30°, ±45° and ±60° (Niven), and the centre of a cell is never there: 2φ would be an even number of degrees, and so (2 · `row` + 1) / `per` as well, which makes 2 · `row` + 1 even. So both sides are equal only when x = 0 and y² = t · s², which fractions decide. In all other cases bounds of the cosine that are close enough decide. Let K = t · s² - y². When K > 0 and x is not 0, `steep` is 1 exactly when c ≤ x² / K. A program with bounds of a fixed width may answer "not decided", but **only when x² / K lies within 10^-30 of c**. Its answer is then `M` with reason 5 for the slope. For the label see below. No question from real heights is known that comes so close. So the test needs whole numbers and bounds of one cosine for each row of cells.

**Refused:** *Height*, *Grid* (`per` or `degree`), *Latitude* (`edge` or `row`), *Limit*, in this order.

**The label.** It is `label from images` of rule 4, section 8b, with the arguments of 87 in section 6 there. Of its given figures, the slope is replaced by `steep`, and the first step asks whether it is 1:

| Step | From | Question | To |
|---|---|---|---|
| 1 | 5 | `steep` = 1 | 6 |
| 2 | 5 | `green` < 150,000 | 7 |
| 3 | 6 | `green` < 300,000 | 7 |

`start` is the label of the classifier, 5 crop or 6 trees. With a missing `steep` or `green` the label stays, as `stay` says. When the slope is not decided, the steps are followed twice, with `steep` = 1 and with 0. If both come to the same label, or both to `M`, that is the answer, and else it is `M`. The label has a reason of its own: 5 in this last case, and 0 in all others, also when it is `M` because `start` is. What else is said of the steps, as `last` and the state and distance of each, is given where both ways agree and is `M` where they differ. This is not so for a missing height: there step 1 is not asked and the label stays, so that a start of 5 without `green` gives 5, and with a slope that is not decided it gives `M`, as it can be 5 or 6. So a `start` of 5 with `green` below 150,000 gives 7 either way, and every other `start` has its label. So one question takes the start, the five heights, the row with its grid, the limit and the scenes. The three steps are fixed and no input, and the figure `usual` is left out. `green` is that of the year from 1 July to 30 June without that last day, as in rule 4, section 6.

**Refused** when the label is asked, in this order: *Height*, *Grid*, *Latitude*, *Limit*, and then what rule 4, section 8b refuses of the rest, in its order: *Label*, *Year*, *Zone*, *Size*, *Time*, *Value*.

*Code.* `computing/lulc/utils/cropland.py:238-242` for the slope of `CGIAR/SRTM90_V4`, `:409-414` for 30°, `:417-424` for the order of the two limits of greenness, `:250-283` and `:291-324` for each of them with the largest NDVI. `per` is 1,200 and `degree` 111,195,052. The grid of the model begins at 60° north and has its edges at whole degrees, so `edge` is 60 and `row` is the row in the model. A tile of it has the `edge` and the rows of its own.

**How Earth Engine works out the slope**, found with [slope_9a.py](runs/9/slope_9a.py) to [slope_9d.py](runs/9/slope_9d.py), 30 December 2026. The answers are in [slope.json](runs/9/slope.json).

1. *The formula* is that of step 4 above: the four neighbours, each with the same weight, on the grid of the model in degrees. The formula of Horn, with eight neighbours, is up to 8.6° off.
2. *The length of a cell* is that on a sphere of 6,371,007.181 m, the sphere with the surface of the earth. From west to east it is shorter by the cosine of the latitude of the centre. At 974 cells between 33° south and 60° north, and at 281 within 0.05° of the limit, of which a few may be among the first, the largest difference is 1.2 · 10^-9 degrees. With a sphere of 6,378,137 m it is 0.03°, and 94 of the 1,255 cells change sides.
3. *A missing height.* Without one of the four neighbours there is no slope: 33 of 33 cells at the coast and at the north edge of the model. With only a corner missing there is one: 4 of 4. A made-up hole between four heights has none.
4. *The grid of the output does not matter.* The code asks for 10 m and names no grid for the slope. At 3,844 output pixels of 10 and 30 m the slope is that of the cell of the model in which the pixel lies. The caller gives the five heights of this cell, and its row.
5. *The test.* The rule decides all 1,255 cells as Earth Engine does. The step of the code, with a made-up label, agrees at 1,922 pixels of 10 m.

**One difference is left.** Earth Engine holds the slope in 32 bits before it compares. A slope below 30° by less than 2^-20 of a degree, a millionth, becomes 30 and counts as steep. This was seen with made-up heights (example 21). It is rare: for all rows from 6° to 38° north and the 7.6 million pairs of steps next to the limit, 23 lie so close. The rule takes the exact slope.

*Where it comes from.* The slope from four neighbours is the common one. That Earth Engine uses this radius is found from its answers, and not from a document.

**So this entry can be complete**: the label of the classifier is an input by the catalogue, and all else is worked out from stored numbers. The caller finds the cell of the height model in which the pixel lies, and its row.

> **CHOICE, 30°.** *Code*: 30, with a comment that says 20 (question 2 of [#919](https://github.com/fplaunchpad/core-stack-backend/issues/919)). For 20° the limit is no fraction: tan² 20° is about 132,474 / 1,000,000.
>
> **CHOICE, 32 bits.** *Code*: rounds the slope first. Here exact. We recommend exact.

## 5. The mean of the scores of the cells, with a gamma distribution (57)

**Input.** That of rule 7, section 2, with `gamma` and without `flat` and `spread`, for 1 to 1,000 cells. `fine`, from 1 to 1,000. `short`. The scale, with `a` ≤ 1,000 · `b`.

**Rule.**

1. The score of a cell is the answer of rule 7, section 2, to the question with this cell only, the weight 1, `gamma` and the scale `fine` / 1. It is a whole number t and stands for t / `fine`. A cell with another reason than 0 has no score.
2. K is the sum of the weights of the cells with a score.
3. The first that holds:
   - some cell has reason 5, the bounds do not decide: `M`, reason 3;
   - K = 0: `M`, reason 1;
   - `short` = `none` and some cell has no score: `M`, reason 2;
   - else nearest(S · `a` / (`fine` · K · `b`)), reason 0, where S is the sum of weight · t.

**Answer.** The mean, the reason, K, and t and the reason for each cell. **Refused:** as in rule 7, section 2, in that order. `fine` is part of *Scale*, which is last.

**Why the cells are rounded.** Here the code does it: each cell is stored in hundredths (`rainfall.py:217`, `store.py:87-92`), and the area gets the mean of these (`mws.py:213-221`). So `fine` = 100 is the code's, and after it all is exact. A half goes to the even number there, and up here. In no cell that we ran did this matter: in 400 made-up areas with 1 to 4 cells the hundredths of every cell were the same, and so was the mean ([check_code.py](runs/9/check_code.py)).

**The arguments of the code.** `gamma`, `least` 3, `fine` 100, `leave`. The weights are the pixels of the area in each cell. The windows are the four weeks from each of the weeks 19 to 40, and the past is each year from 1981 to the one before (`rainfall.py:134-136`, `:183-187`, `:206-217`). A cell that is not land in CHIRPS has no score (`:200`, `:221`), so give `M` for its rain. The mean is not rounded there, but the hundredths are divided by 100 in 32 bits before it (`mws.py:622`), which moves it by less than a millionth. The layer shows the score only for windows that begin in or after the week in which the monsoon came to the area (`:472-476`, `:507`). That choice of windows is not in this rule. A total over floating point of 32 bits is taken here as whole thousandths of a mm.

*If the narrowness of the bounds is not proved*, as GAMMA.md expects, a cell needs a further reason, "the certificate did not close", and this answer has reason 3 for it as well. The entry then stays in part, as nobody can say how often it comes.

> **CHOICE, `fine`.** *Code*: 100. We recommend 1,000: see example 27.
>
> **CHOICE, `short`.** *Code*: `leave`. We recommend it with K beside the answer.

## 6. Examples

Checked with those of rule 9 by [examples.py](runs/9/examples.py). By hand, but for the scores of section 5.

**Trees (section 2).** Two trees. The first asks "feature 2, NDVI, at most 0.5?" and has the leaves 1,000,000 and 2,250,000. The second is one leaf of 1,200,000. All weather numbers are 1. B5 and B4 are 3 and 1 in scene s, so 0.5, and 4 and 1 in scene t, so 0.6. Window from day 0 to 31, `leave`. Answer: figure, reason, scenes, with a value.

| | Input | Answer |
|---|---|---|
| 14 | s and t, `b` = 10^6 | the means are 1.1 and 1.725, and 1.4125 gives **1**, 0, 2, 2. Rounded for each scene first: 1 and 2, and 1.5 gives 2. With `b` = 100: 14125 |
| 15 | B7 of t is `M`. Or t a day later, without weather | 1, 0, 2, 1 for both |
| | weather at 6 h, s at 18 h, t one millisecond later, `b` = 100 | 11000, 0, 2, 1. The weather is exactly 12 h before s, and more before t |
| | no weather. No scene | `M`, 2, 1, 0. `M`, 1, 0, 0 |
| 16 | one tree: feature 9 at most 1.6? 1,000,000 or 2,000,000. Place 1/4, 1/2. Corners 1, 3, 1, 3 | 1.5: 1, 0, 1, 1 |
| | upper left `M` | (3/8 + 3/8 + 3/8) / (5/8) = 1.8: 2, 0, 1, 1. With `none`: `M`, 2, 1, 0 |
| | `side` 2, lower left 1, 1, 1, 9, the others all 3, 1, 3 | the corner is 3, the quantity 2.25: 2, 0, 1, 1. With `M` for the 9 the corner is 1: 1, 0, 1, 1 |

**Kind of crop (section 3).** A = 0, B = 32, S = L = 16, `whole`, so three dates. Images (3, 1) on day 0 and (2, 2) on day 32. MODIS 6000, 4500, 3000 on days 0, 16, 32 with the qualities 0, 0, 1. `worst`, `fit to` 3, `pairs` 2, `mark` 3, `reach` 120, `copy`, `least` 3. Centre 1 is class 8: 1/2, 1/4, 1/8. Centre 2 is class 9: 1/2, 3/8, 0. The scales are 10^6 / 1. Answer: class, reason, place, D, next class, its D, dates.

| | Change | Answer |
|---|---|---|
| 22 | none | the line gives 1/4 on day 16. Series 1/2, 1/4, 0 with ways 0, 1, 0. Both D are 1/64: **8**, 0, 1, 15625, 9, 15625, 3. The first in the list wins |
| | the centres in the other order | 9, 0, 1, 15625, 8, 15625, 3 |
| | centre 2 is 1/2, 5/16, 0 | 9, 0, 2, 3906, 8, 15625, 3 |
| 23 | day 16: MODIS 3000, quality 1 | 0 with mark 5 stays. 8, 0, 1, 78125, 9, 140625, 3 |
| | the same with quality 2 | mark 2 is dropped, and rule 2 gives 1/4 from both sides. The class is that of 22 |
| | and `reach` 10 | `M` on day 16: `M`, 1, and 2 dates in use |
| 24 | day 16 without a MODIS value. Or `pairs` 3 | way 2, or 3, and 1/4 from both sides |
| | only the first image | one pair, no line. 1/2 is copied to both dates, way 2 of rule 2. With `none`: `M`, 1, 1 date in use |
| 25 | centre 1 has `M` on day 16. Or its class is 12, which is left out | 9, 0, 2, 15625, `M`, `M`, 3 |
| | no centre | `M`, 2, 3 dates in use |
| 26 | one date, image (2, 1), so 1/3. Centres of about 0.3333330, class 8, and 0.3333336, class 9 | **9**. 1/3 is 0.00000033 from the first and 0.00000027 from the second. As 333,333 millionths it would be 8 |

In 26 the centres are the decimals with e = 40 next to 3,333,330 and 3,333,336 ten-millionths.

**Slope (section 4)**, `per` 1,200, `degree` 111,195,052, limit 1/3, the own height 0. s is 185.325 m, and s / √3 = 106.998.

The own height is 0, `edge` 60 unless another is named.

| | Input: west, east, south, north, `row` | Answer |
|---|---|---|
| 20 | row 72,000, at 1/2,400° south: 0, 106, 0, 0. 0, 107, 0, 0. 0, -107, 0, 0 | 0. 1. 1 |
| | row 0, at 1/2,400° south of 60°: 0, 53, 0, 0. 0, 54, 0, 0. 0, 0, 106, 0. 0, 0, 107, 0 | 0. 1. 0. 1. The cells are half as wide there |
| | `per` 1, `degree` 2,500, limit 1/1, so s = 5, `edge` 1, row 0, at 0.5° north: 0, 3, 0, 4. 0, 3, 0, 3. 0, 0, 0, 5. 0, 0, 0, 4 | 1: 9 + 16 c ≥ 25 c, as c is below 1. 0: 9 is less than 16 c. 1: on the limit, for each c. 0 |
| | 0, 200, `M`, 0. Or 0, 200, 0, 0 with the own height `M` | `M` with reason 1 for both |
| 21 | 0, 103, 0, 22, row 59,552, at 10.3729166...° | the slope is 29.99999997°: **0**. In 32 bits it is 30, and Earth Engine gives 1. With start 5 and `green` 200,000 the label is 5, and with the rounded slope 7 |
| | start 5: `steep` `M`, `green` 149,999. `steep` 1, `green` `M`. Start `M` | 7, by step 2. 6, by step 1. `M` |

**Scores (section 5).** Two cells with the weights 1 and 1. The past years have 10, 20 and 30 in both, `least` 3, `fine` 100, `a` = 100.

| | Input | Answer |
|---|---|---|
| 27 | now 20 and 30 | the cells are 0.14 and 1.15, and 0.645 gives 65, 0, K = 2. With the weights 3 and 1: 0.3925, so 39 |
| | now 5 and 28 | -2.46 and 0.97 give -0.745, and a half goes up: **-74**. With `fine` 1,000: -2.459 and 0.967 give -0.746, so **-75** |
| 28 | now 20 and `M` | 14, 0, K = 1. With `none`: `M`, 2, K = 1 |
| | cell 1 with a past year `M`, or with 0, 20, 30, or with 10, 10, 10; now 20 and 30 | 115, 0, K = 1 in all three |
| | now `M` and `M` | `M`, 1, 0 |

**Refusals with two faults.** A split that names one node twice, and `a` = 0: *Tree*. A height of -1,001 with `edge` 61: *Height*. `edge` 61 with `per` 0: *Grid*. `edge` 61 with `under` 0: *Latitude*. `mark` 11 and `reach` 401: *Mark*. `fine` 1,001: *Scale*.

## 7. What a reader of the figures has to look at

- **35: the number of scenes.** A month with one scene has the evapotranspiration of one day. Give the number of scenes that have a value at the pixel: the other number also counts those that miss it. Two scenes of one pass are one day, so look at their times too.
- **93: how much of the series was seen.** The ways tell it. A year with six values of its own and 17 filled ones gets a class like any other. Show D of the answer beside D of the next: two that are close are a guess between two crops.
- **87: `stay`.** A pixel without a clear image is not checked for greenness, and keeps the label of the classifier.
- **87: the size of a cell.** The heights are 90 m apart. A terrace of 10 m or a bund is not in them, and a steep field between two gentle ones is not seen.
- **57: the mean of scores is no score.** An area with -2 and 0 gets -1, though half of it is in severe drought and the other half is not in drought. Rule 7, section 2, has the score of the area's own rain.
- **57: K.** With `leave` the score of one cell can stand for an area of ten.
