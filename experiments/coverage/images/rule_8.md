# A filled raster, a stored forest and the SPEI: the rule in words

For 3 of the 4 calculations of CoRE Stack that [boundary.md](boundary.md) leaves outside, at revision `800ff992`: 6, the gaps of an evapotranspiration raster, 34, evapotranspiration from a stored forest of trees, and 165, the drought index SPEI. Section 4 says why 86 has no rule. Draft of 30 December 2026. This file is complete by itself.

A line with **CHOICE** is a decision that the team should confirm. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does, with file and line. [faults_8.md](faults_8.md) has the runs, the versions of the libraries and the sources behind the facts, and is not needed to follow the rule.

## 0. What one question takes and gives

| Entry | One question takes | It gives | The full figure of the catalogue? |
|---|---|---|---|
| 6 | the raster as it was downloaded | every cell of the filled raster, with a mark | yes, with five differences that section 2 names |
| 34 | one pixel of one Landsat image, the weather of the four cells around it, the zones that the area touches, and the stored trees | the evapotranspiration of the pixel on that day | in part. The trees count as an input, see below, and the project's function gives the same at 18 pixels. The text of the trees is read here. But the caller finds the zones that the area touches, the place of the pixel and the four centres around it, and for the numbers of the code the means of 16 cells of GLDAS, see section 3 |
| 86 | - | - | no. The trees are made in the run. In part at most, and section 4 advises against it |
| 165 | the monthly rain less demand of one pixel | all its values of SPEI-1, SPEI-3 and SPEI-12 | yes. It agrees with R in 29,515 values |

**Do trees count as an input?** For 34 yes. They are a table that was stored before the run, the entry names them among its inputs, and no line of the project makes them. To walk through the trees and to take the mean is all that the entry does with them. But a proof then says that the trees were read rightly, and nothing on whether they are right. For 86 no. The training is a step of the entry itself (`cropland.py:225-232`), and its input is the training table.

## 1. Numbers

- Every input is a whole number or `M`. Sums, products and quotients are exact fractions. An answer is rounded once, when it is given out.
- **Nearest**(v) is the largest whole number that is at most v + 1/2, so a half goes up.
- **Missing** is written `M`. It is a sign and no number.
- **Scale.** `a` and `b` are whole numbers from 1 to 10^9, unless a section says less. They turn the unit of the input into that of the answer.
- ln is the natural logarithm, √ the root that is not below 0, and π the number of the circle.

**Refusals.** A question that is refused gets one name and nothing else, the first that holds in the order of its section. A range holds for all of the input, also for a part that has no effect on the answer. Lists that should have one length and have not, or a word that is no choice of an argument, make no question.

## 2. The gaps of a raster (6)

**Input.** A raster of W columns and H rows, each from 1 to 4,000. Column 0 is on the left and row 0 at the top. Each cell has a whole number from -10^15 to 10^15 or `M`. `low`, in the same range. `reach`: a whole number of cells from 1 to 10,000, or `size`, which is the larger of W and H. `tie`: `mean`, `column` or `row`. The scale.

**Rule.**

1. A cell is *valid* when it has a number and this is at least `low`. All others are *gaps*.
2. For a gap in column i and row j, each valid cell in column x and row y lies in one of four *quarters*, by its place:

   | Quarter | Column | Row |
   |---|---|---|
   | upper left | x ≤ i | y ≤ j |
   | lower left | x ≤ i | y > j |
   | upper right | x > i | y ≤ j |
   | lower right | x > i | y > j |

   So the own column counts as left, and the own row as upper. Its squared distance is n = (x - i)² + (y - j)², which is at least 1.
3. In each quarter take the smallest n. The quarter is *empty* when it has no valid cell, or when n > `reach`². Else its value v is that of the cell with this n. When several cells of the quarter share it, v is the mean of their values for `mean`, the value of the one with the smallest |x - i| for `column`, and of the one with the smallest |y - j| for `row`. No two of them have the same |x - i|.
4. The value of the gap is (Σ v / √n) / (Σ 1 / √n) over the quarters that are not empty. If all four are empty it is `M`.

Only valid cells are used, and never a gap that was filled.

**Answer.** For each cell nearest(value · a / b), or `M`, and a mark: 0 valid, 1 filled, 2 a gap with four empty quarters. A raster without a valid cell is no error: all its marks are 2.

*Decided without a root.* The answer k of a gap is the largest whole number with Σ c / √n ≥ 0, where c = 2av - (2k - 1)b. As 1 / √n = √n / n, this is the sign of a sum of at most four terms e√n, where e = c / n, times one common whole number that makes them all whole. For two terms p√m + q√n it is the sign of s(p)p²m + s(q)q²n, where s is the sign, -1, 0 or 1. For four, compare the first two with the last two in the same way. If both sides have the same sign, compare their squares, which are of the form P + Q√K and R + S√L, and once more. So every case is decided, also one of equality, and no answer is left open. With inputs near the largest the whole numbers had up to 202 digits, and with values up to 9,000 on small rasters 48.

**Refused**, in this order: *Size*. *Reach*. *Low*. *Value*. *Scale*.

*Code.* `computing/hydrology_gpu/et_download.py`.
- Input: band `Evap_tavg` of FLDAS as downloaded (`:344-363`), in kg per m² and second by the maker's description, which we did not look up again. The number is not scaled. It is read and made 32 bits (`:527`, `:538`). No line here changes the unit.
- A gap is a number that is not finite, the mark -9999, or any number below 0 (`:472-477`). So `low` is 0, and 0 itself is valid.
- `reach` is `size` (`:528-532`). The task that downloads passes no other (`computing/mws/et_download.py:67-75`). No smoothing (`:678`). The raster is then handed to `rasterio.fill.fillnodata` (`:499-504`), which calls `GDALFillNodata`. The project fixes GDAL 3.6.4 and leaves rasterio open (`installation/environment.yml`). The rule above is from the source of GDAL 3.6.4, `alg/rasterfill.cpp:788-874`. We ran rasterio 1.5.2 with GDAL 3.12.2. Its lines for this step differ only by a choice that is not used here.
- Without a gap the raster is given back as it is (`:489-490`). Without a valid cell there is an error (`:493-494`), and the day is marked as failed (`:598-601`).

*Five differences to the code.*
1. *Ties.* GDAL compares n with the square of the root of n, both in 64 bits. The root is rounded, so for some n the later cell wins and for others the first one. It looks from the own column outwards. So for n = 1, 4, 9 or 13 it takes `column`, and for 5, 10, 20 or 40,... `row`. Up to 300 cells 21,628 numbers n can be shared by two cells of a quarter, and for 5,230 the row wins.
2. *The last column.* For a gap in the last column of a raster with more than one column, GDAL also reads the own column as right. So the nearest valid cell above in the own column is one more value, and so is that below, with their own weights. This holds also when they are not the nearest of a quarter, and when they are, they count twice. The rule has no such values. Example: 9 in the upper right, 6 in the lower left, `M` elsewhere in 3 rows and 2 columns. The gap in the lower right is 6 by the rule, and 7 with GDAL 3.12.2.
3. *Out of reach.* The code gives 0 where the rule has `M`.
4. *32 bits.* The code rounds to 32 bits, about 7 digits, and not to a scale.
5. *Whole numbers.* The code reads fractions of 32 bits, and the rule whole numbers. So the caller chooses a unit, rounds, and gives `M` for NaN, for an infinite number and for the mark. A number just below 0 that is rounded to 0 becomes valid, so the unit has to be fine enough, or such a cell is given as `M`.

In 900 made-up rasters all 20,885 gaps without a tie, outside the last column, agree. So do 2,856 with a tie, by the choice above, and 2,992 of the last column when the own column counts twice.

*Where it comes from.* The manual of GDAL calls it a conic search in four directions with weights by the inverse distance. The quarters and what lies on their edges are only in its source.

> **CHOICE, `low`.** *Code*: 0. A small ET below 0 is dew and a measured number ([#158](https://github.com/fplaunchpad/core-stack-backend/issues/158)). It should be kept, or be set to 0, and not be taken from the neighbours. We recommend `low` = -10^15 with the mark -9999 given as `M`.
>
> **CHOICE, `reach`.** *Code*: `size`. For India this is over 3,000 km for the monthly raster, so a cell in the sea gets a number from the coast. We recommend the size of the largest lake that is to be filled, for example 10 cells, and `M` beyond.
>
> **CHOICE, `tie`.** *Code*: neither, see above. We recommend `mean`, which does not prefer a direction.
>
> **CHOICE, a gap without a value.** *Code*: 0, see [fault 1](faults_8.md). A 0 reads as "no evapotranspiration". We recommend `M`.

## 3. Evapotranspiration from stored trees (34)

**Input.**

- *The pixel*: eight stored numbers of one image of Landsat 8, B1 to B7 and T, each from 0 to 65,535 or `M`, and the time of the image. T is the band of the surface temperature.
- *The weather*: 0 to 100 images, each with a time, later than that of the one before, and for each of 17 quantities the number of four cells, in billionths of the unit of the source, from -10^18 to 10^18 or `M`. The cells are in the order lower left, lower right, upper left, upper right. All times are milliseconds from 1 January 1970, from -10^14 to 10^14.
- *The place*: x1 < x2 are the columns and y1 < y2 the rows of the four centres, and (x, y) is the pixel, with x1 ≤ x ≤ x2 and y1 ≤ y ≤ y2. All are from -10^12 to 10^12, in any one unit, such as billionths of a degree. x grows to the right and y upwards.
- *The zones* that the area touches, 0 to 20 different numbers from 1 to 100, in the order in which they are stored.
- *The forests*: 0 to 20, each with the number of its zone, all different, and 1 to 1,000 trees. A tree is a list of 1 to 100,000 nodes, numbered from 0. A *leaf* has one number, from -10^9 to 10^9, in millionths of what the model gives, so up to 100 mm per day. Most leaves in a wrong unit are refused. One below 0 is allowed, as a stored forest has one, see below. A *split* has the number of a feature, 0 to 25, a limit in billionths from -10^18 to 10^18, and the numbers of two nodes, both larger than its own. Every node but node 0 is named by exactly one split, and once. So a node that is named twice, or that nobody names, is refused: such a table was damaged on its way, and would still give a number.
- `short`: `none` or `leave`. The scale.

**Rule.**

1. *The model.* It is the forest of the first zone of the list.
2. *The weather of the day.* Take the images with a time t with T₀ - 12 h ≤ t < T₀ + 12 h, where T₀ is the time of the pixel. For each quantity and each cell, the number is the mean over those of these images that have it, and missing if none has.
3. *At the pixel.* The weights of the four cells are (x2 - x)(y2 - y), (x - x1)(y2 - y), (x2 - x)(y - y1) and (x - x1)(y - y1). The quantity is Σ weight · number / Σ weight over the cells whose weight is not 0. When one of these has no number, the quantity is missing with `none`. With `leave` this cell is left out of both sums, and the quantity is missing only when none is left.
4. *The features*, with u : v for (u - v) / (u + v), and 0 when u + v = 0:

   | | | | |
   |---|---|---|---|
   | 0 | (2·B5 + 1 - √((2·B5 + 1)² - 8(B5 - B4))) / 2 | 5 | B6 : B5 |
   | 1 | B5 : B6 | 6 | B5 : B7 |
   | 2 | B5 : B4 | 7 | (0.356·B1 + 0.130·B2 + 0.373·B3 + 0.085·B4 + 0.072·B5 - 0.018) / 1.016 |
   | 3 | B3 : B5 | 8 | 0.00341802 · T + 149 |
   | 4 | 1.5 (B5 - B4) / (B5 + B4 + 0.5) | 9 to 25 | the 17 quantities, in units |

5. *One tree.* Begin at node 0. At a split go to its first node when the feature is at most the limit, and else to its second. The leaf where this ends gives the number of the tree.
6. *The forest.* The answer is nearest(m · a / b), where m is the mean of the numbers of all trees of the model. The model gives tenths of a mm per day. So with `a` = 1 and `b` = 10^4 the answer is in thousandths of a mm per day.

*The root* is only in feature 0. The number below it is (2·B5 - 1)² + 8·B4, so it is never below 0. With s = 2·B5 + 1 - 2·limit, the feature is at most the limit exactly when s ≤ 0 or s² ≤ (2·B5 - 1)² + 8·B4. All else is a fraction.

**Answer.** The number or `M`, a reason, and the number of the zone. Reasons, the first that holds:

| | |
|---|---|
| 1 | the area touches no zone. The zone is `M` too |
| 2 | there is no forest for the first zone |
| 3 | one of the eight numbers of the pixel is `M` |
| 4 | no weather image is in the 24 hours |
| 5 | one of the 17 quantities is missing, also when an image of the 24 hours has no number at all |
| 0 | there is a number |

A missing feature gives no answer also when no tree asks for it.

**Refused**, in this order: *Size*: weather images, zones or forests. *Scene*. *Time*. *Weather*. *Place*. *Zone*: a zone of the list or of a forest that is not from 1 to 100, or one that is named twice in its list. *Tree*: also a wrong number of trees or of nodes. *Scale*.

**The trees as text.** A question can give each tree as the text that is stored, in place of its list of nodes, each tree by itself. The text is a list of lines, each ended by a newline. The first is `1) root N E V (I)`. Each other line is for one node:

    k) NAME <= LIMIT N E V        or        k) NAME > LIMIT N E V        with ` *` at the end for a leaf

- k is the number of the node, without leading zeros. Node 1 is the root, and the children of node k are 2k and 2k + 1. Before the k stand two blanks for each step from the root, and between two words one blank.
- The question of a node is in the lines of its children: that of 2k has `<=` and that of 2k + 1 has `>`, both with the same NAME and the same LIMIT. NAME is one of the 26 names below. LIMIT is the same piece of text in both, so `0.5` and `0.50` are two. A pixel at most at the limit goes to 2k.
- The value of a leaf is its V. A LIMIT has at most 9 digits after the point and a V of a leaf at most 6, and both are read exactly, as a decimal number with an optional `-`. A number has digits alone, or digits, a point and digits. Zeros in front count for nothing, and `-0.0` is 0. A number with more digits after the point is refused and not rounded, also when the last is 0.
- The lines stand in this order: a node, then all below 2k, then all below 2k + 1. A node without a star has both children, and one with a star has none.
- N, E and V of a node that is no leaf, and N, E and I of any, are not used. They have to be one or more digits with at most one point at any place, V with an optional `-`. In the stored trees N is not the sum of the N of both children, in 160,547 of 161,329 splits, so it cannot show a lost part.
- The names of the features 0 to 25, which are those of the stored trees: `MSAVI`, `NDMI`, `NDVI`, `NDWI`, `SAVI`, `NDBI`, `NDIIB7`, `Albedo`, `LST`, `Rainf_tavg`, `RootMoist_inst`, `SoilMoi0_10cm_inst`, `CanopInt_inst`, `AvgSurfT_inst`, `Qair_f_inst`, `Wind_f_inst`, `Psurf_f_inst`, `SoilTMP0_10cm_inst`, `Qsb_acc`, `Swnet_tavg`, `Lwnet_tavg`, `Qg_tavg`, `Qh_tavg`, `Qle_tavg`, `SWdown_f_tavg`, `Tair_f_inst`.
- A tree of the root alone is `1) root N E V (I) *`, and V is then its leaf.
- *Code*: takes away what stands from a `#` to the end of a line, and then blanks and newlines at both ends of the text (`helper.py:344`). So it accepts a comment, an empty first line, and a text without its last newline. No stored tree has any of these but the last newline, and here they are refused.

A text of another form is refused with *Tree*. Otherwise the answer is that for the list of nodes which the text says, with the limits of a list.

*Code.* `computing/et_downscale/`. `predict_daily_et` with the stored trees of zone 8 was run on Earth Engine at 25 points of one image, see below.
- The indices are made of the stored numbers, without the factor of the maker (`aet.py:134-159`, [#794](https://github.com/fplaunchpad/core-stack-backend/issues/794)), and clouds are not taken out ([#51](https://github.com/fplaunchpad/core-stack-backend/issues/51)). The order of the 26 names is `aet.py:22-49`. A name and not a number leads to the feature.
- The weather: `aet.py:167-173` for the window, `:186` for the mean and `:190-191` for the four cells. A source without an image gives a missing band (`:176-189`), and `:199-203` marks it. The four cells are not those of GLDAS, which have 0.25 degrees. The mean of images has a grid of whole degrees, with centres at 77.5, 78.5 and so on, and the number of such a cell is the mean of its 16 cells of GLDAS. Between four of these the code draws its line, see [fault 2](faults_8.md).
- The zone: the first of `filterBounds` (`et_downscale.py:326-334`). Zone 1 is an error (`:335-336`), which is reason 2 here as long as the caller gives no forest for it. A caller of the code can name the zone (`aez`, as the run for whole zones does) or the table of trees itself (`model_aez`, `:138`), which goes past this error too. The trees are in the table `rf_aez<zone>_final` (`:338`).
- The trees are the property `tree` of the rows, cut from the first `#` of each line to its end (`helper.py:340-345`), and go to `ee.Classifier.decisionTreeEnsemble` (`:346`).
- The factor 0.1 is applied after the mean of the month and the filling (`aet.py:72`), which are entries 35 and 37. For one image it is the same but for rounding.

**What was found on Earth Engine**, with [facts_8a.py](runs/8/facts_8a.py) to [facts_8d.py](runs/8/facts_8d.py):

1. *The table.* That of zone 8 has 10 trees of 1,649 to 1,789 nodes, node 0 included. It is a text with a line for each node, in the form that geemap writes. Limits have at most 6 digits after the point, and leaves too, from 0.625 to 72.5. Every tree asks for all 26 features. The limits of feature 7 go from 7,201 to 33,621, so this forest was made with the stored numbers of Landsat and not with reflectances. The tables of the zones 2 to 19 have the same form, 10 trees each and 180 in all, with [trees_8e.py](runs/8/trees_8e.py): a tree has 1,535 to 1,959 lines, each forest asks for all 26 names, no limit and no leaf has more than 6 digits after the point or an exponent, and the lines go down first. All leaves are from 0 to 95.875 but one of -0.224432 in zone 2. There is no table for the zones 1 and 20.
2. *The trees are joined by their mean.* Three trees with 1, 1 and 10 give 4. At the limit a pixel goes to the first node. A band of 32 bits with 0.6 is above a limit of 0.6, as it is 0.60000002.
3. *A missing feature* masks the pixel, also when it is not on the way that the pixel takes. A feature that no tree of the forest names is not looked at. There the rule is stricter, but in the forest of zone 8 there is none.
4. *A cell without a number* is left out of the line between four, so the code is `short` = `leave`.

*The comparison.* 25 points in a square of 6 km, an image of 27 December 2022. 7 have no Landsat numbers, and `predict_daily_et` has no value there, as reason 3 says. At the other 18 it gives the mean of the 10 trees that this rule gives, with 12 different values from 1.66 to 2.42 mm per day. The whole-degree cells were the input, already averaged over the day. So the window of 24 hours and the mean over its images were not compared. The other features agree to 6 · 10^-8 of their size, and feature 0 to 6 · 10^-10. Earth Engine works in floating point, and a feature closer than that to a limit can go the other way.

*All stored trees.* [stored_8f.py](runs/8/stored_8f.py) gave the texts of the 180 trees of the zones 2 to 19 as they are stored to the proved program, to the second program and to `ee.Classifier.decisionTreeEnsemble`, which the code uses. For 24 made-up pixels of each zone, 432 in all with 432 different answers from 0.04 to 5.1 mm per day, the two programs give the same, and Earth Engine too within the rounding. Earth Engine got the 26 features as numbers. So this tests the reading of the trees, the way through them and the mean, and not the features.

*Missing cells of GLDAS*, as at a coast. Two means are taken, over the images of a day and over the 16 cells of a whole degree. Earth Engine takes the mean over the small cells of each image first, and then the mean over the images, when it is asked at the cells of a coarser grid ([order_8h.py](runs/8/order_8h.py), [what it gave](runs/8/order_8h.txt)). This was seen with two images of the surface temperature of MODIS with gaps from clouds, at cells of 2 by 2 and of 4 by 4, in stored numbers of 0.02 K: at the 180 cells where the two orders are more than 0.5 apart, its number is that of the mean of the two large cells, with no difference at all, and up to 191 away from the other order. It was run neither with GLDAS, which has no such gap there, nor through the line between four cells that the code draws behind the mean. The order matters only when a cell has a number in one image and none in another. That was not so for any of the 17 quantities at any cell from 66° to 98° east and 5° to 38° north, sea included, in two spans of 40 images ([mask_8g.py](runs/8/mask_8g.py)). So both orders give the same there.

*Where it comes from.* The mean of trees is the forest of Breiman (2001), as we know it. The names of the indices are common. The numbers in 7 are those of Liang (2001) for other bands, see #794. The factor and offset of the temperature are the maker's.

> **CHOICE, the zone.** *Code*: the first, even for a sliver ([#145](https://github.com/fplaunchpad/core-stack-backend/issues/145)). The rule takes the first of the list, so the caller decides. We recommend to give the zone with the largest part of the area first.
>
> **CHOICE, the four cells.** *Code*: cells of whole degrees. We recommend the four nearest cells of GLDAS itself. At the 18 pixels this moves the answer by up to 0.24 mm per day. If the trees were made with the smoothed weather, they have to be made again first.
>
> **CHOICE, `short`.** *Code*: `leave`. It gives a pixel at the coast the weather of the land beside it. We recommend it too, but not where the pixel lies in a cell without a number: there the caller should give no weather.

## 4. No rule for the crop labels of a trained forest (86)

*Code.* `computing/lulc/utils/cropland.py:224-233` trains 100 trees with the seed 42 in every run, on a stored table with 46 columns. `:396-403` takes the place of the largest of the class probabilities, the first if several are equal, and adds 5.

1. *The trees are a step of the entry.* They follow from the table, the seed, and what Earth Engine does to draw rows, columns and limits. Its documentation names the arguments, and says nothing on how the draws are made or how equal limits are ordered. Half of the rows are drawn for each tree, and about √46 columns are tried at each split. A second program could not be written from words. Another program with the same seed would give another forest, and none of them is wrong.
2. *A check of the trees would not help.* Earth Engine shows the trees of a trained forest with `explain`, also with the class probabilities of a node, to five digits. So they could be read and followed. But this would check one forest after it was made, and not that the table leads to it. As the trees are a step of the entry, it counts as "in part".
3. *What is left is a line*: the place of the largest of three numbers. The classes are in the order of their numbers, whatever row of the table comes first, so adding 5 is right for the classes 0, 1 and 2. With the probabilities as an input this too would count as "in part". It says nothing of what makes these labels right or wrong. We advise against it.

The series that goes in is another entry (85, 84), and what follows is 87. Both have rules. So of the crop labels everything but the forest has words. Whether the forest is good is a question for fields that it has not seen. A forest that is trained once and stored, as for 34, would be the same in every run and could then be an input. That is a change that we recommend for its own sake.

## 5. The drought index SPEI (165)

**Input.**

- `v`, the *balance*: rain less demand of each month, one after another. The first is January of the year `first`, and the last a June. So there are 12Y + 6 months with Y from 1 to 200. Each is a whole number from -10^9 to 10^9 or `M`. The code has mm, and here it is in thousandths of a mm.
- `first`, from 1 to 9,000. `from` ≤ `to`, two years from 1 to 9,999: the years of the *reference*.
- `least`, from 4 to 200. The scale, with `a` and `b` from 1 to 1,000. `far`, from 1 to 8a / b.

**Rule.** For each *length* K of 1, 3 and 12 months:

1. *The sum* s of a month is that of the balance of this month and the K - 1 months before. It is `M` when one of them is `M` or before the first month.
2. *Its reference* are the sums that are not `M` of the same calendar month in the years `from` to `to`, as far as the series has them. m is their number. The year of a sum is that of its last month.
3. *Three means of the reference.* L₁ is the mean of the sums. L₂ is half the mean, over all pairs of them, of the larger less the smaller. L₃ is a third of the mean, over all threes, of the largest less twice the middle one plus the smallest. Then t = L₃ / L₂, which is from -1 to 1.
   
   With the sums sorted as x₀ ≤ x₁ ≤ ..., and b₀ = Σxᵢ / m, b₁ = Σ i·xᵢ / (m(m - 1)) and b₂ = Σ i(i - 1)·xᵢ / (m(m - 1)(m - 2)), these are L₁ = b₀, L₂ = 2b₁ - b₀ and L₃ = 6b₂ - 6b₁ + b₀.
4. *The curve.* y = (s - L₁) / L₂ and r = 1 + ty.
   - If t = 0: E = y.
   - If t ≠ 0 and r > 0: E = (ln(πt / sin(πt)) + ln r) / t.
   - If r ≤ 0, the sum is *beyond the curve*: E is minus infinity for t > 0 and plus infinity for t < 0.
5. *The index* z is the number with ln(N(z) / (1 - N(z))) = E, where N(z) = (1 / √(2π)) · ∫ e^(-u²/2) du from minus infinity to z. It is minus or plus infinity when E is. So N(z) = 1 / (1 + e^(-E)) is the chance of a sum of at most s.

**Answer.** Three lists: for K = 1 every month of the first Y years, for K = 3 the months March, June, September and December of these years, for K = 12 June of the years from the second on, which are Y. Each entry has the index or `M`, a reason, 1 if it was cut and else 0, and m. The first reason that holds:

| | |
|---|---|
| 1 | s is `M` |
| 2 | m < `least` |
| 3 | all sums of the reference are equal |
| 4 | t is 1 or -1: all but the largest are equal, or all but the smallest |
| 5 | the bounds do not decide |
| 0 | there is an index |

With reason 0, let k be the largest whole number with z ≥ (2k - 1)b / (2a), so nearest(z · a / b). The index is k, but -`far` when k is below it or z is minus infinity, and `far` when k is above it or z is plus infinity. It is *cut* exactly in these cases. A k of exactly `far` is not cut.

*Decided by bounds.* z is not worked out. For an edge e = (2k - 1)b / (2a), z ≥ e holds exactly when Λ(e) ≤ E, where Λ(e) = ln(N(e) / (1 - N(e))). Both sides grow. **A program may give reason 5 only when** r > 0 and |Λ(e) - E| ≤ 10^-12 for one of the edges e of a k from -`far` to `far` + 1. In every other case it has to give k. We do not know whether a tie can happen.

*What bounds are needed, and how fine.* Three functions: ln of a fraction, for which there are bounds in [native/gamma](../../../native/gamma/README.md); ln(πt / sin(πt)) for a fraction t; and Λ(e) for 1,602 edges, or 801 with Λ(-e) = -Λ(e), when `a` = 100 and `far` = 800. There is no gamma function in it: Γ(1 + t)Γ(1 - t) is πt / sin(πt). For N, Lean has only N(-1.5) so far. The edges can be in a table that is proved once. Two neighbouring ones are at least 0.0159 apart in Λ, and Λ(8.005) is 35.05. In more than 70,000 values, 29,515 of them of real places, E came to within 4.9 · 10^-8 of an edge, and no nearer. So bounds of 10^-12 are far finer than what these cases need. For small |t| both parts of E are divided by t, and need as many digits more as t has zeros. When t is not 0 it is at least about 1 / (3 · 10^10 · m³).

**Refused**, in this order: *Size*. *Year*. *Balance*. *Least*. *Scale*. *Far*.

*Code.* `computing/hazards/generate_spei/compute_spei.R`.
- Input: a raster with a band for each month in mm, 32 bits, `M` as -9999 (`generate_ppet_multiband.py:164-184`, entry 164). Bands from January to June of the year after the last (`:129-136`).
- `first` is the first year asked for, 2004 by default (`hazards.py:33-34`), with 2024 as the last. The reference is 2004 to 2024 (`compute_spei.R:46-47`), so `from` and `to` do not change when the series does. But the months before `first` are not there, and are silently not in the reference. See the CHOICE below.
- The three calls are `:83-97`, with a missing month left out. The lists are `:103`, `:108-109` and `:116-117`. Not rounded, not cut, and written in 32 bits if the default of the R package `raster` holds (`:154`), which we did not look up.
- A pixel of which all months are missing has no value (`:76`). Any error in the pixel gives a pixel without a value, and no message (`:121`).
- Step 1 to 5 are from the source of the R package SPEI 1.8.1, `R/spei.R:597-601`, `:611`, `:627-660`, `:667`, `:683` and `:717-727`, and of the packages that it calls: `PWM` of TLMoments 0.7.5.3, `pwm2lmom` and `are.lmom.valid` of lmomco 2.5.8, `pelglo` and `cdfglo` of lmom 3.3. The project fixes no version of R or of any of them (`:21-25`). In SPEI 1.9.0 of 23 November 2026 these lines do the same, and its list of changes says so.
- `least` is 4 (`R/spei.R:657`). `pelglo` takes the case t = 0 when |t| ≤ 10^-6. This moves E by at most about 2 + y² / 2 millionths, and the rule does not copy it.
- z can be infinite in the package, as its curve has the same end. At the wet end it is so also without an end of the curve: in 64 bits 1 / (1 + e^-E) is 1 from E of about 36.8 on, which is an index of about 8. The rule gives the number there, up to `far`. The figures of the code have no number there: `raster` turns an infinite value into a missing one before it writes (`R/writeValues.R:121` of version 3.6-32, read and not run).
- *A missing month depends on the version.* In 1.8.1 a sum with a missing month is missing. SPEI 1.7 counts the missing month as 0 in the sums of 3 and 12 months (`R/spei.R:77`, `rowSums` with `na.rm`). The rule follows 1.8.1. Two more things are different in SPEI 1.7. It needs at least 5 sums for a curve. And it makes the sums for the reference from the months of the reference alone, so for a series that begins before the reference the first sum of 12 months is not in it.
- The balance is stored in mm as numbers of 32 bits, and the rule takes whole numbers. A caller who gives thousandths of a mm changes few figures: 47 of 62,985 hundredths of made-up months ([script](../reviews/spei_2/input_and_versions.py)).
- *Nearly all balances equal.* With all but one of a calendar month equal, t is 1 or -1, and the rule gives reason 4. In numbers of 64 bits it is often just below 1, and R then gives a number.

R is not installed here, and `compute_spei.R` was not run. But the package keeps answers of R for its own data. For 11 places with 108 years and one with 32, at 1 and 12 months, and with a reference shorter than the series, all 29,515 hundredths agree. Two of them are infinite in R and cut here. This checks steps 1 to 5 and the rounding. Which months stand in the lists is from reading `compute_spei.R`.

*Where it comes from.* The code names only the package. As we know it, the index is from Vicente-Serrano, Beguería and López-Moreno (2010), with the log-logistic curve of three parameters. The package fits the generalised logistic curve by L-moments, after Hosking. Step 4 is this curve with its three parameters put in: k = -t, α = L₂ sin(πt) / (πt) and ξ = L₁ + α(1/t - π / sin(πt)). With them the chance is 1 / (1 + (1 - k(s - ξ) / α)^(1/k)), and the bracket is πt / sin(πt) · r.

> **CHOICE, the end of the curve.** *Code*: minus or plus infinity in the package, which is written as a missing value. We recommend `far` = 300 with the mark. Twenty years cannot tell a season of 1 in 1,000 from one of 1 in 100,000.
>
> **CHOICE, a first year after 2004.** *Code*: the reference then begins later, and nothing says so. In made-up series a start in 2010 in place of 2004 moved SPEI-3 by 0.12 in the median and by up to 1.47, and 249 of 7,200 values changed their side of -1. We recommend to refuse a series that does not cover the reference. The rule shows it by m.
>
> **CHOICE, `least`.** *Code*: 4. We recommend 20, which the 21 years of the reference give for all lengths.
>
> **CHOICE, a month that is missing.** *Code* with SPEI 1.8.1, and rule: its sums are missing, and leave the reference. With SPEI 1.7 it counts as 0. For K = 12 one missing month takes twelve sums.

## 6. Examples

Each was worked out by hand from the words and then by a program, [examples.py](runs/8/examples.py). For the logarithms, sines and N the program gave the numbers.

**The raster.** `low` 0, `reach` `size`, `tie` `mean`, `a` = `b` = 1 unless said. Rows stand between bars.

1. | 0 `M` 9 |: 0 at upper left with n = 1, 9 at upper right with n = 1: 9/2, a half: 5. With `a` = 10: 45. | 0 `M` 8 |: 4.
2. | 0 `M` `M` 9 |: weights 1 and 1/2: 4.5 / 1.5 = 3, and 6. With -9 in place of 0 and `low` = -20: -9 -3 3 9.
3. | 5 -1 7 |: -1 is a gap, 6 with mark 1. With `low` = -1: 5 -1 7, all with mark 0. | 5 0 7 |: 0 is valid.
4. *Reach.* 5 by 5 with 7 in the upper left corner and nothing else: all get 7, but the lower right corner: n = 32 > 25, `M` with mark 2. Its neighbour above has n = 25: 7. With `reach` 6: 7 everywhere.
5. `reach` 3, | 5, six gaps, 9 |: 5 5 5 5 9 9 9 9. With seven gaps the middle one is 4 away from both: `M`, mark 2.
6. *A root.* 0 in the upper left, a gap below it, and below that `M`. To the right `M`, `M`, 90. The gap: 0 with n = 1, 90 with n = 2: (90/√2) / (1 + 1/√2) = 37.279. With `a` = 1,000: 37279. The mirror image, with the gap in the last column: 37279 too.
7. *A tie.* | `M` 10 | 40 `M` |, the lower right gap: both have n = 1 and lie upper left. `mean` 25, `column` 10, `row` 40. In a 3 by 3 raster with 10 in the middle of the top row and 40 in the middle of the left column, the lower right corner has n = 5 for both: the same three answers.
8. *A mirror image is not mirrored.* | 40 10 `M` | `M` `M` `M` | `M` `M` 70 |, the middle, `a` = 1,000: 10 is nearest at upper left, and hides 40. 70 with n = 2: 34853. Mirrored, 10 is still upper left, 40 is upper right with n = 2, 70 lower left: 36360.
9. | `M` `M` |: `M` `M`, marks 2 2. | 4 |: 4, mark 0.
10. *Below 0.* | -3 `M` 0 | with `low` = -3: -3/2, -1. | 3 `M` 0 | with `b` = 3: 1, then 1.5 / 3 = 1/2, 1, then 0.
11. *Refused.* No row: *Size*. A row without a cell: *Size*. `reach` 0 or 10,001: *Reach*, also when a number is out of range. `low` 10^15 + 1 and a cell of 10^15 + 1: *Low*. The cell alone: *Value*. `b` = 0: *Scale*.

**The forest.** The pixel is 1000 1000 2000 1000 3000 2000 1000 with T = 40000. One weather image at the time of the pixel. The last quantity, 25, is 290 300 310 320 in the four cells, and all others 0. The centres are at 0 and 4, and the pixel at (2, 2). Zone 7. Tree A splits on feature 2 at 0.5 into 30 and 50, and tree B on feature 8 at 285.7208 into 20 and 40. `a` = 1, `b` = 10^4. An answer is number, reason, zone.

12. Feature 2 is 2000/4000 = 0.5, at most the limit: 30. Feature 8 is 136.7208 + 149 = 285.7208: 20. Mean 25, or 2.5 mm: 2500 0 7. With the limit of A a billionth lower: 50 and 20, 3500 0 7. With that of B a billionth lower: 30 and 40, 3500 0 7.
13. *Each feature at its limit*, one tree with leaves 1 and 2, so 100 when at most and 200 when above. Feature 1 at 0.2, 3 and 5 at -0.2, 6 at 0.5: 100, and a billionth lower 200. Feature 4 is 3000/4000.5 = 0.7499062617...: above 0.749906261 and not above 0.749906262. Feature 7 is 1532.982/1.016 = 1508.840551181...: above 1508.840551181 and not above 1508.840551182.
14. *The root.* B4 = 21 and B5 = 10: (21 - √529)/2 = -1. The limit -1 gives 100, and a billionth lower 200. B4 = B5 = 10: 0. B4 = 0 and B5 = 10: 1. *0 : 0*: B4 = B5 = 0 with feature 2 is 0: the limit 0 gives 100, and a billionth lower 200.
15. *Four cells.* Feature 25 at (2, 2): 305. The limit 305 gives 100 and 304 gives 200. At (1, 0): 290 · 3/4 + 300 · 1/4 = 292.5: 293 gives 100 and 292 gives 200.
16. *The 24 hours.* Images 12 h before with 300, at the time with 310, and 12 h after with 900: the last is out, 305. Images 12 h and 1 ms before and 12 h after: `M` 4 7.
17. *A cell without a number.* `M` 300 310 320: `M` 5 7. With `leave`: 310. At (4, 1) the two left cells have the weight 0: 2500 0 7. Four times `M` with `leave`: `M` 5 7. Two images with `M` and 308 in the first cell, and 300 in all others: the mean of this cell is 308, so 302.
18. *Zones.* Zones 7, 4 with A for 7 and B for 4: 3000 0 7. Zones 4, 7: 2000 0 4. Zones 1, 7 and no forest for 1: `M` 2 1. No zone: `M` 1 `M`. B1 `M` and zone 1: `M` 2 1. B1 `M` and no weather: `M` 3 7.
19. *Halves.* A tree of one leaf 2.5 with `b` = 10^6: 3. With -2.5: -2. A leaf of 10^9 with `a` = `b` = 1: 1000000000. Two trees of one leaf, 1 and 2 millionths, with `b` = 1: 1.5, 2.
20. *Refused.* 101 weather images: *Size*. Three nodes, of which node 0 names node 1 twice, or a tree of a split, two leaves and a third leaf that nobody names: *Tree*. A leaf of -10^9 - 1, or of 10^9 + 1: *Tree*. B1 = 65,536: *Scene*. Two images with one time: *Time*. A number of 2 · 10^18: *Weather*. x1 = x2: *Place*. Zone 7 twice: *Zone*. A split on feature 26, or one that leads to itself: *Tree*. `b` = 0: *Scale*.
    *Trees as text.* `1) root 9 1.0 2.5 (3.0) *` is a leaf of 2.5, and with `b` = 10^6 the answer is 3. The three lines `1) root 9 1.0 2.0 (3.0)`, `  2) NDVI <= 0.5 4 0.1 1.0 *` and `  3) NDVI > 0.5 5 0.1 3.0 *` are the tree (2, 500000000, 1, 2), (1000000), (3000000). *Tree* with `0.50` in the last line, with its lines 2 and 3 exchanged, with one blank before the 2, with `>=`, with the star of line 3 taken away, and with `5e-1` in both.

**The index.** `first` is 2001, and only Januaries differ from 0. They are given in mm for six years, and the series ends in June 2006. So Y = 5. `least` 4, `a` = 100, `b` = 1, `far` 800. An answer is index, reason, cut, m.

21. *t = 0.* Januaries 1 2 3 4 5 3, reference 2001 to 2005. L₁ = 3, L₂ = 1, L₃ = 0, so E = s - 3. January 2001 to 2005: E = -2 -1 0 1 2, and -118 -62 0 62 118, each with 0 0 5. February: all sums are 0, `M` 3 0 5. March at 3 months has the sums of January: the same five answers. June at 12 months, 2002 to 2006: the reference is 2 3 4 5, as June 2001 has no 12 months. L₁ = 3.5, L₂ = 5/6, E = -1.8 -0.6 0.6 1.8, and for 2006, which is not in the reference, -0.6: -107 -37 37 107 -37 with 0 0 4.
22. *t ≠ 0.* 0 0 1 5 -1 0, reference 2001 to 2004. L₁ = 3/2, L₂ = 4/3, L₃ = 1, t = 3/4. πt / sin(πt) = 3.3322. For 0: r = 5/32, E = -0.8702: -54. For 1: r = 23/32, E = 1.1645: 71. For 5: r = 95/32, E = 3.0557: 170. For -1: r = -13/32, beyond the curve: -800 0 1 4. With all signs turned: 54, -71, -170, and 800 with the mark. With `far` = 150: 5 gives 150 0 1 4, and -1 gives -150 0 1 4.
23. *No curve.* Reference 0 0 0 7: L₂ = L₃, t = 1, `M` 4 0 4. 0 7 7 7: t = -1, `M` 4 0 4. 0 0 1 with 2001 to 2003: `M` 2 0 3. 4 4 4 4: `M` 3 0 4, also for a January of 9.
24. *Missing.* As 21 with `M` for January 2002: that month is `M` 1 0 4. January 2001 has m = 4. March 2002 at 3 months: `M` 1 0 4. June 2002 and 2003 at 12 months: `M`, 1 for the first. June 2003 has all its months, but only three sums are in the reference: reason 2.
25. *Cut or not.* As 21 with `a` = 1: January 2005 has z = 1.179, 1 0 0 5. With `far` = 1 the same: k is `far` and not above. January 2004: 0.616, 1. Reference 2050 to 2060: `M` 2 0 0.
26. *Refused.* 24 months, or 6: *Size*. `first` 0, or `from` > `to`: *Year*. A month of 10^9 + 1: *Balance*. `least` 3: *Least*. `b` = 0: *Scale*. `far` 801 with `a` = 100 and `b` = 1: *Far*.

## 7. What a reader of the figures has to look at

1. *A filled cell looks like a measured one.* The mark is lost in CoRE Stack: only the number of gaps of a day is kept (`et_download.py:594`). ET of a cell in a large lake is that of the land around it.
2. *Four values, and not the neighbourhood.* A single wrong cell at the edge of a gap goes into every gap that sees it as nearest. With `reach` = `size` this can be hundreds of kilometres.
3. *A forest cannot leave the range of its leaves.* A field drier or wetter than all that the trees were made with gets the lowest or the highest known mean. Nothing marks it.
4. *A border of zones is a step in the map.* Two neighbouring areas can have two models.
5. *The 24 hours are around the time of the image*, about 5:00 UTC in India. They are no day of the calendar.
6. *SPEI compares a month with itself.* -1.5 in a dry April and in July are not the same lack of water. In the dry months it mostly follows the demand.
7. *The last year of 12 months* is June 2025 for the year 2024. It is not in the reference, though the years before are. So it can lie beyond the curve more easily.
8. *Minus infinity is no error* of the package: it says that the fitted curve ends above this month. In the figures of the code it is a missing value, so the driest months of all are the ones without a number. In 42,840 made-up answers it came 7 times, always at the dry end.
9. *A leap year* moves the demand of April and October ([#1008](https://github.com/fplaunchpad/core-stack-backend/issues/1008)). SPEI-1 shows it as drought.
