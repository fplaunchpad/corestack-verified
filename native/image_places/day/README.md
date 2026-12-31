# The evapotranspiration of a day, from the weather around the pixel to the zone

`evapotranspiration of a day` (entry 34) of the [rule](../../../experiments/coverage/images/rule_11.md), sections 4 to 6, in Vox. The trees and their features are those of [native/stored_forest](../../stored_forest/README.md), which is given the zone, the four cells and the numbers of the pixel by its caller. Here three things more follow inside the proof: which four cells of the weather are around the pixel and how far it is from each, the number of a whole-degree cell from its 16 stored ones, and which zone the area touches first.

**From the caller** come the longitude and latitude of the pixel, its eight stored numbers, and one area made of the parts of all watersheds. The code of the source has the pixel in UTM, and the conversion is not proved.

**The caller also rounds the weather to billionths, and this can change a figure.** GLDAS stores fractions of 32 bits, and a number here is a whole number of billionths. So a number that lies just beyond a limit of a tree can be rounded onto the limit, and then goes the other way. An example: the rain is a flux in kg per m² and second, with numbers near 0.00001. The first fraction of 32 bits above 0.00001 is 0.0000100000006568..., which is above a limit of 0.00001. In billionths it is 10,000, and so is the limit, and the pixel goes to *at most*. The error is at most half a billionth for each number. What is proved holds for the rounded numbers.

```
native/image_places/day/build.sh                 # proves everything, links the program and tests it, about 4 min
python3 -I native/image_places/day/breaks.py     # deliberate mistakes, two at a time, or as many as POOL says
```

## Input and output

`native/build/image_places_day/image_places_day IN OUT`. Each line of IN is a question: whole numbers with blanks between them, and `M` for a missing stored number. OUT has one line for each.

*time*, the eight numbers of the pixel, *place*, `first_column first_row width height`, `cells parts short`, `a b`, the images of the weather, the area, the zones, the forests.

| Part | The words |
|---|---|
| *place* | `0 x y under`: longitude x / under and latitude y / under. Or `1 west north size under column row`: the centre of a pixel of a grid |
| `cells`, `parts`, `short` | 0 `quarter`, 1 `degree`. 0 `alike`, 1 `code`. 0 `none`, 1 `leave` |
| the eight numbers | B1, B2, B3, B4, B5, B6, B7 and the thermal band |
| the images | their number, and for each its time and 17 lists of `width` times `height` numbers in billionths, row by row from the north-west |
| the 17 lists, in this order | `Rainf_tavg`, `RootMoist_inst`, `SoilMoi0_10cm_inst`, `CanopInt_inst`, `AvgSurfT_inst`, `Qair_f_inst`, `Wind_f_inst`, `Psurf_f_inst`, `SoilTMP0_10cm_inst`, `Qsb_acc`, `Swnet_tavg`, `Lwnet_tavg`, `Qg_tavg`, `Qh_tavg`, `Qle_tavg`, `SWdown_f_tavg`, `Tair_f_inst`. They are the features 9 to 25 |
| an outline | the number of its parts, for each the number of its rings, for each the number of its corners, and for each corner longitude and latitude in 10^-15 of a degree |
| the zones | their number, and for each its own number and its outline, in the order of the table |
| the forests | their number, and for each the number of its zone, the number of its trees, and each tree as in native/stored_forest: a list of nodes, or its stored text |

The answer is `0`, the figure, its reason and the zone. The reasons are those of rule 8: 0 there is a figure, 1 no zone, 2 the zone has no forest, 3 a number of the pixel is missing, 4 no image in the 24 hours, 5 a quantity is missing. It is 5 also when no tree of the zone asks for this quantity, and 3 also when none asks for this number. A question that is refused has its number alone: 2 no question, 11 *Size*, 12 *Scene*, 13 *Time*, 14 *Position*, 15 *Block*, 16 *Weather*, 17 *Cells*, 18 *Outline*, 19 *Zone*, 20 *Tree*, 21 *Scale*. A list of another length than the block is no question.

All is worked out in whole numbers and fractions, so nothing here is ever undecided.

## Proved

**The program** (`contract` in [build.sh](build.sh)). For every input the program gives the text of the definition, and it is right by a second statement, from the numbers of the question to the figure, the reason and the zone. No other answer is right. The code is total: it ends and raises nothing, as long as there is memory and stack.

The second statement ([day_plain.ml](day_plain.ml), [rule_plain.ml](rule_plain.ml)) says the same in another way: a stored number is found by going from cell to cell, each of the 16 numbers counts by itself with a share, the zone is the one that meets the area and has none before it that does, and *touch* is said with sides and corners as in native/places.

**The rectangles.** The program first compares the surrounding rectangles of two outlines, and looks at the sides only when these meet. That this never changes the answer is proved.

**Laws for a reader** ([reader_laws.ml](reader_laws.ml), `outline_is` and `refused_as` in [question_laws.ml](question_laws.ml), [reply_laws.ml](reply_laws.ml), [said_laws.ml](said_laws.ml), and [node_laws.ml](../../stored_forest/node_laws.ml) of native/stored_forest), about the definition, for lists of any length:

| Law | |
|---|---|
| `place_is`, `centre_between` | the place between the four cells, as an equation in the numbers of the question. The centre of a pixel of a grid is midway between its two sides |
| `stored_is` | the number of a cell stands behind those of all rows above it and those to its west |
| `cells_there`, `sixteen_there` | a question that is not refused has each cell that counts in its block, also when it has no image, and with `degree` all 16 cells that it stands on |
| `degree_told` | the number of a whole degree is the sum of its stored numbers, each as often as it counts, over the sum of these counts |
| `cell_between`, `cell_full` | it is between the lowest and the highest of the 16. With all 16 there it is their plain mean, with `code` and with `alike` |
| `alone_adds`, `image_adds`, `other_day` | what an image adds alone. One that is put in at any place of the list adds this much, and one outside the 24 hours adds nothing |
| `four_are`, `value_on_line` | a quantity at the pixel is the sum of weight times mean over the sum of the weights, over the cells that count |
| `cells_matter` | the answer is the same for two lists of images with the same times, when their numbers are alike in the images of the day and the cells that count |
| `when_figure` | the reasons in their order, and there is a figure exactly when none of them holds |
| `feature_from`, `figure_is` | which quantity each feature is, and the figure as the mean of the leaves, scaled and rounded |
| `figure_between` | a figure is between the lowest and the highest leaf of the trees of its zone, scaled |
| `first_taken`, `none_taken` | the zone is the first that the area touches, whatever is behind it, and there is none exactly when it touches none |
| `neighbours_swapped` | two neighbours in the table can change places when the area does not touch both |
| `outline_is`, `corner_is` | an outline that is not refused is looked at with all its parts, rings and corners, in their order, each corner with its own two numbers, and with no others |
| `refused_alone`, `no_question` | a question that is refused has the number of its name alone, and a line that is no question has 2 alone |
| `forests_are` | the trees that the pixel is led through are those of the question: all forests in their order, each with its own zone, and all trees, with the nodes that are given or that the text says |
| `list_is`, `image_is` | quantity k is the list with k lists in front of it. Without an image there is none of the day, and one alone is of the day when it is of the 24 hours |
| `words_are`, `full_is` | which word of a line is which number, and what the three flags are. A question can be written as a line when each list has one number for each cell and each text has characters |
| `rounded` | the figure is the whole number nearest to the fraction, and a half goes up |
| `refused_as` | which name a question is refused with: all names in their order, each said in the numbers of the question. What a tree may be is said by the next line |
| `node_told`, `tree_told`, `forest_told` | what a node, a tree and a forest may be, in numbers: a leaf from -10^9 to 10^9, a feature from 0 to 25, a limit from -10^18 to 10^18, both nodes of a split behind it in the tree, 1 to 100,000 nodes, each but the first named once, and 1 to 1,000 trees |
| `way_told`, `tree_adds` | the way at a split: at most the limit it goes on to its first node, and else to its second. A leaf ends the way, and each tree adds its leaf once |
| `features_told` | when each of features 0 to 8 is at most a limit, in the eight stored numbers |
| `reply_told` | the whole reply to a question that is not refused: 0, the figure, the reason and the zone, and nothing behind them |
| `lists_words` | the images and the lists of an image stand on the line one after the other, the first one first |

There is no part in Lean: the place in degrees has no cosine in it.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones; and `run.ml`, with a checksum of the text that was read and tested. A reader who wants to believe the result reads `day_asked.ml`, which says what a question is and how a line says it, `day_plain.ml` and `rule_plain.ml`, and the files that they name: `common_plain.ml` of native/images, `plain.ml` of native/watershed_texts, `../pet/pet_asked.ml`, and those of native/places and native/stored_forest.

**Not said.**

- That the rule is right, or that both statements read it right.
- That what comes from the caller is right.
- That the source takes the same zone for each area. Here the sides of the zones and of the area are straight in degrees, and in the code of the source both are great circles. In the four zones that were measured the two differ by at most 6.5 m in the middle of a side, so only an area that ends within a few metres of a zone can get another one. For the other 16 zones it is not known how far they differ. A caller of the code can also name the zone, and then none is looked for (section 5 of the rule).
- That Earth Engine goes the same way at a split when a feature is very near its limit. It works with rounded fractions, and here all is exact. So a feature that is on the limit, or beside it by less than the rounding, can go the other way there.
- What becomes of a month without a value. The code of the source fills it from its neighbours, which is entry 37 and not this question.

## Tested only

**A mistake in the text of the rule as we read it** is in both statements, and only an answer that was worked out by hand can show it. All tests run in `build.sh` but the last two.

| | |
|---|---|
| [examples.py](examples.py) | 992 questions with the answer worked out by hand, among them the examples 8 to 14 of the rule and 98 from two reviews, and 3,000 by chance, against the program and [model.py](model.py), a plain program in fractions by the author of the proof |
| [effects.py](effects.py) | 280 questions in which each number is changed alone. Which numbers may change which part of the answer is listed |
| [against_reference.py](against_reference.py) | the program of [another author](../../../reference/image_places/README.md), written from the words of the rule: 1,204 questions in the build |
| [runner_test.py](runner_test.py) | 362 runs: lines that are no question, full disks, a full stack |
| [long_lines.py](long_lines.py) | the 17 largest questions. A zone of 77,601 corners, the largest of the 20 real ones, and an area of 5,000 corners take 0.6 s, and 19 far zones before it 0.9 s. An area in a hole of such a zone takes 1.4 s, 1,000,000 corners 2.2 s, and 100 images of 400 by 40 cells 8 s |
| [every_change.py](../../every_change.py) `image_places/day` | 834 small changes of model.py. The answers by hand find all but 19. Of these, 13 change nothing, and 6 need outlines with 1,000,000 corners, which `long_lines.py` has |
| [breaks.py](breaks.py) | 201 deliberate mistakes, each found by the step that is named for it: in one statement or in both, in the reading that both share, in all files but the laws on the reply or those on the trees and the words, in the tests and in the build |
