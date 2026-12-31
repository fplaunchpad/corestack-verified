# The evapotranspiration of a month, from the place of the pixel to the figure

`evapotranspiration of a month` (entry 35) of the [rule](../../../experiments/coverage/images/rule_11.md), section 6, in Vox. One question has the longitude and latitude of the pixel, a block of the stored weather cells for each image, the stored numbers of each scene with its time, and the stored trees. The answer is the figure of each month. The program and the proofs of [native/image_chains_2](../../image_chains_2/README.md), folder `month`, are used as they are. What its caller works out, `right`, `up` and the four corners, follows here inside the proof.

**Proved with a difference.** The question is not in every point that of the code of the source:

- **The 16 cells of GLDAS in a whole degree count alike.** Earth Engine gives a group of four the weight 64, 128, 191 or 255 for one to four numbers. The two differ only where a cell has no number, which means at the coast. Example: a group with four times 10 and another one with 50 alone are 18 here and 18.025 there, so a tree that splits at 18.01 gives another leaf.
- **One position for all scenes.** The code puts the weather on the grid of each scene, so for scenes in two zones of UTM the place can differ a little. This was read and not run.
- **Longitude and latitude are whole billionths of a degree**, 0.1 mm on the ground. Beside a cell without a number the rounding can matter, as a cell counts as soon as its weight is above 0. With `leave`, a missing cell with its centre at longitude 125000000 and a number in the cell to the east, the scene has no value at 125000000, and has one at 125000001.
- **The forest is an argument**, as in the code. So which zone it belongs to is no step here.

**From the caller** come the longitude and latitude of the pixel, the stored numbers and the stored trees. The code of the source has the pixel in UTM, and the conversion is not proved. 

**The caller also rounds the weather to billionths, and this can change a leaf.** GLDAS stores fractions of 32 bits, and a number here is a whole number of billionths. So a number that lies just beyond a limit of a tree can be rounded onto the limit, and then goes the other way. An example: the rain is a flux in kg per m² and second, with numbers near 0.00001. The first fraction of 32 bits above 0.00001 is 0.0000100000006568..., which is above a limit of 0.00001. In billionths it is 10,000, and so is the limit, and the scene goes to *at most*. The error is at most half a billionth for each number. What is proved holds for the rounded numbers.

```
native/image_places/month_et/build.sh                 # proves everything, links the program and tests it, about 7 min
python3 -I native/image_places/month_et/breaks.py     # deliberate mistakes, two at a time, or as many as POOL says
```

## Input and output

`native/build/image_places_month_et/image_places_month_et IN OUT`. Each line of IN is a question: whole numbers with blanks between them, and `M` for a missing stored number. OUT has one line for each.

*windows*, `x y`, `first_column first_row width height`, `cells short`, `a b`, the scenes, the weather images, the trees.

| Part | The words |
|---|---|
| *windows* | the way and five numbers, as in [native/images](../../images/README.md): `0 from to 0 0 0` one window, `1 year month count 0 0` months, `2 year 0 0 0 0` a year from July, `3 from to step length end` steps |
| `x y` | longitude and latitude in billionths of a degree |
| `cells`, `short` | 0 `quarter`, 1 `degree`. 0 `none`, 1 `leave` |
| the scenes | their number, and for each its time in milliseconds and its eight stored numbers |
| the eight numbers of a scene | B1, B2, B3, B4, B5, B6, B7 and the thermal band |
| the images | their number, and for each its time and 17 lists of `width` times `height` numbers in billionths, row by row from the north-west. The order of the lists is that of [day](../day/README.md) |
| the trees | their number, and each as in [native/stored_forest](../../stored_forest/README.md): a list of nodes, or its stored text |

The answer is `0` and for each window the figure, its reason, the scenes and those with a value. The reasons: 0 there is a figure, 1 no scene, 2 no scene with a value. A scene in which one of its eight numbers or one of the 17 quantities is missing has no value, also when no tree asks for it. A question that is refused has its number alone: 2 no question, 11 *Window*, 13 *Size*, 14 *Scene*, 15 *Time*, 16 *Position*, 17 *Block*, 18 *Weather*, 19 *Cells*, 20 *Tree*, 21 *Scale*. A list of another length than the block is no question.

**A cell with the weight 0** may be `M` or outside the block. It is passed over, and the figure does not change, also with `none`. At longitude and latitude 1/8, the centre of a cell of `quarter`, only that cell counts. When a cell with a weight above 0 is `M`, `short` says what happens: `none` gives the scene no value, and `leave` takes the others by their weights.

**The mean of a whole degree.** With `degree` the 16 cells of each image have their mean first, of those that are there, and then the images of the day have theirs, as seen with stored images of MODIS. For GLDAS both orders gave the same where we looked (rule 8, section 3, *Missing cells of GLDAS*). With 0 and 30 in one image, and 0 and a gap in the other, it is (15 + 0) / 2 = 7.5.

**For the figures of the code** ask with `cells` 1, `short` 1, `a` 1, `b` 10000 for thousandths of a mm per day, and 14 months from June, with the scenes of Landsat 8 alone. This was read in the code at commit 800ff992 (`et_downscale/aet.py`): the collection of Landsat 8, the factor 0.1, and the months from one before July to one after the next June.

All is worked out in whole numbers and fractions, and a figure is rounded once.

## Proved

**The program** (`contract` in [build.sh](build.sh)). For every input the program gives the text of the definition, and it is right by a second statement, from the numbers of the question to the figure of each window. No other answer is right. The code is total: it ends and raises nothing, as long as there is memory and stack.

**The hand-over** ([et_laws.ml](et_laws.ml)). What is given to `month` is worked out in two ways, in [et_spec.ml](et_spec.ml) and in [et_plain.ml](et_plain.ml), and both are the same for every question. `month` never refuses it (`month_takes`), so nothing is refused under a wrong name.

**Laws for a reader** ([reader_laws.ml](reader_laws.ml), [question_laws.ml](question_laws.ml), [reply_laws.ml](reply_laws.ml), [said_laws.ml](said_laws.ml), [value_laws.ml](value_laws.ml)), about the definition, for lists of any length:

| Law | |
|---|---|
| `reply_told` | the whole reply to a question that is not refused: for each window the scenes in it, those with a value, the reason, and the number nearest to the scaled mean of their values. No scene is cut off. What the value of a scene is, `value_told` says |
| `refused_as` | which name a question is refused with: all names in their order. The reply is this name alone, or it begins with a 0. The words of the law stand for limits, and `limits_are`, `all_looked_at`, `cells_needed` and `order_is` say them as numbers. What the windows may be is said by native/images |
| `place_told` | the place between the four cells, as an equation in longitude and latitude, and that it lies between their centres |
| `handed_over`, `picked_is` | each image, each quantity and each corner that `month` is given is the stored number of its cell, with the time of its image, and no image is left out |
| `stored_is` | the number of a cell stands behind those of all rows above it and those to its west |
| `scene_adds` | a scene that is put in at any place of the list adds to a window what it adds alone |
| `value_alone` | the value of a scene has nothing to do with the other scenes, the windows or the scale |
| `unneeded` | the values are the same for two lists of images that differ only in cells with the weight 0 |
| `no_question` | a line that is no question has 2 alone |
| `trees_are`, `list_is` | the trees that each scene is led through are those of the question: all of them, in their order, with the nodes that are given or that the text says. Quantity k is the list with k lists in front of it |
| `words_are`, `scene_words`, `image_words`, `full_is` | which word of a line is which number, and what the two flags are. A question can be written as a line exactly when each list has one number for each cell and each text has characters |
| `rounded` | the number nearest to a fraction is the one that is meant above, and a half goes up |
| `windows_asked` | the question that native/images is asked for the windows, word by word |
| `corner_is`, `shares_are_given` | which number of the block stands in which corner that `month` is given, as an equation in columns and rows, and that the right corners count by the way to the east and the lower ones by that to the south |
| `cells_needed` | the block has the cells that are needed exactly when it holds the rectangle of all cells with a weight above 0, with `degree` all 16 of each |
| `limits_are`, `all_looked_at`, `order_is` | each limit as a number, that each number of the lists is looked at, and the names in their order |
| `scene_counts`, `window_says` | the moments at which a window begins and ends, what a scene adds to it, and its four numbers |
| `of_the_day`, `features_say` | which images are of the day of a scene, and features 1 to 8 in the eight stored numbers |
| `numbers_add`, `image_joins` | what one more number adds to an image, and one more image to a corner: the mean of each image first, and then the mean of the images of the day that have one |
| `corner_told`, `one_corner`, `quantity_above`, `lost_when` | the four corners of a quantity with their weights in the numbers of the place, when their mean by these weights is above a limit, and when the quantity is missing, with `none` and with `leave` |
| `bands_above` | when each of features 0 to 8 is above a limit, in the eight stored numbers |
| `way_told`, `tree_joins` | the way through a tree: above the limit a split goes on to its second node, and else to its first, and a leaf ends the way. Each tree adds its leaf once |
| `value_told` | the value of a scene, for every question that is not refused: none when one of its eight numbers is missing, when no image is of its day or when a quantity is missing, and else the sum of the leaves. `reply_told` divides by the number of the trees |
| `node_told`, `trees_counted` | what a tree may be, in numbers: 1 to 1,000 trees of 1 to 100,000 nodes, a leaf from -10^9 to 10^9, a feature from 0 to 25, a limit from -10^18 to 10^18, and both nodes of a split behind it and in the tree |
| `lists_words`, `nothing_behind` | the lists of an image stand on the line one after the other, the first one first, and nothing stands behind the last window of a reply |

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; and `run.ml`, with a checksum of the text that was read and tested. A reader who wants to believe the result reads `et_asked.ml`, which says what a question is and how a line says it, `et_plain.ml` and `rule_plain.ml`, and the files of native/image_chains_2/month, native/stored_forest, native/images, `../pet` and `../day` that they name.

**Not said.**

- That each node of a tree but the first is named by one split alone. The program refuses any other tree, and native/stored_forest says it as a law.
- That the rule is right, or that both statements read it right.
- That what comes from the caller is right.
- That Earth Engine goes the same way at a split when a feature is very near its limit. It works with rounded fractions, and here all is exact.
- What becomes of a month without a value. The code of the source fills it from its neighbours, which is entry 37 and not this question.

## Tested only

**A mistake in the text of the rule as we read it** is in both statements, and only an answer that was worked out by hand can show it. All tests run in `build.sh` but the last three.

| | |
|---|---|
| [examples.py](examples.py) | 3,635 questions with the answer worked out by hand and 1,800 by chance, against the program and [model.py](model.py), a plain program in fractions by the author of the proof. Of those by hand 2,383 are refused questions with one fault or two |
| [effects.py](effects.py) | 27 questions in which each number is changed alone. Those that change no answer are listed |
| [against_reference.py](against_reference.py) | 2,378 questions in the build, for two programs of other authors. [One](../../../reference/image_places_month/README.md) has the whole question, from the longitude and the latitude to the figures. Its author had read the rule and the form of a line, and none of the proofs. The other is the [month](../../../reference/image_chains_2/README.md) from the rule alone, with questions made for the ends of the ranges and for named slips. The arithmetic in front of it is by the author of the proof, so there it finds slips and no wrong reading |
| [runner_test.py](runner_test.py) | 362 runs: lines that are no question, full disks, a full stack |
| [long_lines.py](long_lines.py) | the 14 largest questions. 400 scenes with 5,000 images take 0.5 s, and when all of them are of one day 16 s. A year of 73 scenes and 2,920 images with whole degrees takes 12 s |
| [against_day.py](against_day.py) | the same scene asked here, alone in its window, and in [day](../day/README.md). 4,500 questions gave the same figure, a reason for the same cause, or a refusal with the same name. It needs both builds |
| [every_change.py](../../every_change.py) `image_places/month_et` | 426 small changes of model.py. The answers by hand find all but 13, and these change nothing |
| [breaks.py](breaks.py) | 241 deliberate mistakes, each found by the step that is named for it: in one statement or in both, in the reading that both share, in all files but the laws on the reply, those in numbers or those on the value, in the tests and in the build |
