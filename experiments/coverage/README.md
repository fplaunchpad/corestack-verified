# Covering all of the science

KC set the goal on 27 December 2026: every scientific calculation of CoRE Stack. There are 351 in the [catalogue](../../reference/catalogue/README.md). [cover.csv](cover.csv) has a line for each, written by [cover.py](cover.py).

| Status | 28 December 2026 | Meaning |
|---|---|---|
| Proved | 255 | in Vox, from the inputs to the result: 37 in the [five pipelines](../pipelines/README.md), 11 by the [joined pipelines](joins.csv), 31 in the first three, 8 [taken to their last step](../../native/completions/README.md), 10 [areas of groups of classes](../../native/class_areas/README.md), 11 [land cover over the years](../../native/land_cover_years/README.md), 7 [rain to wells](../../native/wells/README.md), 9 [water use of a pixel](../../native/water_use/README.md), 6 [zones around water bodies](../../native/zones/README.md), 9 [the area that two shapes share](../../native/overlaps/README.md), 11 [the stress of rain and fire on a forest](../../native/hazards/README.md), 10 [maps of trees, patches and fringes](../../native/trees/README.md), 4 [expected loss of forest against the loss that was seen](../../native/judged/README.md), 7 [what a water body or a point lies near](../../native/near/README.md), 5 [the onset of the monsoon and the rain against the normal](../../native/onset/rain/README.md), 3 [the weeks of a drought and its causes](../../native/dry_weeks/README.md), 6 [the forest maps before the model](../../native/forest_maps/README.md), 5 [the water and drought of a farm](../../native/farm_water/README.md), 11 [the indicators of a watershed in the reports](../../native/report_indicators/README.md), 5 [aspect, soil figures and planting sites](../../native/sites/README.md), 5 [the outline of a tehsil, its farms and their crops](../../native/farm_crops/README.md), 7 [streams, rocks, recharge and CLART classes](../../native/recharge/README.md), 5 [pixels, figures, storage, mask and tiles of a drought layer](../../native/drought_layers/README.md), 6 [the records of villages](../../native/village_records/README.md), 4 [the indicators of a village](../../native/village_indicators/README.md), 5 [places](../../native/places/README.md), 12 [grids and tables](../../native/grids/README.md), and 5 that [finished programs can answer](leftovers/README.md) |
| Partly | 16 | a part is proved, or the calculation from other inputs than the entry has. [counted.csv](counted.csv) and [joins.csv](joins.csv) say what is missing |
| Open | 32 | can be proved with what we know |
| Outside | 48 | reduces satellite images in Earth Engine, or applies a trained classifier or a statistics library |

The catalogue was made by model agents, and entries that describe the same shared code are counted apart. So the number is a measure of progress and not an exact size.

**Corrections.** Entry 118, cropping intensity, was counted as proved by mistake until 28 December 2026. It is now proved by [another program](../../native/class_areas/README.md). CoRE Stack divides by the land cropped in any year, and [our program](../../native/crops/README.md) by the largest area sown in one year. Then all counted entries were read against the same bar ([counted.csv](counted.csv)). Thirteen more were taken out. Entry 136 counts watersheds and does not make the identifier. In eleven a part is missing, often one sum or a product (106, 116, 193), or a step is an input that the entry calculates (142, 287, 289). Entry 185 rests on an example of the library without reviews. They are *partly* proved. So the 82 that we counted first were 68.

[joins.csv](joins.csv) sets the entries that were open against the proofs made since. Of the 21 that it calls proved, with or without a difference, we count 11. The others rest on examples of the library without reviews (94, 206, 251, 291), were never run on the data of the entry (181), or prove another formula or only a part (73, 336, 343). Where Earth Engine and the local code have different rules, an entry counts when one of the two is proved. For 48, 49, 60 and 63 that is the local one.

**Eight more, 28 December 2026.** Entries 7, 58, 106, 116, 121, 193, 203 and 222 lacked one last sum, share, product or root. [native/completions](../../native/completions/README.md) adds it. Two reviewers have attacked it, and a [program by another author](../../reference/completions/README.md) agrees on 121,000 made-up jobs. The programs that they build on were compared with CoRE Stack's figures before. The last step itself was run against CoRE Stack's code for entry 7 only; for the others it was compared by reading. The part that reads a job is tested and not proved.

**Ten more, 28 December 2026.** One rule with a table for each entry gives 31, 117, 118, 201, 208, 211, 214, 241, 337 and 338 ([native/class_areas](../../native/class_areas/README.md)). Two reviewers have attacked it, and a program by another author agrees. The rule was compared with CoRE Stack's own code, on Chintamani or on made-up maps: the local code for most, and the Earth Engine code on a stand-in for 208 and 211. No published layer of 31, 201, 208, 211, 214 or 241 has been compared.

**Eleven more, 28 December 2026.** Entries 94 to 104 are the merge of land cover maps, the years before 2017, and the corrections of the years in versions 3 and 4 ([native/land_cover_years](../../native/land_cover_years/README.md)). Two reviewers have attacked them and a program by another author agrees. The rule was compared with CoRE Stack's own functions, the Earth Engine ones on a stand-in, with no difference in about 1.7 million cases. Version 4 makes the maps that the other layers read. The classifiers and the raw maps are inputs.

**Seven more, 28 December 2026.** Entries 1, 4, 5, 15, 17, 27 and 28 go from the hourly rain to the depth of the wells ([native/wells](../../native/wells/README.md)). Two reviewers have attacked them and a program by another author agrees. The rule was compared with CoRE Stack's own functions on made-up input, and with the published layer of Chintamani for the change and the depth. The rain, the rasters of evapotranspiration and the yield are inputs, and the depth is that of a balance, not of a measured well.

**Nine more, 28 December 2026.** Entries 38 to 42 and 44 to 47 are the maps of 30 m: yearly evapotranspiration, plant growth, dryness, water use and the return period of drought ([native/water_use](../../native/water_use/README.md)). Two reviewers have attacked them and a program by another author agrees. The rule agrees with CoRE Stack's own functions on a stand-in for Earth Engine, to 0.007%. The satellite and weather products are inputs, and no published map has been compared.

**Six more, 28 December 2026.** Entries 29, 132 and 144 to 147 go from the maps of land cover to the water bodies, their centre and area, and the zone of influence around each with its years ([native/zones](../../native/zones/README.md)). Two reviewers have attacked them and a program by another author agrees. The rule was compared with CoRE Stack's own functions for the centre, the radius and the ring. Against the published layer 2,650 of 2,675 bodies have the same area to 0.1%; the others are cut at the border of the tehsil. The constants of the radius have no source.

**Nine more, 28 December 2026.** Entries 23 to 26, 245, 246, 250, 287 and 342 rest on the area that two shapes share: yield and rocks of an aquifer, the block and the zone with the largest part, and means over a farm ([native/overlaps](../../native/overlaps/README.md)). Three reviewers have attacked them and a program by another author agrees. The third review found a wrong figure in the cropping intensity, which is repaired. The rule was compared with CoRE Stack's own functions on real outlines with made-up yields and farms, not for the choice of zones. No published layer was compared, and we do not have the real aquifers, blocks and zones.

**Eleven more, 28 December 2026.** Entries 164, 169, 172, 173, 176 to 181 and 204 say how a forest stands rain, wind, drought and fire ([native/hazards](../../native/hazards/README.md)). Two reviewers have attacked them and a program by another author agrees. The rule was compared with CoRE Stack's own functions on a stand-in for Earth Engine, with made-up pixels. They agree but for one difference that we chose: the code gives the worst class to an event without a value, and the rule gives none. No published map has been compared.

**Ten more, 28 December 2026.** Entries 182, 206, 207, 209, 210, 212, 213 and 216 to 218 are maps of trees: patches, the ring around them, trees among shrubs, canopy and change ([native/trees](../../native/trees/README.md)). Two reviewers have attacked them and a program by another author agrees. The rule was compared with CoRE Stack's own functions on made-up maps, except for the vote of 210, where the stand-in for Earth Engine does the work. Entry 215 stays in part: the program has no mode for it. No published layer has been compared.

**Four more, 28 December 2026.** Entries 196, 197, 199 and 200 set the expected loss of forest against the loss that was seen, in large cells and for the whole district ([native/judged](../../native/judged/README.md)). Two reviewers have attacked them, and a program by another author agrees on 15,048 made-up cases. In the second review none of 20 changes to definition and code together passed the proofs. They say that the figures follow the rule, and not that the model of the loss is good.

**Seven more, 28 December 2026.** Entries 30, 138, 139, 150, 151, 153 and 154 say what a water body or a point lies near ([native/near](../../native/near/README.md)). Two reviewers have attacked them, and a program by another author agrees on 44,734 made-up lines. The second review showed that the last theorem let a wrong program through, as it could speak of another question for each place of the answer. Version 3 closes this, and the compiler checks it. That two answers which meet the statement are equal is not proved.

**Five more, 28 December 2026.** Entries 50 to 54 say when the monsoon sets in and how far the rain is from the normal ([native/onset/rain](../../native/onset/rain/README.md)). Three of them were proved in part before. Two reviewers have attacked them, and a program by another author agrees on 22,500 made-up cases. In the second review 11 of 20 changes to definition and code together passed the proofs, as both statements used the same word for a sum, a byte and the larger of two. Version 4 fixes each such word by laws of its own, and rejects all of these but one, which gives the same answer.

**Three more, 28 December 2026.** Entries 68, 70 and 71 say how many weeks of a season are in each drought class, which class of an index is the most frequent, and what explains the drought ([native/dry_weeks](../../native/dry_weeks/README.md)). Entry 68 was proved in part before. Two reviewers have attacked them, and a program by another author agrees on 36,000 made-up cases. In the second review 9 of 20 changes to definition and code together passed the proofs, all with the second statement changed alike. Version 3 does not reject such changes by proof: 13 planted ones pass every proof, and the worked examples find them.

**Six more, 28 December 2026.** Entries 183, 184, 185, 187, 189 and 202 are the maps that the model of forest loss begins with: pixels of 25 m, distance to the edge, loss and gain, threshold, classes and slope ([native/forest_maps](../../native/forest_maps/README.md)). All but entry 189 were proved in part before. Two reviewers have attacked them, and a program by another author agrees on 18,009 made-up cases. In the second review 7 of 20 changes to definition and code together passed Vox and Lean. In version 3 the laws in Vox end in the definitions that Lean speaks of. Two joins between the two are still by reading, and wider bounds than needed are still accepted: more pixels would then be called not sure, and none would be wrong.

**Five more, 29 December 2026.** Entries 247, 248, 249, 253 and 254 say how much water a farm uses, how short of water it is, and how often it has drought ([native/farm_water](../../native/farm_water/README.md)). Two reviewers have attacked them, and a program by another author agrees on 30,000 made-up cases. In both reviews none of 20 changes to definition and code passed with the second statement left alone. With the same mistake in all three most pass every proof; in the second review the tests found all of these. The rule itself can mislead: the correction for crops does not ask how much of the farm is cropped ([#1018](https://github.com/fplaunchpad/core-stack-backend/issues/1018)).

**Eleven more, 29 December 2026.** Entries 259, 273, 274, 276, 279, 280, 281, 284, 286, 290 and 291 are the figures of a watershed that the reports and filters show ([native/report_indicators](../../native/report_indicators/README.md)). Two reviewers have attacked them, and a program by another author agrees on some 130,000 made-up questions. In both reviews none of 20 changes passed with the second statement left alone. With the same mistake made everywhere, 17 and then all 20 passed every proof, of which tests caught 8 and 14. Since the last repair `build.sh` also holds equations for the words of the second statement. The second reviewer led the build to another compiler and emptied the second statement; both ways are closed. The rule itself can mislead: the cropped share is that of land cropped in any year ([#1022](https://github.com/fplaunchpad/core-stack-backend/issues/1022)).

**Five more, 29 December 2026.** Entries 223, 232, 236, 240 and 242 say which way a slope faces, what soil and nutrients a watershed has, and what a planting site is like ([native/sites](../../native/sites/README.md)). Vox proves the program, and Lean that its bounds for the angle hold for real numbers. Two reviewers have attacked them, and a program by another author agrees on some 47,000 made-up questions. In the second review a false law passed with Lean, as an attribute could switch off the lines that state the results; the results are now read from the finished files by a separate program. The figures can mislead: the direction of a site is often that of less than a third of its slopes, and another height map gives another direction for 58% of the sites tried.

**Five more, 29 December 2026.** Entries 156, 243, 244, 251 and 252 say which land belongs to a tehsil, which record is the farm, and which crop it has in a year ([native/farm_crops](../../native/farm_crops/README.md)). Two reviewers have attacked them, and a program by another author agrees on some 30,000 made-up questions. In both reviews none of the changes passed with the second statement left alone. In the second one two other wrong programs passed the build, by a condition in a type and by a word without an equation; both ways are closed. The rules themselves can mislead: sugar cane goes missing in some crop years ([#1023](https://github.com/fplaunchpad/core-stack-backend/issues/1023)), and the watersheds of a tehsil have much land in the next ones ([#1024](https://github.com/fplaunchpad/core-stack-backend/issues/1024)).

**Seven more, 29 December 2026.** Entries 22, 32, 157, 158, 159, 160 and 161 go from the streams and rocks of a watershed to the map that says where water can be recharged ([native/recharge](../../native/recharge/README.md)). Two reviewers have attacked them, and a program by another author agrees on some 40,000 made-up questions. In both reviews none of the changes passed with the second statement left alone. In the second one the build accepted four wrong programs, by a hidden step, a condition in a type, large test maps that were all one plane, and long answers; all four are closed. The rule itself can mislead: potential and class are ranks inside a tehsil, and one watershed can change the score of 24 others ([#1025](https://github.com/fplaunchpad/core-stack-backend/issues/1025)), one steep hill the class of a whole tehsil ([#1016](https://github.com/fplaunchpad/core-stack-backend/issues/1016)).

**Five more, 29 December 2026.** Entries 72, 73, 75, 76 and 77 say which pixels a watershed has, what is worked out over them, how a figure is stored, which pixels a country has, and how a map is put together from tiles ([native/drought_layers](../../native/drought_layers/README.md)). Two reviewers have attacked them, and a program by another author agrees on some 36,000 made-up questions. In both reviews none of the changes passed with the second statement left alone. In the second one a law passed whose premise had been made so narrow that it covered almost no input; the contract now writes every premise out. A small area can mislead: a village of 15 ha gets 5 pixels, about 107 ha.

**Six more, 29 December 2026.** Entries 346 to 349 say which census record belongs to which village, how many animals it has, whether a column is allowed, and what a tehsil adds up to. With them 129 and 131, which were proved in part, are complete ([native/village_records](../../native/village_records/README.md)). Two reviewers have attacked them, and a program by another author agrees on 42,000 made-up questions. In both reviews none of the changes passed with the second statement left alone. Zeros can mislead: 68 shapes on the map of Chintamani have 0 people because there is no data for them.

**Four more, 29 December 2026.** Entries 275, 277, 278 and 293 say how far the villages of a watershed are from a bank and other facilities, what features it has, how high it lies, and which panchayat a village belongs to ([native/village_indicators](../../native/village_indicators/README.md)). Two reviewers have attacked them, and a program by another author agrees on some 29,000 made-up questions. In both reviews none of the changes passed with the second statement left alone. One village can mislead: in 31 of the 113 watersheds of Chintamani that have a village, the first of the list covers less than 1% of the land.

**Five more, 29 December 2026.** Entries 130, 256, 344, 345 and 350 say which watersheds a tehsil has, in which watershed a mine lies, which employment works and facilities are in an area, and how far a village is from its nearest facility ([native/places](../../native/places/README.md)). Two reviewers have attacked them, and a program by another author agrees on 42,000 made-up questions. The distances on the sphere are proved in Lean. They are as the crow flies, from the middle of the land and not from the houses.

**Twelve more, 29 December 2026.** Entries 11, 12, 83, 119, 120, 205, 215, 224, 235, 239, 336 and 343 are small rules that many programs share: cells of a grid and their crops, the most frequent class of the years, soil values on cropped land, greenness without its bad dates, fire figures, the curve number of dry soil and the gradient ([native/grids](../../native/grids/README.md)). Entry 332 is proved in part, without the joins by place, which nothing calls. Two reviewers have attacked them, and a program by another author agrees on 66,027 made-up questions. A join can lose lines without a word: in Chintamani it loses 78 water bodies, among them 10 of the 20 largest.

**Five more, 29 December 2026.** Entries 238, 255, 301, 323 and 340 needed no new proof. Programs that are finished give them: the area of a site, the areas of the restoration classes, the land cover of a whole watershed, the mean scores of a village, and cropping intensity. Each was run beside CoRE Stack's own function ([leftovers](leftovers/README.md)). Entries 294, 299, 317 and 325 are proved in part, because a script carries a figure or a choice from one question to the next. Entries 297 and 300 wait for the reviews of [native/watershed_texts](../../native/watershed_texts/README.md).

## When is an entry covered?

1. **Proved.** The rule is in words and in Vox, the code is proved to follow it, a second program agrees, two reviewers have attacked it, and the results are compared with CoRE Stack where its code can be run.
2. **Outside entries** get what can be had, and are counted apart:
   - the rule in words and in Lean, and a proved program for it that takes the images as input, where that is only a median, a sum or a count over dates;
   - for a classifier, a proof that the trees are evaluated and the votes counted as stated. Whether the classes are right is a question for ground truth, and no proof gives it;
   - a comparison with Earth Engine on samples. What Google runs is not proved.

So "100%" means that all 351 have a stated rule, and that all which we can run ourselves are proved.

## End to end

KC's goal is the whole way from the data to the published figure, and not 351 separate proofs. A pipeline is proved end to end when one theorem or result type goes from its raw inputs to its figures, with every hand-over between stages (units, dates, codes, order, missing values) inside the proof.

| Pipeline | The proof goes from | to | Taken as given, and to be brought inside |
|---|---|---|---|
| Land cover to drought | outline, maps on their grids, daily rain, evapotranspiration, images of 500 m ([contract](../../native/source/whole/README.md), [with the indices](../../native/source/season/README.md)) | crops, runoff, balance, drought | nothing of these: the week of onset, the cropland pixels and the bounds of the gamma distribution are [inside](../../native/source/drought/README.md). The [ground area](../../native/source/grounded/README.md) is inside another join, and the two are being put together |
| Change of land cover | outline and the maps of six years on their grid ([contract](../../native/source/change/README.md)) | areas for six themes | nothing but the files and the choice of definitions. The [ground area](../../native/source/grounded/README.md) is inside |
| Land cover on terrain | outline, heights of the land and three land cover maps on their own grids ([contract](../../native/source/relief/README.md)) | three labels and their shares | CoRE Stack's grid of 30 m for the slopes: they are worked out on the grid of the heights, or given. The [ground area](../../native/source/grounded/README.md) is inside |

The gaps are few and shared, so each is closed once. The first four are proved apart, and are now being joined to the pipelines:

1. **Which pixels are in a polygon.** Used by every pipeline with pixels.
2. **Moving a map to another grid.**
3. **Landforms from elevation.**
4. **The drought indices** from rain, vegetation and evapotranspiration.
5. **Figures to report.** The sentences and tables of the reports, from the proved figures.

What stays trusted at the end: the satellite data and other sources, the reading of file formats, the compilers and provers, and the choice of each definition. The land cover classes come from a trained classifier, and no proof says that they are right.

## Order

The [five pipelines](../pipelines/results.md) are done. Three entries that were planned with them were left out by their boundaries, and are open again: `waterbody-pond-merge`, `terrain-slope-aspect` and `profile-classes-to-codes`.

The other groups follow a shorter plan, for what the five showed:

1. The rule in words, with examples and a boundary, tried on data. This is where the faults were found.
2. A second program from the words alone.
3. The proof. The author has the checklist from the start, states every figure a second time on the input values, applies these laws to the result of the program, and proves reading and printing as far as possible. So the first version is made like version 3 of the five.
4. Two reviewers who have not seen it, one after the other, and a repair after each. No planted holes: the five say how well reviewers find the kinds that we know.
5. An entry counts as proved after the repair of what the second reviewer found.

What this can show: whether a proof that starts with the checklist and the second statement does as well at the first review as version 2 did after it (0 of 100 changes to definition and code together from the first reviewer, 14 of 100 from the second). The library may grow between groups, but not during one.

The table counts the entries that were open on 27 December.

| Group | Open entries |
|---|---|
| Reports, text and indicators | 54 |
| Rain, balance and wells; evapotranspiration | 22 |
| Drought: Earth Engine rules, onset, causality | 20 |
| Forests: additionality, tree health, fringe | 25 |
| Hazards and forest fire | 12 |
| Land cover map, crops, change, terrain | 20 |
| Farm boundaries | 12 |
| Water bodies, rejuvenation and zones | 11 |
| Soil, CLART, plantation | 12 |
| Other layers and shared helpers | 30 |
