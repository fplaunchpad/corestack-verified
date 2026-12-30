# What can be proved of the 48 calculations marked as outside

These 48 run in Earth Engine, in a classifier or in a statistics library. This page is a first reading of the catalogue, not yet of the code. For each it says what is left to prove when the images are an input. What has been proved since is in [native/images](../../../native/images/README.md), [native/image_areas](../../../native/image_areas/README.md) and the folders named below.

The images themselves stay outside. Whether a satellite image is right, whether its clouds are marked, and whether a trained classifier knows the land are questions for measurements in the field. A proof can say only what is done with the numbers.

| Group | Entries | What is left to prove |
|---|---|---|
| 1. One pixel over dates | 8, 35, 36, 37, 81, 84, 85, 162, 163, 166, 167, 168, 170, 227, 229 | median, mean, sum, count, most frequent class or percentile over the images of a window, and filling a gap from the dates around it |
| 2. Means in an area | 3, 148, 149, 155, 230, 231 | mean or count over the pixels of a watershed, a ring, a class or a site, for each date |
| 3. Labels by limits and votes | 87, 88, 89, 90, 91, 92, 93, 171 | the order of the corrections, the months of water, the vote of three products, the nearest centroid |
| 4. Arithmetic of one image | 33, 43, 61, 78, 79, 80, 174, 175, 226 | cloud bits, normalised differences, straight-line corrections. 33 needs a square root, which squares of whole numbers decide, and 175 a tanh, which needs bounds from Lean |
| 5. Fits and scores | 57, 62, 82, 152, 198, 228 | [rule 6](rule_6.md) has the fits 82, 228, 152 and 198: a straight line by least squares, and for 152 a polynomial of degree 8, which is a fixed weighted sum of the rings. [Rule 7](rule_7.md) has the scores against past years, 57 and 62. 57 has a gamma fit in the local code. Both are proved in part in [native/indices](../../../native/indices/README.md). Nothing calls 152 and 198 |
| Outside | 6, 34, 86, 165 | 6 calls a filling routine of GDAL, 34 and 86 are random forests, 165 is a fit of the R package SPEI |

So at most 44 of the 48 have a part that can be proved, and groups 1 and 2 are the medians, sums and counts that come first. An entry of these groups would count as proved only when its rule starts from the images that the entry names, and when it was compared with Earth Engine itself on samples, because the catalogue leaves the behaviour of Earth Engine open in many places: ties of the most frequent class, percentiles, the median of an even number of values, and masked pixels.

**After reading the code of group 2** ([rule_3.md](rule_3.md), [faults_3.md](faults_3.md)): 3 is given by [native/overlaps](../../../native/overlaps/README.md) already, and works on periods. 149 works on one image and nothing calls it, and 231 is for each year. The mean of an area for one image is in [native/sites](../../../native/sites/README.md). What is left is one question for many images and classes with the reasons for no answer, and one on which pixels lie in which ring.

**After reading the code of group 3** ([rule_4.md](rule_4.md), [faults_4.md](faults_4.md)): 90 is given by [native/land_cover_years](../../../native/land_cover_years/README.md) already. The vote of three products in 171 is one of three only from 2017 to 2022; before and after, fewer take part. The centres of 93 are an input.

**After reading the code of group 4** ([rule_5.md](rule_5.md), [faults_5.md](faults_5.md)): 80 and 61 are given by one question of `native/images` each, except for the reason for no answer and, for 61, the reading of the quality bits, which is proved in [native/indices](../../../native/indices/README.md) without a command. Five of the nine figures of 33 and the median of 175 are there too.

Three pairs are the same calculation in two files: 79 and 226, 81 and 227, and 82 and 228.

**After reading the code of group 1** ([rule_1.md](rule_1.md), [rule_2.md](rule_2.md), [faults_1.md](faults_1.md)): 84 and 229 are one rule, as both drop the greenness values of low quality; only radar keeps all. The filling of 37 is proved in [native/water_use](../../../native/water_use/README.md) already, and only its dates are missing. 170 needs a square root, for which a root of whole numbers is enough. Outside the rules stay: the forest behind the evapotranspiration of 35, the harmonising before 81 and 227, which is in group 4, and the move of 163 onto the cells of the rain. Earth Engine's own median and percentile are exact for up to 64 values and approximate above, so 166 differs from the exact figure.

**After reading the code for the chains** ([rule_9.md](rule_9.md), [rule_10.md](rule_10.md), [faults_9.md](faults_9.md)): for ten entries only the way from one proved step to the next was missing. One question can give the final figure for these, from cheap to dear: 155, 80 (NDMI), 81 and 227, 175, 36, 35, 93 and 87. Their inputs are the bands and quality numbers of each image, finished layers, and stored tables (the trees of 35, the centres of 93).

- **36 has the place of the pixel as an input**, like the weights of pixels elsewhere. Section 6 of rule 9 says what the caller works out for it, with one cosine.
- **87 can be complete.** Its input is the label of the classifier, which the catalogue names as one; how it is made is entry 86, which stays outside. The slope of Earth Engine was compared at 1,255 cells: four neighbours, on a sphere of 6,371,007.181 m, to 1.2 · 10^-9 degrees. The test against 30° is decided from whole numbers and bounds of one cosine, and gave the same at all of them. Earth Engine rounds the slope to 32 bits first, so a slope less than a millionth of a degree below 30 counts as steep there.
- **57, local form, stays in part until the bounds are proved.** The chain itself is short. What is missing is that the bounds of the gamma distribution are always narrow enough ([GAMMA.md](../../../native/image_scores/GAMMA.md)).
- **What no chain repairs:** which stored pixel an output pixel takes, and that Earth Engine works in floating point. Only 155 and the local 57 were compared with the project's own functions here, and of 87 the slope and its step with Earth Engine. For 80, 81, 227, 175, 35, 36 and 93 a comparison of the whole chain with Earth Engine is still to do.
