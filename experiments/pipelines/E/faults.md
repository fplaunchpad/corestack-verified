# Suitability for plantations: what looks wrong

Read at d5cdc25d. "Run" means the project's own functions with a stand-in for Earth Engine, not Earth Engine itself. We looked for each in `reference/findings/findings.csv` and in the issues of our fork.

## Not reported before, as far as we found

1. **A theme that is left out of an own profile keeps its default weight, without a warning.** `computing/plantation/site_suitability_raster.py:88` puts the project's weights over the default ones, and `utils/process_profile.py:357-368` adds up only those that were given. Run: a site that fails every climate condition and meets all others.

   ```
   themes given                              weights used    score    result
   Climate 50, Soil 50, others 0             1.00            0.50     Unsuitable
   Climate 50, Soil 50, others not given     1.45            0.95     Suitable
   ```

   The scores are calculated from the weights. The runs gave the two results, and the second prints no warning. Tried to refute: the form may always send all five; its code is not in this repository. The function accepts a missing theme on purpose (`if category in form_data`). Related: [#318](https://github.com/fplaunchpad/core-stack-backend/issues/318) is the same for variables, [#907](https://github.com/fplaunchpad/core-stack-backend/issues/907) for rounding.

2. **Weights that do not add up to 100% are used as they are.** `process_profile.py:365` prints a warning and goes on, and the limit of 0.5 in `site_suitability_raster.py:368` stays. Run with 10% for each theme: a site that meets every condition has 0.5 and is "Unsuitable". With 30% each, a site that meets only the climate and terrain conditions has 0.6 and is "Suitable"; with 20% each it would have 0.4. The warning is only in the log of the server. #907 has only the rounding.

3. **A range written backwards makes everything wanted.** `process_profile.py:196`. Run: `7.5-5.5` for pH becomes `negInf-posInf` with label 1, and `get_pss` stops with `could not convert string to float: 'negInf'`. Next to another range it does not stop: `5.5-6, 7.5-7` makes every pH from 5.5 up wanted, 9 too. [#339](https://github.com/fplaunchpad/core-stack-backend/issues/339) has the same cause for a single number, so this belongs there.

4. **Soil drainage code 7 gets the best label.** The default profile lists codes 0 to 6 (`seed_default_plantation.py:21`), and what is not listed keeps 1 (`site_suitability_raster.py:566`). Run: codes 0 to 7 give 4, 4, 3, 2, 1, 2, 2, 1. In the Harmonized World Soil Database, to our knowledge, 1 is very poor and 7 is excessive, which also fits the labels of the other codes. The own profile has a code 7 as well. Not checked: whether the map holds a 7. Chintamani has only 4. It is a case of [#320](https://github.com/fplaunchpad/core-stack-backend/issues/320), whose PR would repair it, but the issue does not name it. Which code means what is [#116](https://github.com/fplaunchpad/core-stack-backend/issues/116).

5. **Bulk density 0 gets the best label.** Where the soil maps have no soil, they have 0. Texture and AWC list this 0 as the worst. Bulk density does not: 0 is in `negInf-1.4` and in `negInf-1.2` (`seed_default_plantation.py:23,26`). Run: label 1 for both. The effect is small, 2 of the 4 parts of rooting, and pH 0 gets 5. #320 is about 0 in texture and AWC of own profiles. The repair in its PR does not reach this, as 0 is inside a listed interval. Not checked: that bulk density is 0 there and not masked.

## Small, and only partly shown

6. **Sums in floating point can fall below a class limit.** With 400,000 random sets of labels for the default weights, 399 have a score of exactly 2.5, 3 or 3.5, and in 41 of them the sum in 64-bit numbers is just below, such as 2.9999999999999996. A site is then suitable where 3 is not. The order of the sums is that of the project, in Python. In Chintamani no score is at a limit. Not worth an issue alone.

7. **Stored 32-bit numbers against limits.** Organic carbon of the subsoil is 0.40 in 326,336 pixels of Chintamani (20%), and 0.4 is a limit. Stored it is 0.4000000059604645, so it gets label 2, where a value equal to the limit gets 3. Run with both numbers. It assumes that Earth Engine compares in 64 bits, which we did not test. The score changes by 0.01 and no class changes in Chintamani.

8. **Flat land has the label of land that faces north.** `ee.Terrain.aspect` gives 0 for all 120,625 flat pixels in the box, and 0 to 67.5 has label 3, against 1 for south (`seed_default_plantation.py:20`). It adds 0.1 to the score. This may be meant, so it is a question.

9. **A site with a mean of exactly 0 may be described as "None".** `site_properties.py:135,140,146` test the number itself, and Earth Engine's `If` takes 0 as false, by its documentation. So a flat site would have the aspect "None" and drainage class 0 no name. Read, not run.

10. **At 337.5° two parts of the code disagree.** `site_properties.py:177` says north, and an own profile puts it in north-west, since that range is written last (`process_profile.py:99`). Run: with north wanted, 337.5 gives 0. No pixel is known to have this value.

## Refuted

- **Land cover 13, plantation, gets the best label, like barren land.** It does so in a run, and an own profile treats it as wanted land. But the code reads version 3 of the land cover, which has no 13 (`computing/hydrology_gpu/lulc_mapping.py:100`, `site_suitability_raster.py:477`). It would become a fault with version 4: in Chintamani 391,902 of the 1,353,442 pixels that are shown, 29%, are class 13. With label 5 for them, 63,021 would change from good to moderate, with NDVI of 0.3 everywhere.
- **Limits are in two intervals, so the label is not defined.** It is defined: the later interval wins. It is the worse label at every limit but one, aspect 67.5.
- **The default tables have gaps or weights that do not add up.** Neither: the intervals of each variable meet, and all nine groups of weights add up to 1.
- **Drainage map with 255 for no stream counts as a stream.** No: only 3 to 7 count.
- **A tehsil gets the labels "Suitable" and "Unsuitable" for its watersheds.** No: `site_suitability_vector.py:103` returns before that.

## Known, and touching this rule

| Issue | What the rule does |
|---|---|
| [#320](https://github.com/fplaunchpad/core-stack-backend/issues/320) missing data gets the best label | arguments `missing` and `unlisted` |
| [#318](https://github.com/fplaunchpad/core-stack-backend/issues/318) empty field takes labels 1 to 5 | refused |
| [#322](https://github.com/fplaunchpad/core-stack-backend/issues/322) settlements outside the site | the map that is given is searched |
| [#336](https://github.com/fplaunchpad/core-stack-backend/issues/336) site that is almost all forest | argument `other` |
| [#339](https://github.com/fplaunchpad/core-stack-backend/issues/339) single number | refused |
| [#859](https://github.com/fplaunchpad/core-stack-backend/issues/859) rich soils in the worst class | table as it is |
| [#907](https://github.com/fplaunchpad/core-stack-backend/issues/907) rounded weights | whole percentages only |
| [#114](https://github.com/fplaunchpad/core-stack-backend/issues/114), [#116](https://github.com/fplaunchpad/core-stack-backend/issues/116) names of soil classes | left out, codes are given |
| [#117](https://github.com/fplaunchpad/core-stack-backend/issues/117), [#334](https://github.com/fplaunchpad/core-stack-backend/issues/334) means of angles and codes | left out |
| [#913](https://github.com/fplaunchpad/core-stack-backend/issues/913) unknown distance is 0 m | farther than every limit |
