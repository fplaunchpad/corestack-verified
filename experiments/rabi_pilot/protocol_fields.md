# Protocol: how few surveyed fields are enough to find the errors of a map?

Written on 28 December 2026, before any run with a small survey that counts its own visits. What had been seen by then: all scores in [README.md](README.md), those of `class_first.py` among them, with models trained on hundreds of fields. So the inputs, the regions and the rules below are not chosen blind. New is what happens with few fields. Changes after the first run are listed at the end with their reasons.

## Question

A team has a land cover map of a district and can visit `N` fields. It does not know where the map is wrong. It visits `n` fields at random first, learns from them, and chooses the other `N - n`. How small can `n` be, and does a model on satellite data find more errors than the simplest rule?

**The visits for learning are counted.** An error found in one of the first `n` fields is found.

**The simplest rule needs no model.** In Uttar Pradesh the survey found a crop in 77% of the fields that the map calls fallow, and fallow in 10% of those that it calls cropped. Going to the map's fallow fields finds 192 errors in 250 visits, as many as the ranking by TESSERA in our first run. A few fields are enough to learn which class is worse. So this rule, and not chance, is what a model has to beat.

## Plans

| | The first `n` fields | The other `N - n` |
|---|---|---|
| R | at random | at random |
| F, the class first | at random; they say in which class of the map the share of errors is higher | at random inside that class, then in the other one |
| S, TESSERA | the same fields | by the chance of an error, from a model on TESSERA v1.1 of 2021 and 2022 |
| S+, Sentinel | the same fields | the same with the full Sentinel series, July 2021 to June 2022 |
| P, position | the same fields | the same with the position alone |

- `N` = 250, and as a description 100 and 500, where that is at most half of the fields of the region. `n` = 10, 25, 50, 100, 150.
- **F:** the share of errors in a class is `(errors + 1) / (fields + 2)`, so that a class with no field among the `n` can be compared. At equal shares the class is drawn.
- **The models** are the logistic regression of `compare.py`, trained on cropped or fallow, with its choice of the penalty inside the `n` fields by squares of 20 km. It gives both classes equal weight, so its chance `p` is brought back to the shares of the `n` fields: `p a / (p a + (1 - p)(1 - a))`, with `a = (cropped + 1) / (n + 2)`. The chance of an error is `p` where the map says fallow and `1 - p` where it says cropped.
- With fewer than two cropped or two fallow fields among the `n` there is no model, and the plan does what F does. The table says how often.
- No gap is kept between the first fields and the others, as a team works in one district. So nearness can help, and P shows how much.
- 100 draws of the first `n` fields, the same for all plans.

Labels, map v4, errors, regions and the fields without rice and sugarcane are those of [protocol.md](protocol.md).

## The question that decides

Uttar Pradesh, `N` = 250, `n` = 50: errors found by **S less F**. The 95% interval is from 2,000 draws, each of one survey and of squares of 20 km. A model is not trained anew for a draw of squares.

- **Above 0:** 50 fields are enough for a model on TESSERA to find more errors than the simplest rule.
- **It holds 0:** 50 fields do not show a gain. The simplest rule is then the advice.
- **Below 0:** a model from 50 fields does harm.

Only when it is above 0 is a second question asked, in the same way: **S less P**. If that holds 0, we do not say that the images are needed, as knowing where a field lies may be enough.

**"Enough"** is the smallest `n` for which the interval of S less F is above 0, and is so for every larger `n`. It is a description, as are S+, the other `N`, Bihar, Rajasthan, and the visits that each plan needs to find half of the errors. Odisha is left out, as before.

## Two checks before it counts

1. **The winter of the survey.** The data set has no dates. IDinsight's announcement of October 2022 says that about 9,000 plots were visited in May of that year, after the harvest of rabi 2021-22 ([page](https://avpn.asia/event/agrifieldnet-india-challenge/)). A paper on the same fields takes the winter before, 2020-21 ([Goyal and others](https://arxiv.org/abs/2610.36857)). `season.py` compared 2021-22 only with 2019-20. So the full Sentinel series of July 2020 to June 2021 is scored in the same way, cropped against fallow, area under the ROC curve, in Uttar Pradesh. If it is better than 2021-22 and the 95% interval is above 0, the map of 2021-22 is compared with the wrong winter, and nothing here is run until that is settled.
2. **The program.** With made-up labels that a hidden rule on Sentinel decides, S+ has to beat F and P. With labels that depend on nothing but the class of the map, no model may beat F.

## What it cannot show

- How it goes in a district that was not surveyed. The three regions are parts of one survey, and how its fields were chosen is not known.
- The accuracy of the map over an area. The first `n` fields, if drawn at random from all fields, would give an honest estimate of it. The chosen ones do not.
- What a visit costs. All visits count the same here, and 50 fields at random over 150 km cost more than 50 in one village.
- Whether the map or the survey is wrong. Cropped stands for classes 9, 10 and 11 of the map. A person still has to look at some of the fields where they differ.

## Earlier work, from a short search

- Goyal and others 2026 use the same survey with 5, 20 and 50 labelled fields of each crop, to tell crops apart. They do not look for the errors of a published map.
- Mapping where a land cover map is wrong from a sample is known ([Di Biase and others 2025](https://link.springer.com/article/10.1007/s00477-025-02908-2)), and so is ranking pixels for a fixed budget of review, also with a learned model of the errors, on four hyperspectral scenes ([arXiv 2612.06068](https://arxiv.org/abs/2612.06068)). The first we know only from a search result, as its pages could not be opened.
- We found no work that counts the visits for learning against the budget, for a published map over smallholder fields. A full search is still to be done.

## Changes after the run

None. Both checks passed, and the result is in [README.md](README.md).
