# Protocol: does TESSERA find the errors of the land cover map?

Written on 28 December 2026, while TESSERA for all fields was still being read and before any score with it was made. The scores in [README.md](README.md) of 508 fields, and of the maps and Sentinel on all fields, had been seen. So the choice of approaches is not blind, and only the comparisons with TESSERA on all fields are new. A change after the first run is listed at the end with its reason.

## What is measured

- **Truth:** the survey, cropped or fallow. Fields of rice (129) and sugarcane (163) are left out of the main result, as a map that calls them single kharif or perennial can be right. They come back in a second table.
- **Map:** CoRE Stack's version 4 of 2021-22. A field is cropped in the map when more than half of its pixels that were read have class 9, 10 or 11. Version 3 is a second table.
- **Error:** the survey and the map say different things about a field.
- **Score:** the errors among the first 50, 100, 250 and 500 fields of a ranking, within a region, where that is at most half of the fields of the region. Also the share of all errors that they are.

## Rankings

Each gives a field a number, and the highest are checked first. Ties are broken at random, over 200 draws.

| | Ranking |
|---|---|
| R | random: the expected number, which is the share of errors times the number checked |
| V | how far the shares of versions 3 and 4 are apart |
| M | how near the share of the map itself is to one half |
| B | how much a model on monthly Sentinel-2, trained on the survey, disagrees with the map |
| D | the same with TESSERA v1.1, 2021 and 2022 together |
| D21, D22 | the same with one year |
| BD | the mean of the ranks of B and D |
| P | the same with the position alone |
| C | the same with TESSERA trained on the map, without the survey |

A model gives the chance p that a field is cropped, with equal weight for both classes. Its disagreement is p where the map says fallow and 1 - p where the map says cropped. All models are the logistic regression of `compare.py`, with its choice of the penalty inside the training fields.

**Held out:** squares of 20 km, in five folds. Fields within 5 km of a field that is scored are not used for training. A model is trained in one region. In a second table it is trained in the three other regions. If a fold leaves fewer than 10 training fields of a class, the ranking gives its fields no number, they count as ties, and the table says how many there are.

## The question that decides

In Uttar Pradesh, among the first 250 fields: does D find more errors than B? The difference has a 95% interval from 2,000 draws of 20 km squares.

- The interval is above 0: TESSERA finds errors that a plain Sentinel series does not.
- It is below 0: the plain series is better.
- It holds 0: this survey does not tell them apart. We say so, and do not look for a region or a number of fields where it does.

Beside it, D is compared with R, V and P in the same way. If D is not above P, we do not say that TESSERA sees the season. All other numbers are descriptions without a claim.

## What it cannot show

- The accuracy of the map over an area, as the way in which fields were chosen is not known.
- That TESSERA sees rabi 2021-22 and not the usual use of a field: no other winter was surveyed.
- Anything about ponds or change.
- An error can be one of the survey. The first 20 fields of D in each region are to be looked at by a person who does not know the ranking, if KC finds one. That is not part of the result.

## Changes after the first run

None to the scores above. `stronger.py` was added after the first run, because B had fewer inputs than D. It is exploratory.
