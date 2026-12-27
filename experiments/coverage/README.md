# Covering all of the science

KC set the goal on 27 December 2026: every scientific calculation of CoRE Stack. There are 351 in the [catalogue](../../reference/catalogue/README.md). [cover.csv](cover.csv) has a line for each, written by [cover.py](cover.py).

| Status | 27 December 2026 | Meaning |
|---|---|---|
| Proved | 36 | in Vox, from the inputs to the result |
| Planned | 49 | in one of the [five pipelines](../pipelines/README.md) |
| Open | 218 | can be proved with what we know, not started |
| Outside | 48 | reduces satellite images in Earth Engine, or applies a trained classifier or a statistics library |

The catalogue was made by model agents, and entries that describe the same shared code are counted apart. So the number is a measure of progress and not an exact size.

## When is an entry covered?

1. **Proved.** The rule is in words and in Vox, the code is proved to follow it, a second program agrees, two reviewers have attacked it, and the results are compared with CoRE Stack where its code can be run.
2. **Outside entries** get what can be had, and are counted apart:
   - the rule in words and in Lean, and a proved program for it that takes the images as input, where that is only a median, a sum or a count over dates;
   - for a classifier, a proof that the trees are evaluated and the votes counted as stated. Whether the classes are right is a question for ground truth, and no proof gives it;
   - a comparison with Earth Engine on samples. What Google runs is not proved.

So "100%" means that all 351 have a stated rule, and that all which we can run ourselves are proved.

## Order

The five pipelines come first, under their plan and with the library frozen for each. The 218 open entries follow in groups by area. What the five show about reuse decides whether these groups keep the full plan, with two versions and planted holes, or a shorter one: rule, proof, second program, two reviewers.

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
