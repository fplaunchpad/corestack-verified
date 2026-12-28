# What happens to a specification library as it meets new pipelines?

The plan is finished: [results](results.md).

A plan, written on 27 December 2026 before any of these pipelines was started. Draft, for KC to check. Once agreed, it is committed and not changed; departures are listed at the end.

Three pipelines are proved: the first one (land cover to drought), [change of land cover](../reuse/README.md) and [land cover on terrain](../reuse/terrain.md). The second and third reused 36% of their proved lines, after predictions of more than 50% and at least 60%. In both, reviewers found contracts that were proved and too weak. Both results came from work that was not planned to measure them. This plan does five more, in one way.

## Questions

1. **Reuse.** Does the share of reused lines rise as the library grows, or does it stay near a third?
2. **Composition.** How much of the new work states a rule, and how much puts proved parts together?
3. **Weak contracts.** Which kinds of weak contract do reviewers find in code that is already proved? Do the kinds repeat?
4. **Checklist.** Does a list of the known kinds, given to the author, remove holes before a reviewer sees them?
5. **Faults.** Does defining a pipeline find faults in CoRE Stack that reading all of the code had missed?

The third and fourth are the ones that we expect to matter outside this project.

## The five pipelines

They were chosen to differ in what they calculate, from the [survey](../reuse/survey.md).

| | Pipeline | What is new in it | CoRE Stack code that we can run |
|---|---|---|---|
| A | Water areas by season, and their report figures | seasons, area that is wet at least once, size classes | partly, the areas are Earth Engine only |
| B | Indicators of the reports, with trends | means over present years, Mann-Kendall, Sen's slope | yes |
| C | Water bodies, villages and census | joins by key, overlaps of polygons, no pixels | yes |
| D | Risk of deforestation | density by class, totals that have to be kept | yes |
| E | Suitability for plantations | weighted scores, ordered limits | no, Earth Engine only |

The boundary of each, with the catalogue entries that it covers, is fixed before its predictions. Steps that reduce satellite images or apply a classifier are taken as given. So are the overlaps of polygons in C.

**Order.** Drawn by lot, once this plan is agreed: `python3 -c "import random; print(random.Random(20261227).sample('ABCDE', 5))"`. Later pipelines gain from a larger library and also from better briefs. The lot does not remove that, but it keeps us from putting the easy ones last.

**Before the first one:** check that inputs for Chintamani exist for all five. A pipeline without inputs is replaced by soil health, then by CLART, before the lot is drawn.

## Steps for each pipeline

One pipeline at a time, as each may add to the library that the next one uses. Every role is a separate agent that sees only what is listed.

1. **Freeze.** Tag the library. Nobody changes it until step 8.
2. **Predict.** Before any proof: the share of reused lines, which blocks fit, the lines of each kind, the number of holes. Commit this.
3. **Second program.** Written from the rule in words, by an agent that never sees the proof.
4. **Prove, version 1.** The author gets the rule and the library, and not the checklist. The author plants mistakes as before. Version 1 is saved.
5. **Two things from version 1, neither seeing the other.**
   - Reviewer 1 attacks version 1.
   - The author gets the checklist and makes version 2.
6. **Attack version 2.** Reviewer 2 gets version 2. Reviewer 1's changes are also run on version 2.
7. **Repair.** Version 3 has the fixes for both reviews. All accepted changes go into `breaks.py`.
8. **Count, then grow.** Count the lines. After that, blocks may move into the library, each with a reason and a review.

**The brief for the reviewers** is the same text for both, and does not say which version they have. Each writes 40 changes before opening `breaks.py`: 20 in the code alone, 20 in the definition and the code together. For each: the patch, whether it compiles, and an input with a wrong result. More changes are welcome and counted apart.

**How much do reviewers miss?** Before step 5, a third agent weakens five contracts in the copy for reviewer 1, and five others in the copy for reviewer 2. The brief says that this may have happened. The share they find is our estimate of what they miss. These holes are counted apart, and are never in the version that is kept.

## The checklist

Kinds that reviews of the first three pipelines and of the map builder found. A hole that fits none is "other", and a new kind joins the list only after the fifth pipeline.

| Kind | Example |
|---|---|
| Refuses everything | the program may reject all input and still meets its contract |
| Empty after a refusal | when one stage refuses, the contract says nothing about the others |
| Same mistake twice | definition and code are wrong in the same way, and every law uses the definition |
| One direction | the contract says when a flag may be set, and not when it must be |
| Length or outside | nothing is said about the length of a result, or about places outside the area |
| Empty hypothesis | the caller can choose an argument that makes the condition useless |
| Claims too much | a flag or a comment says more than the theorem |
| Unlinked argument | two arguments have to belong together, and nothing checks it |

## What is counted

`experiments/pipelines/pipelines.csv` has a line for each pipeline and version, and `holes.csv` a line for each change that was tried.

- **Reuse.** Lines by `experiments/reuse/count.py`, in three ways: every file that the build compiles, only the items used by name, and only what was in the library before the first of the five. The first is the main figure, since it is the one we have for the earlier pipelines.
- **Composition.** Every new item (a definition, law or function) gets one label: *rule* (what this pipeline calculates), *composition* (puts proved parts together, or carries a fact between them), *contract* (what is accepted, refused and returned), or *general* (could be in the library). Two agents label without seeing each other. We report how often they agree, and use the labels only if that is at least 80% of the lines.
- **Holes.** For each change: kind, code alone or both, accepted or rejected, and the version. Two holes with the same cause count once, and both numbers are given.
- **Faults.** New ones in CoRE Stack that a run confirms, and whether [the reading](../../reference/findings/README.md) had them.
- **Cost.** Tokens and time of each role.

## Predictions

| Question | Prediction | It is wrong if |
|---|---|---|
| Reuse | between 25 and 45% in at least four of the five, with no steady rise | two or more are outside |
| Composition | *composition* and *contract* together are more than half of the new lines in at least four | fewer than four |
| Weak contracts | at least 80% of the holes fit the eight kinds, and *same mistake twice* is the most frequent | either fails |
| Checklist | version 2 rejects at least half of the changes that version 1 accepted | fewer than half, over all five |
| Faults | at least one new fault in at least three | fewer than three |

**When to stop.** After the third, we look only at whether the work can be done as planned, and not at the predictions. After the fifth, if the reuse still changes by more than 10 points from one to the next, five were too few to say what is usual, and we say so.

## What this cannot show

- All five are from one system, and one rule-writer drafts them. Another system would be the real test of the library.
- Authors and reviewers are the same model and may miss the same things. The planted holes measure this only for the kinds that we thought of. A person who reviews one of the five with the same brief would tell more.
- Version 2 is made with more work than version 1. A gain from the checklist is a gain from the checklist and a second look, together. To tell them apart, in two of the five, chosen by lot, the author first takes a second look without the list, and that version is attacked by reviewer 1's changes as well.
- Lines are a poor measure of effort, and they depend on style. Tokens and time are given beside them.
- Every pipeline starts from CoRE Stack's code, so an error in the science shows nowhere.

## Cost

Land cover on terrain took about 1 hour 20 minutes from the first brief to the commit, with up to six agents at once. Its rule had been drafted before. This plan adds a version, a labelling and planted holes to each pipeline. A time for all five would be a guess before the first is done.

## Departures

- Pipeline D starts while version 3 of B is being made. The library is the one that B had, so D does not gain from B.
- The second look at D without the checklist is taken by another agent and after version 3, because the author had the list by then.
- The labels for composition are given to the items of version 1, and not of the last version.
