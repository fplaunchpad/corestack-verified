# Predictions for a third pipeline: land cover on terrain

Written on 27 December 2026, before any proof. The rule is drafted in [terrain_draft.txt](terrain_draft.txt). In plain OCaml it gives the published label for all 114 watersheds of Chintamani, for terrain, for plains and for slopes. It is not checked by Vox.

The pipeline takes a map of landforms and three years of land cover. It labels the terrain of a watershed, and the land cover on its plains and slopes, by the nearest of some fixed centres.

| Step | Block | Prediction |
|---|---|---|
| Area of each landform, and of each group of land on plains and slopes | `native/areas` | unchanged |
| Landform to kind, class to group | code tables | unchanged, new tables |
| One class for three years | most frequent value | unchanged |
| Shares | share of a part | unchanged |
| Nearest centre | best by score | unchanged. The squared distance is new |
| Code of a pixel from a landform and three years, and its rows | none | new, and the largest proof |
| Landforms from elevation, moving 30 m landforms to the 10 m map, choice of the zone | none | taken as given |

1. `native/areas` is used without a changed line, for both maps.
2. The other blocks need no changed line. If one does, it is the best by score, for the size of the distance.
3. At least 60% of the proved lines come from the library, unchanged.
4. New: 60 to 90 lines of definition, 60 to 120 of laws, 120 to 200 of proved code, without the table of zones.
5. More than half of the new proved code builds the rows of codes. If so, "several maps to one code" is the next block to make.
6. All published labels of Chintamani are reproduced. Where they are not elsewhere, the cause is a tie, a year or a zone, and not arithmetic.

The general blocks were being written when these predictions were made, and their names had been read, but not their proofs.

## Results

Measured on 27 December 2026 with `count.py`. The pipeline is in [native/terrain](../../native/terrain/README.md). The predictions above were not changed.

| Proved lines | Definition | Law | Code | All | Reused |
|---|---|---|---|---|---|
| Reused, unchanged | 156 | 457 | 301 | 914 | |
| New, first version | 231 | 408 | 520 | 1,159 | 44% |
| New, with the slack and a choice for land without a class | 268 | 462 | 568 | 1,298 | 41% |
| New, after two reviews | 343 | 690 | 577 | 1,610 | 36% |

Reused are `native/areas` (285 lines), six files of `native/library` (511) and `runoff/arith.ml` (118) of the first pipeline. The slack and the choice were asked for while the work was running.

1. **Held.** `native/areas` is used without a changed line. `table.ml` is compiled and does no work.
2. **Held.** No other block needed a change. But the library has no product of two variables, so that came from the first pipeline.
3. **Failed.** 36 to 44%, not 60%.
4. **Failed.** The new lines are more than twice the upper limits, already in the first version.
5. **Failed.** The rows of codes take about a fifth of the new code.
6. **Held for the labels.** All 114 terrain labels, 114 plains labels and 5 slopes labels of Chintamani are the published ones. This is a test.

**How to compare this with the 36% of the second pipeline.** The rule of counting is the same: a file counts when the build compiles it. The second pipeline had only `native/areas` and `bounds.ml`, and this one also had the general blocks. A reviewer counted only the definitions and laws that are used by name, and got about 27% for the version before the reviews. After its own reviews, the second pipeline has 36%, and so has this one.

**What the new lines are.** The blocks fitted. What they do not give is the way they are put together: which area goes to which share, several shares of one whole, and one contract from the maps to the labels. The reviews added 312 lines, most of them laws, and they are about this as well. We did not count such lines apart from the rule itself, and the next pipeline should.

**What the reviews found.** The first version rejected all 71 mistakes that its author had planted. A reviewer who had not seen that list tried 61 changes, and 32 were accepted.

- 29 were made in the definition and the code together, so the two still agreed. Laws that say the same in other words reject them.
- 3 let the program refuse or stop on every input. The contract did not say when it may.
- A label of plains or slopes was called safe from rounding although the terrain label, which decides whether there is one, was not.
- Tests could not fail: with a least area of 0 ha, the comparison on real maps showed no difference.

No reviewer found a wrong label or share. All of this is fixed, and the accepted changes are among the 115 that `breaks.py` rejects.
