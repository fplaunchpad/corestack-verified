# When the solver gives up, nothing is refused

29 December 2026. Our scripts plant mistakes in a proof and count one as found when Vox rejects the changed files. Some counted a rejection too when the solver had only reached its limit: "returned unknown: canceled", "exceeded its resource limit", "timed out". That says that a proof was not found. It does not say that a law refuses the mistake. A build is not affected: it fails when the solver gives up.

We noticed it on x86_64 Linux, where the solver gave up at two heavy steps of the line fits. There 19 mistakes were counted as found for this reason, and 8 harmless changes were rejected. The two steps are now many small ones.

Then we ran the planted mistakes of finished proofs again on Linux and counted. Those that only a limit had found were looked at one by one on the Mac, in this order:

1. The changed files are compiled one after the other. A file that is rejected is noted, then taken on trust, so that the later ones are looked at as well ([later.py](later.py)). If one is rejected with a counterexample, the mistake is refused.
2. Else all laws are taken on trust with the mistake in place, and Vox has to derive a contradiction from them in one concrete case ([contra.py](contra.py), [contra2.py](contra2.py)). If it can, no proof of these laws exists. The same derivation has to fail without the mistake.

| Proof | Found by a proof | Of them by a limit alone | What refuses these |
|---|---|---|---|
| shapes | the kind SHARED, among 223 of all kinds | 6 | 4 a law, 2 the equations of the words |
| farm_crops | 158 | 3 | a law |
| drought_layers | 155 | 3 | a contradiction |
| report_indicators | 156 | 1 | a contradiction: 2 / 3 without rounding is 0, and the law asks for 1 |
| village_texts | 165 | 1 | a law |
| dry_weeks 194, village_records 107, grids 192, farm_water 127, places 191, sites 108, recharge 73, village_indicators 129 | 1,121 | 0 | |

So each of the 14 is refused, and no count changes. For the proofs that ran only on the Mac the logs were not kept, so nothing is known of them: the first three pipelines and the five of [experiments/pipelines](../../../pipelines/README.md), trees, zones, overlaps, hazards, judged, near, onset, forest_maps, land_cover_years, water_use, wells and class_areas.

The run also showed that three pairs of mistakes in dry_weeks had one folder, as the sign in "SPI at -1,000" was lost in its name. Two of them at a time deleted each other's files. [clash2.py](clash2.py) looks for this in every script and found no other.

A step that gives up on one machine can hold on another, and the cost of one step changed between equal runs. Since then a script for planted mistakes has to report such a case apart, as `GAVE UP`, and count it as not as it should be.

## Steps that hold only sometimes

30 December 2026. A full rerun of the shapes ended with three mistakes rejected for another reason: a step of the proof itself had reached the limit, in a build where nothing near it was changed. So each law file of the finished proofs is compiled ten times on x86_64 Linux, with the solver and beside the built files.

| Proof | Step | Failed before | After |
|---|---|---|---|
| shapes | `taken_out` in side_laws.ml | 2 of 10 | 0 of 30 |
| farm_crops | `leaning` in meaning_laws.ml | 4 of 26 | 0 of 48 |
| grids | `mean_lines` in area_laws.ml | 2 of 70 | 0 of 60 |

The other law files never failed in ten runs: those of drought_layers, dry_weeks, farm_water, image_areas, image_fits, image_labels, image_scores, image_values, places, recharge, report_indicators, sites, village_indicators, village_records, village_texts, whole, join, completions and native/source/drought. The proofs that ran only on the Mac were not looked at.

The three are identities between polynomials of six or more letters, with `()` as their proof. They are now several identities of few letters. No statement has changed. On the Mac they never failed. The ten runs find a step that fails once in five with 89 in 100, and one that fails once in a hundred with 10 in 100.
