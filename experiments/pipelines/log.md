# Log

What was done under the [plan](README.md), in order. Times are in IST.

## 27 December 2026

- **Inputs.** All five pipelines have inputs for Chintamani, so none is replaced. This is a check that they exist, not that they are right.

  | | Published layers, one feature read | Earth Engine, metadata only | Missing |
  |---|---|---|---|
  | A | water bodies (2,676) | | |
  | B | wells, cropping intensity, drought, NDVI of crops and trees (114 watersheds each) | | |
  | C | water bodies, villages (443), employment works (84,891) | | rivers and canals under the names that we tried, so the type of a water body is left out |
  | D | | district boundaries, yearly land cover GLC-FCS30D | |
  | E | | 20 maps, roads, land cover | |

- **Order**, by the command in the plan: A, E, C, B, D.
- **Second look without the list** in two of the five, by `random.Random('second look 20261227').sample('ABCDE', 2)`: D and A.
- **Library frozen** for A at the tag `library-A`. The block that builds one map from several stays out of it, and can be proposed in step 8.
- **Downloaded**, with KC's approval, to the git-ignored `native/build/pipelines/`: eight published layers (45 MB) and, from Earth Engine, 20 maps and the roads around Chintamani (24 MB) and the district with its land cover in 2005, 2010, 2015 and 2020 (4 MB). `sources.tsv` there has the address and checksum of each. The employment works were fetched without the names of observers and the links to photographs.
- **Rules in words for all five** are written at the same time, before the first proof. The plan does not say when the rules are written. Boundaries and rules are then fixed without knowing how the earlier proofs went. The proofs stay one after another.
- **A, rule** written and read against the source. In a trial in Python it gives the published areas for 2,652 of 2,676 bodies, and the project's own figures for the 93 watersheds that have no body cut at the edge. The four choices that change the calculation are arguments, so nothing waits for an answer.
- **A, predictions** committed before the proof.
- **What the author sees:** the rule, the boundary, `native/library` and `native/areas`. Not the checklist, the plan, or the other pipelines, as their later versions show what reviewers had found.
- **A, faults from writing the rule:** #970 to #973, each run again on revision `800ff992`. #972 and #973 have fixes (#974, #975). The rule found them, before any proof.
- **A, version 1 and the second program** started, by two agents that do not see each other's work.
