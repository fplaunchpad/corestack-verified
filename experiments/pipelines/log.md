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
