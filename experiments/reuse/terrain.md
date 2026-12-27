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
