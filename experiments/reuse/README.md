# How much of a second pipeline comes from the library?

Written on 27 December 2026 before any of the second pipeline was built, except its definition ([change_spec.ml](../../native/change/change_spec.ml)).

The first pipeline goes from land cover to crops, runoff, balance and drought. The second is change of land cover: CoRE Stack's `computing/change_detection`, which compares the first three years with the last three and gives areas for six themes. It shares the maps, the class codes, the watersheds, the years and the areas with the first. New is the choice of one class for three years and the codes of change.

## What is measured

Lines without blanks and comments, for each file that the second pipeline needs, in five kinds: definition, law, proved code, unproved code around it, and tests. Each file is either *from the library, unchanged*, *from the library, changed* or *new*. The generated retention table is not counted, and the second pipeline does not use it. A library file counts only if the build of the second pipeline compiles it. We also list which definitions and theorems of the library are used by name, and the working time.

## Predictions

1. The areas (`areas/zone.ml`, `laws.ml`, `kernel.ml`, `table.ml`) are used without a changed line, with codes of change in place of classes of land.
2. More than half of the proved lines (definition, law and proved code) come from the library, unchanged.
3. The dates give nothing: the periods are whole years, so the calendar is not needed.
4. The new proofs take less than a day.
5. At least one confirmed fault in this pipeline is in a part that the library does not cover.

The first pipeline was built by the same author and tools as the second, and we chose the second because it shares much. So the result says what is possible, not what is usual. For the usual case, a separate survey estimates for each area of CoRE Stack which blocks it would take from the library.
