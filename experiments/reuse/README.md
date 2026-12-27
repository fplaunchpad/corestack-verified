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

## Results

Measured on 27 December 2026 with `count.py`, after two reviews and their fixes.

| | Definition | Law | Proved code | All proved | Unproved | Test |
|---|---|---|---|---|---|---|
| From the library, unchanged | 48 | 147 | 148 | 343 | 386 | 0 |
| New | 131 | 320 | 157 | 608 | 99 | 217 |

From the library are the four files of `areas/` with `table.mli`, and `bounds.ml`. The unproved lines from the library are `input.ml` and the readers. `vendor/` and `inflate.c` are not counted.

1. **Held.** The files of `areas/` are used without a changed line. But only `zone.ml`, `laws.ml` and `kernel.ml` do any work: `table.ml` is compiled and never runs.
2. **Failed.** 36% of the proved lines come from the library, not more than half. Of the new lines, more than half are laws, and most of the new code builds one map of codes from six maps.
3. **Held.** No date is used.
4. **Held.** It was built and reviewed within a day, by model agents.
5. **Not decided by a count.** The faults that we confirmed here are in the published layers and in the report ([reference/change](../../reference/change/README.md)), which are outside both the library and the new code.

49 of the new unproved lines are a copy of `areas/run.ml`, which is a program and cannot be linked.

**What would raise the share.** A general block that builds one map of codes from several maps, by a rule that the caller gives, was tried on both pipelines that need it. The new lines for the zone of changes fell from 165 to 31. The joined first pipeline gained nothing. The block itself has 187 lines and 171 more for the laws about areas, so it pays only from a third use on. It has been reviewed since, and is not in the library.

The third pipeline, land cover on terrain, has its [own predictions and results](terrain.md#results): 36% again, after two reviews.

The first pipeline was built by the same author and tools as the second, and we chose the second because it shares much. So the result says what is possible, not what is usual. For the usual case, a separate survey estimates for each area of CoRE Stack which blocks it would take from the library.
