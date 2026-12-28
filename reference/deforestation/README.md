# Risk of deforestation: a second program, and the project's code

From the forest maps of three years to the area that each forest pixel is expected to lose. `second.py` is the rule of [`rule.md`](../../experiments/pipelines/D/rule.md) in whole numbers, written from its words before anything else about the pipeline was read. 27 December 2026; project code at d5cdc25d. Everything here is a test, not a proof.

## Results

The district is Chik Ballapur: 12,081,836 pixels of 25 m, 6,789,131 of them inside.

| What | Against what | Result |
|---|---|---|
| `second.py` | the 30 worked examples of the rule, and the limits of the classes for `N` = 137 | no difference |
| `second.py` | the definitions, pixel by pixel, on 4,083 made-up inputs | no difference. All 25 branches are reached; 39 inputs are refused with status 1, each one step outside section 2 |
| the densities alone | the defining equation, on 1,500 made-up lists of regions with amounts at, just below and just above each limit | no difference |
| the same for the largest input | 16,777,216 pixels, 30,000 regions, 346 of them full | no difference |
| the three real inputs | the definitions, counted again | no difference |
| the real inputs from `inputs.py` | the raw maps and the outline, read in another way | no difference in any pixel |
| `second.py`, years 2010, 2015, 2020 | the project's functions | the same `N`, classes and tables; densities equal to single precision |
| the same with six divisions | the project's functions | the same |
| `second.py`, years 2005, 2010, 2015 | the project's functions | the same `N`. The classes at the edge differ, by issue 202 alone |
| `second.py`, 616 made-up lists of pixels | the project's functions | 243 equal, 88 without a threshold on both sides, 285 differ. Every difference is a known fault |

**The defining equation.** The rule spreads `T` so that `min(P, x × rate)` adds up to `T`. `cases.py` does not work out a density. It takes the densities of `second.py` and asks, in exact fractions, whether there is one `x` that gives the sum `T` and, rounded down, each of these densities. The exact densities are unique, so only the right answer passes.

**The differences for 2005.** 57,188 pixels of the test and 59,582 of the application are in another class. 341.9 of 6,846 ha and 43.9 of 887.5 ha lie elsewhere. When the classes from 25 to 29 are read again as distances, as issue 202 says, the rule gives the tables and maps of the code. So nothing else differs.

**The made-up lists.** `published.py` has the known faults as changes to single steps of the rule: 202 (classes read again), 984 (end of a bin), 237 (a class without a rate), 983 (at most four rounds), and the map without numbers, which has no issue. A change is made only where the fault can matter, so it cannot hide a mistake of `second.py`. With all five the rule gives what the code gives on every list. Each fault is also met alone, where it explains the whole difference.

**The project's area check** reads the map of the application (issue 202): 691 ha against 6,846 ha seen, and 464 ha against 5,698 ha. The map of the test has the area that was seen.

**A map without numbers also in the application.** `faults.md` (5) says that this cannot happen there. It can: losses at 25 and 55 m, and the only forest left at 1,000 m, where nothing was lost. No pixel that can lose forest has a rate above 0, so `AllocationTool.py:270` divides by 0, and `execute_workflow_vp` writes a map of NaN without a message. The rule refuses (status 4). It is the first line of `published.py`.

## Files

| | |
|---|---|
| `second.py` | the rule. Run alone, it reads a file of cases and prints the results; both formats are described in it |
| `examples.py` | the 30 examples |
| `inputs.py` | makes the real inputs: `2005.txt`, `2010.txt` and `altered.txt` |
| `check_inputs.py` | checks them with its own formulas for the projection, shapely for the outline and a search tree for the distances |
| `cases.py` | made-up inputs and the definitions. Leaves `cases.txt` and `cases.out` for another program |
| `project.py` | runs the project's functions from the checkout |
| `against_proof.py` | compares `second.py` with the proved program of [native/deforestation](../../native/deforestation/README.md): 3,083 made-up inputs and the three real ones agree in every result |
| `published.py` | compares with them. No layer of this calculation is published |
| `breaks.py` | 48 mistakes planted in copies: 34 in the rule, 6 in the inputs, 8 in the comparison. All are caught |

**What the district lacks** is in `altered.txt`: the real map with six divisions, land cover that is not known in a block of each year, a class without a rate, a class without a rate in one division only, `gap` 1, and `ahead` 40, with which 11 of 84 regions of the application are full. The smaller cases of `cases.txt` have the rest.

    D=native/build/deforestation-data          # git-ignored, 1.6 GB
    .tools/venv/bin/python reference/deforestation/examples.py
    .tools/venv/bin/python reference/deforestation/breaks.py second
    PY=...                                     # a Python with rasterio, scipy, pandas and shapely
    $PY reference/deforestation/inputs.py native/build/pipelines/D $D
    $PY reference/deforestation/check_inputs.py native/build/pipelines/D $D
    .tools/venv/bin/python reference/deforestation/cases.py $D
    .tools/venv/bin/python reference/deforestation/cases.py --maps $D/2005.txt $D/2010.txt $D/altered.txt
    $PY reference/deforestation/published.py $D
    $PY reference/deforestation/breaks.py published
    $PY reference/deforestation/breaks.py inputs native/build/pipelines/D

Each takes less than a minute on an idle machine, except `published.py` (about 1 minute) and the last (about 90 s).

## What this cannot show

- **GDAL is a stand-in.** `project.py` replaces `osgeo.gdal` with a small reader and writer on rasterio, and Earth Engine, folium and geemap with empty modules. The project's own code is unchanged, but a fault that needs the real GDAL would not be seen.
- **The export was not run.** Which classes are forest, that nothing outside the district is, and that a pixel belongs to the district when its centre does, are the same assumptions on both sides.
- **The move to 25 m** is done with rasterio on both sides. `check_inputs.py` checks it with formulas of its own.
- **Not known** has no counterpart in the code, and neither have `gap` 0 and 1 and `ahead` other than 1. Only the definitions check them. Losses outside the district were not tried with the code.
- **The definitions and `second.py` have one author** and one reading of the words. A misreading would be in both, unless an example or the project's code shows it.
- Whether the rule is good science, and whether a distance or a map of land cover is right.

## Where the words left something open

| Words | Read as |
|---|---|
| Status 3 and `T` = 0 | A region without a rate refuses the stage even if there is nothing to spread. "The first that applies" |
| A stage with no regions, and an empty fitted table | Status 0 or 4 by `T`. No region lacks a rate |
| No pixel inside at all | Allowed: status 2 |
| The range of the years | Any whole numbers. Only their order and `T3 - T1` are limited |
| A distance where the state is not known, and everything but `inside` outside | Never read, so any value passes, however large |
| The class from which a rate comes, for steps 1 and 2 | The class itself |
| A division outside | Not read. A division counts only for pixels inside |
