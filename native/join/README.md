# The stages joined

From the land, rain and weather of a watershed to its runoff, water balance, crops and drought in one program, with the steps between the stages proved as well. The [page](../web/README.md) runs the same code in WebAssembly.

```
make -C native join-test      # build, compare with the page's figures, then with a second program on random input
make -C native join-breaks    # 48 wrong joins, each has to be rejected
```

| File | What it has |
|---|---|
| `join_spec.ml` | Dates, class and soil codes, units, the runoff of each day from the raw land, the balance |
| `season_spec.ml` | Class areas to crop years, sown and usual land, the weeks and windows of a season |
| `join_laws.ml`, `join_kernel.ml` | Seasons follow each other; the runoff of a series of days |
| `water_join.ml` | `water`: land, rain and evapotranspiration to runoff and balance |
| `season_join.ml` | `crops` and `drought`: class areas and weather to crops and drought |
| `second.py`, `random_cases.py` | A second program, written from the descriptions by a reviewer, and made-up watersheds with missing data to compare on |
| `join_entry.ml` | The same functions for flat arrays, with the place of every figure proved. The page calls these |
| `run.ml` | Reads the arrays of [reference/inputs](../../reference/inputs/README.md) and runs all watersheds, in several processes |

## What is proved

When an answer is accepted:

- The input was good: every array has its full length and every number is in range or marked missing (`good_water`, `good_areas`, `good_weather`). Empty or damaged weather is refused, not reported as no drought.
- Each missing day of the runoff is -1 in the answer.
- The runoff of each day is the mean over the land with data (`no_data` gives the land left out, for each year), each part with the retention that its class in that season, soil code and gradient have in the table. The land is that of the hydrological year and season that hold the day. The five days before it are those of the whole series, also across the start of a season.
- Day `k` of the balance is day `k` from 1 July 2017, for rain and for runoff, and the periods are those that `Balance_spec` defines for exactly these two series. A program that swaps rain and runoff is rejected.
- Each crop year has the areas of the right classes, and drought gets the kharif land that crops report, missing in the same years, over the mean of the first eight years. So one pixel without data in one of these years makes the usual area missing for every season, and then no week can be severe. The pipelines that have pixels compare the land that has data in all the years instead ([AREA_SOWN.md](../source/AREA_SOWN.md)). This program has only the areas of classes, from which that land cannot be worked out. Without a missing pixel both rules give the same figures (`as_in_join` in [`../whole/pixel_laws.ml`](../whole/pixel_laws.ml)).
- Each week and window of a season comes from its own place in the yearly arrays, and the units are changed as stated. Rounding the rain index down does not move it over the limit of -1.5.

Lean: the starts of the seasons are 1 July, 1 November and 1 March of the Gregorian calendar, for the hydrological years 2017 to 2097 ([JoinDates.lean](../../spec/Envspec/JoinDates.lean)). The formula is kept equal by hand.

Arrays are filled by library code about which nothing is proved, and then compared place by place with their definition by proved code. If they differed, the answer would be a refusal.

## What is not proved

- That the codes mean what the comments say, and that the choices are right: cropland without a crop counts as shrub, soils with high ground water as drained, land without a soil code as D. These are the definition.
- That the land parts and the class areas describe the same map. `check_chain.py` compares them, and [`whole/`](../whole/README.md) proves it by making both from the same pixels.
- `run.ml`, which reads the files, picks the numbers of a watershed, adds up its class areas and writes the answer.
- What JavaScript does for the page: it takes the numbers of a watershed out of the arrays and names the columns of the answer ([list](../web/README.md)).
- That good input is always accepted. In the tests nothing is refused. A watershed over 200 km2 is.
- That week 19 is the first week of the season. A change to both the definition and the code would pass. The second program is the check on it.

## Tests

- Chintamani, 114 watersheds, 2017 to 2025: 1,283,526 figures, none differs from the page's. The page runs the same proved code, so this tests the two ways of compiling it. The independent check is `check_chain.py` in [web](../web/README.md). Chintamani has no missing data.
- 60 random inputs with 321 watersheds: 1,809,090 figures against the second program, 343,325 of them missing. None differs.

The second program found one mistake in an earlier definition: a year without any mapped land counted as a year in which nothing was sown, and could raise a drought class.

## Speed

Chintamani, runoff with both choices for water, balance, crops and nine years of drought, on a Mac mini (M4 Pro, 8 fast and 4 slow cores). Middle of three runs. Reading takes 0.02 s more.

| Processes | Seconds for 114 watersheds | Times as fast |
|---|---|---|
| 1 | 5.22 | 1 |
| 2 | 2.65 | 2.0 |
| 4 | 1.36 | 3.9 |
| 8 | 0.69 | 7.6 |
| 12 | 0.56 | 9.3 |

From 4 processes on, the watersheds were run four times over and the time divided by four. Nothing else was busy on the machine.

These are processes because `Domain.spawn` fails in this build of the compiler, also in a program of three lines. A watershed has 841 parts of land on average, but only about 243 that differ in what they retain. They are not merged, as no proof says that merging keeps the runoff.
