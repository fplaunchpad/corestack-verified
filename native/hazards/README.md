# Rain, fire, wind and drought in a forest

The [rule](../../experiments/coverage/hazards/rule.md) in Vox, with all arguments: the pixel (steps 1 to 7), the areas of a watershed (step 8), rain minus evapotranspiration (section 7) and the fire figures (section 8). These are entries 164, 169, 172, 173, 176 to 181 and 204 of the catalogue.

```
native/hazards/build.sh            # proves everything, links the runner and tests it, about 25 s
python3 native/hazards/breaks.py   # 145 deliberate mistakes, about 6 min
```

## Input and output

All numbers are decimal and whole, with blanks between them. -1,000,000,000,000 is missing. A list is its length and then its values.

`native/build/hazards/run answers IN OUT` writes one line for each line of IN.

| Line | Answer |
|---|---|
| `1 way edge spread start stop end reach fill latest always least`, then the lists `index`, `tree`, `green` | z of each year; for the years to `end` 1 for forest or 0; length, first and last year of the forest period; baseline and c; for each year to `end` state, resistance, resilience and both classes; the two mean classes. These are Y + 6 · `end` + 7 numbers |
| `2 N`, then the lists rain and PET | the balance of each month |
| `3 blank`, then the lists FRP and days | mean, largest, days |

`run areas IN OUT` adds up a map. The first line of IN is `W end`. Each other line is a pixel: `watershed area`, and then either `1` with the arguments and lists of a pixel as above, or `0 n` with state, resistance class and resilience class of each of n years. OUT has a line for each watershed and year, in this order: both numbers, the area of resistance classes 1 to 4, of resilience classes 1 to 5, and of states 0 to 4, in m².

A line that is refused gets `refused WHY`. A map with a refused line gives only `refused LINE WHY`, for the first such line, counted from 1.

| Why | |
|---|---|
| 1, 2 | a word that is no whole number; numbers in none of these formats, also an empty line |
| 3 to 18 | Y, length of `tree`, length of `green`, `way`, `edge`, `spread`, `start` or `stop`, `end`, `reach`, `fill`, `latest`, `always`, `least`, a value of `index`, of `tree`, of `green` |
| 20 to 25 | first line of a map, watershed, area, another last year, more than 10^18 cm² up to this line, a state and classes that do not go together |
| 30 to 34 | N, length of rain, length of PET, a value of rain, of PET |
| 40 to 44 | number of years, length of days, `blank`, a value of FRP, of days |

The program prints `done` and ends with 0, also when lines were refused. It ends with 3 when a file cannot be read or written, also for want of room; OUT can then be there in part. It ends with 1 for other words.

## Files

| | |
|---|---|
| [spec.ml](spec.ml), [zscore.ml](zscore.ml), [small_spec.ml](small_spec.ml), [areas_spec.ml](areas_spec.ml), [questions.ml](questions.ml), [text_spec.ml](text_spec.ml) | the definition. For a pixel and the two short rules it is also the code |
| [tree.ml](tree.ml), [areas.ml](areas.ml), [program.ml](program.ml), and the second halves of `zscore.ml` and `digits.ml` | the code of the sums, the root, and reading and writing |
| [plain.ml](plain.ml), [plain_years.ml](plain_years.ml), [plain_areas.ml](plain_areas.ml), the first halves of [told_small.ml](told_small.ml) and [characters.ml](characters.ml) | the second wording |
| the `agree_` and `told_` files, [told.ml](told.ml) | the laws |
| [examples.py](examples.py), [runner_test.py](runner_test.py), [breaks.py](breaks.py) | tests |
| [run.ml](run.ml) | opens files and writes, not proved |

## Proved

**The program gives the definition.** `Program.first` and `Program.next` hand out the output piece by piece. What is still to come is always the piece and what comes after it, there is less of it each time, and the end comes only when nothing is left. `Told.all_pieces`: all pieces together are `Text_spec.output` of the characters of the input. A place can be used once. All proved code is `@ total`: it ends and cannot raise an error or print.

**In other words, for what is written.** The second wording has its limits as numbers and uses the types of the definition.

| Law | What it says |
|---|---|
| `lines_told` | the lines, put behind one another with a line feed between, are the input, and none has a line feed |
| `numbers_told` | the numbers of a line: the text is cut at blanks, and each piece judged alone |
| `answers_told` | answer i stands behind those of the lines before it, and nothing between |
| `line_told` | for every line of `answers`. Refused with 1, or with 2 when no question is written so, or with a reason that holds, with the year of the wrong value, while no reason with a smaller number holds; else no reason holds. The numbers are in the places of the table, and are read back from the characters, with one blank between two |
| `pixel_told` | the figures of a pixel, below |
| `balance_is`, `mean_is`, `largest_is` | sections 7 and 8 |
| `map_told` | the output of `areas`: pixel i is line i + 2, and there is no other; each figure; the order of the lines; or the line that is refused with a reason that holds, where all lines above are accepted. For inputs of up to 10^15 characters |
| `nothing_wrong` | an accepted line of a map has nothing wrong |

**The figures of a pixel** (`pixel_says` in [told_pixel.ml](told_pixel.ml)), for every accepted pixel and every year:

- *z*: compared with every fraction on both sides of the standard deviation, which comes from the differences of each two values and not from D. It is the nearest thousandth, a half up. It is missing exactly when `way` is not 0, the value is missing or all values are equal.
- *event, normal, neither, unknown*: from the sign and square of the distance to the mean.
- *forest and period*: a year is in the period when it is forest and everything after it to `end` is, or with `latest` 1 when after a break there is no forest up to `end`. The first and last year are given by exactly these years.
- *baseline*: count and sum over `start` to `stop`, in numbers without a bound, and the nearest whole number.
- *state, resistance, resilience*: by the case (a gain or loss, above or below a millionth), with 19/20 and 21/20 for the limits of the classes. The four are missing in every other state.
- *mean classes*: from how many years have each class.

**Areas**: each figure is the sum over the pixels of the watershed, rounded a half up, and missing exactly when it has no land. `Parts.add_to_whole`: before rounding the resistance classes add up to state 4, the resilience classes to class 1, and the states to all the land.

## Tested only

- `run.ml` asks to the end and writes each piece once. `runner_test.py` checks exact bytes, exit codes, a missing file, a folder as a file, a file of 4.8 MB and one of 510 MB, a longer old output, unknown words, no room for the output, and a standard output that cannot be written.
- All examples of the rule, a value on both sides of every limit and each value of each argument (157 lines), in `examples.py`. They are run and not proved.
- 20,000 made-up pixels and 60 maps against the rule written once more in Python on fractions. The same author wrote it.
- [against_reference.py](against_reference.py): the built program against [reference/hazards](../../reference/hazards/README.md), which another author wrote from the rule alone. With seeds 1 to 3, 20,000 cases each, no figure differs: about 40,000 pixels, 4,600 fire figures, 2,300 balances and 6,500 maps, and 7,900 refusals. Which reason a refusal names is not compared.
- `breaks.py`: 108 mistakes in the definition, and in the code too where that is apart, are found by the laws; 22 in the code alone by the contract; 15 in `run.ml` by `runner_test.py`. A mistake counts as found when a proof fails, and not when a type does. That a proof fails does not show that the law is false; five changes that are no mistake are accepted.

## Holes that reviews found before

| Kind | Here |
|---|---|
| Refuses everything | `line_told` and `map_told`: a refusal has a reason that holds. `read_back`: every question can be written and is read. The mistake "every pixel is refused" is found |
| Empty after a refusal | lines of `answers` do not depend on one another. One refused line refuses a whole map, and the law says which and why |
| Same mistake twice | the second wording shares no limit, tie, window or table with the definition. The laws about lines do name `Questions.read`, `reply` and `Areas_spec.cells`; `stands`, `words_of`, `reason_holds` and `accepted` tie these to the numbers. For reason 24 the law uses `cells` and `Areas.whole` for the area of the lines above. One author wrote both wordings |
| One direction | refusals, missing values, the period and each class are said both ways |
| Length or outside | the length of each answer, of each line of a map, and which lines and pixels there are |
| Empty hypothesis | `line_told` has none. `map_told` asks for at most 10^15 characters, a year from 1 to 60 and a column from 1 to 14; for a year after `end` it says nothing of figures, as there are none |
| Claims too much | the first reason is proved for `answers`. For a line of a map only that the reason named holds |
| Unlinked argument | with results in place of a pixel (`0 n ...`) nobody checks that they are those of a pixel, only that they can be. Resistance and resilience themselves are not in such a line. The arguments may differ from pixel to pixel, except `end` |
| The runner is not proved | `run.ml`, 14 lines of code: see above. 15 mistakes in it are found by the test |
| May stop or never end | all proved code ends. Time, memory and stack are not proved. The loop in `run.ml` is not proved to end |

## Trusted

Vox and Z3, and the array library of Vox with its view of a string. In this folder there is no trusted step: `build.sh` ends when [trusted.py](../trusted.py) finds one. Characters become numbers in a table written in OCaml (`Text_spec.code`). That the rule is what the team wants, or what the code of CoRE Stack does, was not looked at.

## How the rule was read

- Normal years after `end` but not after `stop` are in the baseline with `always` 1, and cannot be with `always` 0.
- Without a baseline `M` is returned, and c is still the number of years found.
- The next year of `end` is `end` + 1, also when `end` is below Y. z is returned for all Y years.
- An argument out of range is refused also where it has no effect.
- The rule lets any reason be named. The first in the order of the table is, except that a map looks at watershed and area before the pixel, and at reason 2 before all of these. A missing argument, area or watershed is out of range, not missing data.
- A pixel in no watershed counts for the limit of 10^18, and one with bad values refuses the map.
- The rule does not say how a map is given. Here a pixel comes with its lists or with its results. A map without pixels is accepted. A number of years outside 0 to 1000, or not three numbers for each, is reason 2.
- A resilience that is `M` with class 0 (no loss) and one with all four `M` (state not 4) are told apart by the class.
- An empty line is refused with 2. An empty input of `answers` gives an empty output, and an empty map is `refused 1 20`. A line feed at the end begins no line.
- A number beyond 63 bits counts as the nearest one of 63 bits, which is out of every range.

## Speed

100,000 made-up pixels of 21 years, with their lists as text (30 to 37 MB), on the Mac mini with others working on it: `areas` 1.5 s and 70 MB for `way` 0, 0.9 s and 82 MB for `way` 1; `answers` 5.1 s and 52 MB for `way` 0. Nothing larger was measured, and neither was a map of many watersheds.

## Library

Used unchanged: `rounding` (every division), and `values`, which `digits.ml` needs. `digits.ml` is a copy of the one in `native/land_cover_years`, `product.ml` of the one in `native/water_use`, and `characters.ml` of the one in `native/class_areas`.

| Did not fit | On what | Smallest change |
|---|---|---|
| `by_key`, `areas` | sums by watershed: the arrays need a length in advance, and making one can fail, so it is not total | a table that grows, as `tree.ml` here |
| `means` | it takes a range of an array, and a year here counts by its kind, its forest and its greenness | a mean over the places that a function picks |
| `fill` | a gap in forest is filled with a yes when trees are near, not with a value | none needed |
