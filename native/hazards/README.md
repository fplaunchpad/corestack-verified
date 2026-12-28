# Rain, fire, wind and drought in a forest

The [rule](../../experiments/coverage/hazards/rule.md) in Vox, with all arguments: the pixel (steps 1 to 7), the areas of a watershed (step 8), rain minus evapotranspiration (section 7) and the fire figures (section 8). These are entries 164, 169, 172, 173, 176 to 181 and 204 of the catalogue.

```
native/hazards/build.sh            # proves everything, links the runner and tests it, about 30 s
python3 native/hazards/breaks.py   # 188 deliberate mistakes, about 9 min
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

**The program gives the definition.** `Program.first` and `Program.next` hand out the output piece by piece. What is still to come is always the piece and what comes after it, there is less of it each time, and the end comes only when nothing is left. `Told.all_pieces`: all pieces together are `Text_spec.output` of the characters of the input. A place can be used once. All proved code is `@ total`: it ends, and it raises and prints nothing, as long as there is memory and stack.

**In other words, for what is written.** The second wording has its limits as numbers and uses the types of the definition.

| Law | What it says |
|---|---|
| `answers_told` | the whole output of `answers`, for every input: the lines put behind one another with a line feed between are the numbers of its characters, none has a line feed, and the output is one piece for each line, in the same order and nothing else. Each piece is right for its line, in the words of `line_told` |
| `map_told` | the whole output of `areas`, for inputs of up to 10^15 characters: the same cut into lines; pixel i is line i + 2 and there is no other; each figure; the order of the lines. Or `refused LINE WHY`: the reason holds for that line, no reason holds for a line above, and the areas above are within the limit. No reason holds that comes before the one named, in the order under "How the rule was read" (`turn`) |
| `line_told` | one line. Refused with 1; with 2 when no question is written so; with a reason that holds, with the year of the wrong value, while no reason with a smaller number holds; else no reason holds. The numbers are in the places of the table, and are read back from the characters, with one blank between two |
| `numbers_told`, `number_told` | the text is cut at blanks and each piece judged alone. Its value is the sum of its digits times powers of ten. From 2^62 on it counts as 2^62 - 1, from -2^62 down as -2^62 |
| `character_told` | each character alone, by its number: 9, 10, 13 and 32 cut, 48 to 57 are 0 to 9, 45 is a minus in front of a digit, and any other makes a word that is no number. Of these only 10 ends a line |
| `pixel_told`, `balance_is`, `mean_is`, `largest_is` | the figures, below |

**Each figure that is written, and its second statement.** The functions in the last column decide and add up apart from the definition. A mean or quotient is said as an inequality in which a half goes up.

| Line | Number | Second statement |
|---|---|---|
| all three | which number of the line is what, for a line that is accepted | `stands`, `two_stand`, `is_result_line` |
| pixel | z of each year | `z_says` |
| | forest or not | `wood` |
| | length, first and last year | `period_says` |
| | baseline, c | `usual_sum`, `usual_years`, `some_base`, `Exact.nearest` |
| | state | `score_says`, with `held` and `year_is` |
| | resistance, its class | `hold_says`, `hold_class_says` |
| | resilience, its class | `again_says`, `again_class_says` |
| | the two mean classes | `Means.hold_says`, `Means.again_says` |
| balance | each month | `month_says` |
| fire | mean, days | `mean_says` |
| | largest | `largest_says` |
| refused | the reason | `pixel_wrong`, `water_wrong`, `fires_wrong`; for 1 `some_bad`; for 2 `words_of` |
| map | watershed, year | `row_says`, and their order `sheds_of` |
| | each of the 14 areas | `figure_says`, with `in_column`, `add_up` and `land_of`; `add_to_whole` |
| map refused | the line | `map_says`: nothing is wrong above it |
| | the reason | `line_wrong`; for 20 `header_right`; for 24 `land_above` |

The laws around these statements do use functions of the definition: `fault` and `answer` (which pixel is accepted, and which answer is meant), `Questions.read`, `reply`, `cell_of`, `lines_from`, and the plain list functions `has_length`, `append` and `joined`. A mistake in `append` or `has_length` itself would be made on both sides; each is one line. For a line that is refused, which number is what is said only by `words_of`, which has the same order of numbers as `read`. The word `refused` is a list of codes in the law. `done`, the messages and the exit codes come from `run.ml` and are tested.

**The figures of a pixel** (`pixel_says` in [told_pixel.ml](told_pixel.ml)), for every accepted pixel and every year:

- *z*: compared with every fraction on both sides of the standard deviation, which comes from the differences of each two values and not from D. It is the nearest thousandth, a half up. It is missing exactly when `way` is not 0, the value is missing or all values are equal.
- *event, normal, neither, unknown*: from the sign and square of the distance to the mean.
- *forest and period*: a year is in the period when it is forest and everything after it to `end` is, or with `latest` 1 when after a break there is no forest up to `end`. The first and last year are given by exactly these years.
- *baseline*: count and sum over `start` to `stop`, in numbers without a bound, and the nearest whole number.
- *state, resistance, resilience*: by the case (a gain or loss, above or below a millionth), with 19/20 and 21/20 for the limits of the classes. The four are missing in every other state.
- *mean classes*: from how many years have each class.

**Areas**: each figure is the sum over the pixels of the watershed, rounded a half up, and missing exactly when it has no land. `Parts.add_to_whole`: before rounding the resistance classes add up to state 4, the resilience classes to class 1, and the states to all the land.

## Tested only

- `run.ml` asks to the end and writes each piece once, as the bytes that it is given. `runner_test.py` compares the whole of OUT byte for byte in each case that it runs: the examples, a file of 4.8 MB and one of 510 MB, 20,000,000 empty lines, a map with 2,000,000 lines of output, the longest line of an answer (10,890 characters), a longer old output, one file for IN and OUT, and a pipe as IN. It also checks exit codes, a missing file, a folder as a file, unknown words, no room for the output, a standard output that cannot be written, and that the loop needs no stack for each piece. Other sizes and other kinds of file were not tried: a runner that goes wrong only there, below 510 MB or above, would not be found.
- That `code_of` gives each byte its number: each of the 256 bytes in five places of a line.
- All examples of the rule, values on both sides of the limits, and each value of each argument (157 lines), in `examples.py`. They are run and not proved.
- 20,000 made-up pixels and 60 maps against the rule written once more in Python on fractions. The same author wrote it.
- [against_reference.py](against_reference.py): the built program against [reference/hazards](../../reference/hazards/README.md), which another author wrote from the rule alone. With seeds 1 to 3, 20,000 cases each, no figure differs: about 40,000 pixels, 4,600 fire figures, 2,300 balances and 6,500 maps, and 7,900 refusals. Which reason a refusal names is not compared.
- `breaks.py`: 131 mistakes in the definition, and in the code too where that is apart, are found by the laws; 23 in the code alone by the contract. `runner_test.py` finds 27 in `run.ml`. `build.sh` refuses 7 steps on trust or changes to what looks for them. A mistake in a proved file counts as found when a proof fails, and not when a type does. That a proof fails does not show that the law is false; five changes that are no mistake are accepted.

## Holes that reviews found before

| Kind | Here |
|---|---|
| Refuses everything | `answers_told` and `map_told`: a refusal has a reason that holds. `read_back`: a question whose lists have the lengths that stand before them is read from its numbers |
| Empty after a refusal | lines of `answers` do not depend on one another. One refused line refuses a whole map, and the law says which and why |
| Same mistake twice | the second statements of the table decide and add up with functions of their own, and the laws around them name functions of the definition (listed below the table). `words_of`, `stands`, `two_stand`, `pixel_says` and `line_wrong` tie these to the numbers. `lines_from` is named and `cut_into` says what it is. `codes_told` and `character_told` say with single numbers what `digits.ml` makes of a character. One author wrote both wordings |
| One direction | refusals, missing values, the period and each class are said both ways |
| Length or outside | the length of each answer, of each line of a map, and which lines and pixels there are |
| Empty hypothesis | `answers_told` asks for a line number of at most 10^15. `map_told` asks for at most 10^15 characters, a year from 1 to 60 and a column from 1 to 14; for a year after `end` it says nothing of figures, as there are none |
| Claims too much | the laws speak of the characters handed out by the program and not of the file OUT: `run.ml` writes them |
| Unlinked argument | with results in place of a pixel (`0 n ...`) nobody checks that they are those of a pixel, only that they can be. Resistance and resilience themselves are not in such a line. The arguments may differ from pixel to pixel, except `end` |
| The runner is not proved | `run.ml`, 14 lines of code: see above. 27 mistakes in it are found by the test |
| May stop or never end | all proved code ends. Time, memory and stack are not proved. The loop in `run.ml` is not proved to end |

## Trusted

Vox and Z3, and the array library of Vox with its view of a string.

One line in this folder, in [text_spec.ml](text_spec.ml): `external code_of : char -> {v : int | 0 <= v && v <= 255} @@ total = "%identity"`. It states that a character has a number from 0 to 255, always the same one, and that taking it does not fail. That this is the number of the byte in the file (55 for `7`) is how OCaml stores a character; the proofs take the number as it comes. The warning about it is switched off in this line alone.

`build.sh` ends with an error when [trusted.py](../trusted.py) does not finish, or finds a step that it does not allow in this folder or in a shared file that is compiled here (`values.ml`, `rounding.ml`). It finds such steps by their words, and the compiler makes an error of a trusted primitive in these files too, unless its warning is switched off, which `trusted.py` finds. The array library of Vox does have trusted steps, which `trusted.py` does not look at: `build.sh` compares its ten files with a checksum, so that a change in them is noticed; they were not reviewed here. The compiler and `areas/voxc` are not checked.

That the rule is what the team wants, or what the code of CoRE Stack does, was not looked at.

## How the rule was read

- Normal years after `end` but not after `stop` are in the baseline with `always` 1, and cannot be with `always` 0.
- Without a baseline `M` is returned, and c is still the number of years found.
- The next year of `end` is `end` + 1, also when `end` is below Y. z is returned for all Y years.
- An argument out of range is refused also where it has no effect.
- The rule lets any reason be named. `answers` names the first in the order of the table (proved). A map names, in this order: 1, 2, watershed, area, then the reasons of a pixel or 25 for results, then 23, and 24 last. So 25 comes before 23. This order is proved too (`turn`, `first_wrong`). A missing argument, area or watershed is out of range, not missing data.
- A pixel in no watershed counts for the limit of 10^18, and one with bad values refuses the map.
- The rule does not say how a map is given. Here a pixel comes with its lists or with its results. A map without pixels is accepted. A number of years outside 0 to 1000, or not three numbers for each, is reason 2.
- A resilience that is `M` with class 0 (no loss) and one with all four `M` (state not 4) are told apart by the class.
- An empty line is refused with 2. An empty input of `answers` gives an empty output, and an empty map is `refused 1 20`. A line feed at the end begins no line.
- A number beyond 63 bits counts as the nearest one of 63 bits, which is out of every range.

## Numbers without effect

These are read, and refused when out of range, but no other value in range changes a figure. It follows from the rule.

- `spread` with `way` 1 to 3.
- `index` of a year after both `stop` and `end`, with `way` 1 to 3. With `way` 0 it still gives the z of that year.
- `green` of the year after `end`, when `end` has an event of class 2, 3 or 4 and the year is not in the baseline: only whether it is missing counts.

## Speed

100,000 made-up pixels of 21 years, with their lists as text (30 to 37 MB), on the Mac mini with others working on it: `areas` 1.5 s and 70 MB for `way` 0, 0.9 s and 82 MB for `way` 1; `answers` 5.1 s and 52 MB for `way` 0. Nothing larger was measured, and neither was a map of many watersheds.

## Library

Used unchanged: `rounding` (every division), and `values`, which `digits.ml` needs. `digits.ml` is a copy of the one in `native/land_cover_years`, `product.ml` of the one in `native/water_use`, and `characters.ml` of the one in `native/class_areas`, with its own statement of a number beyond 63 bits.

| Did not fit | On what | Smallest change |
|---|---|---|
| `by_key`, `areas` | sums by watershed: the arrays need a length in advance, and making one can fail, so it is not total | a table that grows, as `tree.ml` here |
| `means` | it takes a range of an array, and a year here counts by its kind, its forest and its greenness | a mean over the places that a function picks |
| `fill` | a gap in forest is filled with a yes when trees are near, not with a value | none needed |
