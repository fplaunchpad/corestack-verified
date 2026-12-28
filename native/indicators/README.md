# Indicators of the reports, with trends

The yearly figures of one watershed in, its indicators out: means, trends with a slope, the kharif share of rain, shares of land by number of crops, drought, dry spells, onset and a summary of NDVI. The rule is [rule.md](../../experiments/pipelines/B/rule.md), and [boundary.md](../../experiments/pipelines/B/boundary.md) says what it covers.

```
indicators/build.sh                        # checks the proofs, links run and edges, runs edges
python3 indicators/breaks.py               # deliberate mistakes
python3 indicators/compare.py 3000 1       # made-up watersheds against the rule in exact Python
python3 indicators/real.py                 # the published layers of Chintamani, and example 15
build/indicators/run < FILE                # from native/, any number of watersheds
```

## The contract

```ocaml
let run (text : Digits.text) : {r : result | is_result text r.words r.wrong r.stop r.whole r.cases && r.pages === all_pages r.cases}
```

It goes from the characters that are read to the names and numbers that are written ([`program.ml`](program.ml)). In words:

- **The numbers.** `r.words` are the numbers of the text, up to its end or to the first word that is no number (`r.wrong`). A number beyond 63 bits is the largest or smallest one ([`digits.ml`](digits.ml)).
- **The watersheds.** From the first word on, the words are the inputs of `r.cases`, one after another. Each stands there with its numbers and lists in the order given below (`stand` and `pieces` in [`format.ml`](format.ml)). At `r.stop` the words end, or what follows is no input: a length below 0, or too few words. `r.whole` is true when the text was read to its end.
- **The answers.** Each input is refused and not `accepted`, or it is `accepted` and the report is what `says` says of it. These two are the second definition below.
- **The lines.** `r.pages` has a page for each watershed, from number 1 on. A page is a list of names and numbers, in the order given below (`lines` in `format.ml`).

A text has one output (`One_output.one_output`). So the contract leaves nothing open. `r.cases` is there for the proof and is not calculated.

**The format is said twice.** `pieces` lists the parts of an input in their order. `start` and `is_input` say it from the side of the reader: where each list begins, and which field has which word. Both agree, for every place and every input, and where the reader finds no end, no input stands (`Format_facts.same_place`, `nothing_stands`). Each line of the output has the result of its name (`lines_named`). As all lists have the same type, two of them could be swapped in both forms and in the code. Two examples stand in the way ([`format_examples.ml`](format_examples.ml)): an input and a report whose numbers all differ.

**One report.** `Report.report` is the part that calculates:

```ocaml
let (report @ total) (i : input) : {r : report option | match r with None -> not (valid i) | Some r -> valid i && right i r}
```

`valid`, `right` and everything they use are in [`report_spec.ml`](report_spec.ml) and [`tools.ml`](tools.ml). `right` names every result of section 6 of the rule with its definition. The report has two lists besides: the running totals of storage and the yearly means of NDVI, on which the trends for `level` = 1 and `by` = 1 are taken. `Plain_whole.report_says` turns this contract into the words of the second definition, and `program.ml` applies it to every answer.

**Every figure is said twice.** [`plain.ml`](plain.ml) and [`plain_report.ml`](plain_report.ml) define the accepted input and every figure once more, in another way: by the values of the input, with the numbers of the rule written out, and without a function of `tools.ml` or `report_spec.ml`. They share the names of the fields, the pair of `rise` and `steps`, and `Fill.every`. For every input it is proved ([`plain_whole.ml`](plain_whole.ml)) that

- `valid i` is `accepted i` (`Plain_input.same_input`), and some input is accepted (`some_input`);
- a report that is `right` is one that `plain_report.ml` `says` (`same_report`), and no other report is (`only_report`).

A mistake would have to be in both, in two forms, and get past the proved examples.

| Figure | In `tools.ml` and `report_spec.ml` | The second time |
|---|---|---|
| input | each list has its range; days in a month by a table | each year and each date is good; the dates written out, 301 to 331 and so on |
| trend | S by pairs with a later place; V by groups of equal values | S as higher less lower among the later values, for each value; V value by value, 2(c² - t²) + 3(c - t); one inequality with 1,800,000,000 |
| slope | the middle of the sorted list | fewer than half of the pairs below x and at least half up to it, at most half below y and more than half up to it, and the slope 50 (x + y), rounded |
| means, shares | sums of the library, from the last year back | sums from the first year on, without a bound, and q - 1/2 ≤ value < q + 1/2 |
| kharif share, NDVI by year | `Ratios.sum`, `By_key.sum` | the same sums, over the places that pass a test on the values |
| drought | the smaller of 2 and d, and of 2 and d + u | two drought years decide; with fewer, a year without a class leaves it open; weeks with 2 or 3 counted together |
| most weeks, `spell_max`, onset | `Best` | a year that has the value, and no year with more, or less |
| `onset_range` | days before the month, added up | the days before each month written out |
| running total | `Means.total` | the total of the year before and the change of the year |

| File | What it holds |
|---|---|
| `digits.ml` | whole numbers as characters, read and written. It knows nothing of this pipeline |
| `exact.ml` | the rounding `R`, in numbers without a bound |
| `tools.ml` | the definitions of trend and slope |
| `report_spec.ml` | inputs, what is refused, and each result |
| `sorted.ml` | laws of the sorted list of quotients, and of counting in it |
| `slope.ml` | the code of the slope |
| `bounds.ml` | no sum of the definition overflows; a value is present exactly when it is not -10^12 |
| `report.ml` | the code of all figures, and the contract |
| `laws.ml` | one report for each input |
| `found.ml` | the first and last onset and the most weeks are those of a year, and no year beats them |
| `examples.ml`, `season_examples.ml` | examples of the definitions in numbers, proved |
| `plain.ml`, `plain_report.ml` | the second definition |
| `plain_trend.ml`, `plain_slope.ml`, `plain_input.ml`, `plain_figures.ml`, `plain_season.ml`, `plain_whole.ml` | the proof that both are the same |
| `format.ml`, `format_facts.ml` | the order of the numbers and of the results, and the proof that its two forms agree |
| `program.ml`, `one_output.ml` | the whole program with its contract, and that a text has one output |
| `whole_examples.ml`, `trend_examples.ml`, `limit_examples.ml`, `format_examples.ml` | examples of whole inputs and reports, proved |
| `run.ml`, `edges.ml`, `*.py` | not proved: the runner and the tests |

## What is proved

- **The contract**, for every text. No escape hatch is used.
- **It ends and does not raise.** `Digits.scan`, `Program.run_in` and all they call have the type `total`. What is left is `Program.run`, which makes two empty arrays between them, and `run.ml`. `Fill.blank` stops the program when there is no memory.
- **Digits** (`Digits.read_back`): what is written for a number is read as that number, whatever follows it. Only 0 begins with a 0.
- **The slope** is defined as in the rule: the quotients of all pairs are sorted, compared by exact products, the middle one is taken or half the sum of the two in the middle, times 100, and `R` rounds once. The code does not sort. It finds the middle one by counting how many quotients are at most v / 67,600, and halving the interval of v. Two different quotients with at most 259 steps lie more than 1 / 67,600 apart, so all quotients between two neighbouring v are equal.
- **One report** (`Laws.one_report`): two reports that fit the same input are the same.
- **Sums and presence** (`Bounds`): sums of areas, of NDVI by year and running totals stay in range.
- **Onset and drought** (`Found`): with at least one onset, the first and last year have one, and no other is before or after. With at least one known year, the largest numbers of weeks are from 0 to 53 and none is larger.

**The code runs the definition** for the trends, the drought figures, `spell_max`, the onset, the counts and the check of the input. There only the second definition and the proved examples stand against a mistake. The calls go as deep as a list is long, at most 260.

## Where 63 bits are not enough

| Product | Size | How |
|---|---|---|
| 1,000,000 × sum of areas | 10^22 | `Bigint.t`, in definition and code |
| a share of land | 10^20, for 10^14 cm² on a farmland of 1 cm² | the result is a `Bigint.t` |
| 18 (\|S\| - 1)² 10^8 and `crit` × V | 2 × 10^18 and 4 × 10^16 | `Bigint.t`. They would fit, but Vox does not know the product of two variables of type `int` |
| the last step of the slope | 100 × (xd + yc) | `Bigint.t`, and `Exact.small_r` asks for a quotient that fits |
| v × steps, 67,600 × rise | 3.6 × 10^18 | `int`, by adding up. The types `Slope.top`, `length` and `spot` keep it below 2^62 |
| sums of up to 100 years | 10^16 | `int`, with the bounds in `bounds.ml` and `Means` |

## Input of the runner

Whole numbers, separated by blanks, tabs or line ends. For each watershed, in this order:

1. `n` `k`
2. `least` `drop` `crit` `level` `weeks` `sure` `peak` `by` `dates`
3. `farmland`
4. eight lists: `rain`, `kharif`, `runoff`, `storage`, `intensity`, `one`, `two`, `three`
5. `labels`: the number of years, and then a list for each year
6. four lists: `spell`, `onset`, `ndvi`, `season`

A list is its length and then its numbers. So a list of the wrong length can be written, and is refused. An onset is 100 × month + day, a missing value -1000000000000. A number beyond 63 bits is read as the largest or smallest one, which gives the same answer. The next watershed follows at once.

The output has the line `watershed 1`, and so on, and then either `refused` or 22 lines, each a name of section 6 and a number: `rain_mean`, `runoff_mean`, `storage_mean`, `rain_trend`, `intensity_trend`, `ground_trend`, `ndvi_trend`, `intensity_mean`, `intensity_slope`, `kharif_share`, `one_share`, `two_share`, `three_share`, `drought_category`, `drought_weeks`, `spell_mean`, `spell_max`, `onset_range`, `onset_first`, `onset_last`, `ndvi_mean`, `ndvi_slope`. An input that is no such list of numbers ends the program with status 2 and a message, after the results of the watersheds before it.

## What is not proved

- That the rule is the right one, or that this reading of it is.
- `run.ml`. It takes the bytes of the input as numbers, and writes each name, a blank, the digits and a line end. It also decides on status 2, from `r.whole`, and finds the words of the message. A mistake there is still possible. A refusal has no reason.
- That memory and stack are enough. A text of a million refused watersheds, 50 MB, goes through.
- That `sort` gives a permutation, in those words. It is proved that the sorted list is in order and has as many quotients of every kind as the unsorted one (`sort_sorted`, `sort_many`).
- As a law of its own, that a watershed with all values missing has all results missing. `edges.ml` runs it.
- That a number of the rule is right where both definitions and the proved examples have the same wrong one. The examples have their values from the rule: the ranges, 5 values, 18, 10^8, the units.
- The Vox compiler, Z3, its array library and `Bigint` are trusted.

## How the words were read

- `least` above `n` gives missing results, also for the kharif share.
- With `drop` = 0 and `n` = 1 the slope of the one year is missing by the rule of the slope, not by that of `drop`.
- `spell_mean`, `ndvi_mean` and the yearly means of NDVI are rounded once each. The trend and the slope with `by` = 1 are taken from the rounded means, as "trend and slope are those of this list" says.
- With `peak` = 0, the largest m and the largest s may be of two years.
- A share of land above 63 bits is a result like any other.

## Checks

- `edges.ml`: 451 checks, all right. They hold every example of section 7 but the figures of NDVI in example 15, which `real.py` has. For most, the definition is run as well: it takes the figure of the rule and neither of its neighbours. The other checks are the limits of each input.
- `breaks.py`: Vox rejects 190 of 190 mistakes. 95 are ours, and 15 of these are made in the definition and in the code alike. The other 95 are the changes of two reviewers, by their numbers. The changes that they made in the unproved runner of an earlier version are made here where that work is done, in `program.ml`, `format.ml` and `digits.ml`. One change of the first reviewer has no place, because it changes no result. A contract or a law rejects 184, and only a proved example 6: five are the same swap or omission in both forms of the format and in the code, and one is `least` for the mean of NDVI, which has 1.
- **Single tokens.** Each comparison, sign, number (by one), field and name in the definitions was changed, one at a time. In the first two rows `report.ml` and the proved examples were left out of the check, so that a law had to reject the change.

  | | Changes | No program | Rejected | Pass |
  |---|---|---|---|---|
  | `exact.ml`, `tools.ml`, `report_spec.ml` | 784 | 19 | 748 | 17 |
  | `plain.ml`, `plain_report.ml` | 1005 | 18 | 956 | 31 |
  | `digits.ml`, `format.ml`, `program.ml` | 292 | 11 | 279 | 2 |

  By reading them, none of the 50 that pass changes a result: a bound of a loop with nothing in it, `>` where 0 is excluded before, the limits of a range that no accepted value touches (running totals, onset), what a year outside the list gives, 99 for 100 in the month of a date, in `date` a number that is no date, as 400, and the place 0 for the end of a watershed. For the slope the laws rest on `slope.ml`, so its code is part of that check.
- **Numbers that both definitions share.** The same changes in `report_spec.ml` and `plain_report.ml` were checked once more against the proved examples alone. We read those that passed. Each argument, list, unit and limit of the rule is held by an example of at least one of the two definitions. That is by reading, not by a count.
- `compare.py`: 12,000 made-up watersheds, 1,388 of them refused, no difference. Its author is that of the proof, so a wrong reading would be in both.
- `real.py`: example 15 is as in the rule, and so are the counts of trends in Chintamani: by date 110 increasing and 4 without, by year 17 and 97, for storage 114 without, and with running totals 45 decreasing and 1 increasing.

On an Apple M4 Pro, 240 made-up inputs of 9 years take 0.8 s with 209 dates and 1.3 s with 260 dates. Most of it is the slope. For short inputs reading and writing count: 5,000 small ones, 7 MB, take 0.7 s. `build.sh` takes 17 s.

## The library

Used unchanged: `values`, `rounding`, `means` (means, counts, sums, the running total), `ratios` with `shares` (kharif share), `best` (largest and smallest), `mode` (`votes`, for the weeks of a class), `by_key` (the definition of a sum by year), `fill` (lists and checks of lists), `spelled` (lists and lists of lists in an array of words, with reading, one meaning, and where they end).

| Did not fit | On what | Smallest change |
|---|---|---|
| `Rounding.divide`, `Shares.share_of` | parts up to 10^16 in millionths, results up to 10^20 | a rounding whose numbers are `Bigint.t`, as `exact.ml` has |
| `Means.ranges`, `tally` | areas up to 10^14: values are limited to 10^12. The definitions `count` and `sum` serve, the laws and the code do not | a limit on value × places instead of one on each |
| `Ratios.share_of` | no least number of years | an argument `least` and a law or code for the number of places with both values |
| `By_key.sums` | keys from 1 to `n` need an array of `n` + 1 places, and there is no total function that makes one | an argument for the first key |
| `Best` | gives a place, and most callers want the score there | `largest`, as in `report_spec.ml` |

Characters and digits have no block. `digits.ml` could be one: it reads a text into an array of whole numbers and writes numbers, in 189 lines without comments. Medians, ranks, sorting and tests of trend have no block either. `sorted.ml` and `slope.ml` are not tied to this pipeline: they take any list of up to 260 values up to 10^11.
