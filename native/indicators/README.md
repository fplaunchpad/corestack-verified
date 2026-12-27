# Indicators of the reports, with trends

The yearly figures of one watershed in, its indicators out: means, trends with a slope, the kharif share of rain, shares of land by number of crops, drought, dry spells, onset and a summary of NDVI. The rule is [rule.md](../../experiments/pipelines/B/rule.md), and [boundary.md](../../experiments/pipelines/B/boundary.md) says what it covers.

```
indicators/build.sh                        # checks the proofs, links run and edges, runs edges
python3 indicators/breaks.py               # 68 deliberate mistakes
python3 indicators/compare.py 3000 1       # made-up watersheds against the rule in exact Python
python3 indicators/real.py                 # the published layers of Chintamani, and example 15
build/indicators/run < FILE                # from native/, any number of watersheds
```

## The contract

```ocaml
let (report @ total) (i : input) : {r : report option | match r with None -> not (valid i) | Some r -> valid i && right i r}
```

`valid`, `right` and everything they use are in [`report_spec.ml`](report_spec.ml) and [`tools.ml`](tools.ml). `right` names every result of section 6 of the rule with its definition. The report has two lists besides: the running totals of storage and the yearly means of NDVI, on which the trends for `level` = 1 and `by` = 1 are taken.

| File | What it holds |
|---|---|
| `exact.ml` | the rounding `R`, in numbers without a bound |
| `tools.ml` | the definitions of trend and slope |
| `report_spec.ml` | inputs, what is refused, and each result |
| `sorted.ml` | laws of the sorted list of quotients, and of counting in it |
| `slope.ml` | the code of the slope |
| `bounds.ml` | no sum of the definition overflows; a value is present exactly when it is not -10^12 |
| `report.ml` | the code of all figures, and the contract |
| `laws.ml` | one report for each input |
| `found.ml` | the first and last onset and the most weeks are those of a year, and no year beats them |
| `examples.ml`, `season_examples.ml` | examples in numbers, proved |
| `run.ml`, `edges.ml`, `*.py` | not proved: the runner and the tests |

## What is proved

- **The contract**, for every input. No escape hatch is used.
- **The slope** is defined as in the rule: the quotients of all pairs are sorted, compared by exact products, the middle one is taken or half the sum of the two in the middle, times 100, and `R` rounds once. The code does not sort. It finds the middle one by counting how many quotients are at most v / 67,600, and halving the interval of v. Two different quotients with at most 259 steps lie more than 1 / 67,600 apart, so all quotients between two neighbouring v are equal.
- **One report** (`Laws.one_report`): two reports that fit the same input are the same.
- **Sums and presence** (`Bounds`): sums of areas, of NDVI by year and running totals stay in range.
- **Onset and drought** (`Found`): with at least one onset, the first and last year have one, and no other is before or after. With at least one known year, the largest numbers of weeks are from 0 to 53 and none is larger.

**The code runs the definition** for the trends, the drought figures, `spell_max`, the onset, the counts and the check of the input. There the contract says little by itself: what the definition says is the matter. The proved examples and the laws in `found.ml` are for that. The calls go as deep as a list is long, at most 260.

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

Whole numbers, separated by blanks or line ends. For each watershed, in this order:

1. `n` `k`
2. `least` `drop` `crit` `level` `weeks` `sure` `peak` `by` `dates`
3. `farmland`
4. eight lists: `rain`, `kharif`, `runoff`, `storage`, `intensity`, `one`, `two`, `three`
5. `labels`: the number of years, and then a list for each year
6. four lists: `spell`, `onset`, `ndvi`, `season`

A list is its length and then its numbers. So a list of the wrong length can be written, and is refused. An onset is 100 × month + day, a missing value -1000000000000. A number beyond 63 bits is read as the largest or smallest one, which gives the same answer. The next watershed follows at once.

The output has the line `watershed 1`, and so on, and then either `refused` or 22 lines, each a name of section 6 and a number. An input that is no such list of numbers ends the program with status 2 and a message, after the results of the watersheds before it.

## What is not proved

- That the rule is the right one, or that this reading of it is.
- Reading and printing in `run.ml`. The runner says only `refused`, without a reason.
- That memory and stack are enough.
- That `sort` gives a permutation, in those words. It is proved that the sorted list is in order and has as many quotients of every kind as the unsorted one (`sort_sorted`, `sort_many`).
- That a watershed with all values missing has all results missing. `edges.ml` runs it.
- The Vox compiler, Z3, its array library and `Bigint` are trusted.

## How the words were read

- `least` above `n` gives missing results, also for the kharif share.
- With `drop` = 0 and `n` = 1 the slope of the one year is missing by the rule of the slope, not by that of `drop`.
- `spell_mean`, `ndvi_mean` and the yearly means of NDVI are rounded once each. The trend and the slope with `by` = 1 are taken from the rounded means, as "trend and slope are those of this list" says.
- With `peak` = 0, the largest m and the largest s may be of two years.
- A share of land above 63 bits is a result like any other.

## Checks

- `edges.ml`: 451 checks, all right. They hold every example of section 7 but the figures of NDVI in example 15, which `real.py` has. For most, the definition is run as well: it takes the figure of the rule and neither of its neighbours. The other checks are the limits of each input.
- `breaks.py`: Vox rejects 66 mistakes. Two more, wrong limits in what is refused, pass the proofs and fail `edges.ml`.
- `compare.py`: 12,000 made-up watersheds, 1,388 of them refused, no difference. Its author is that of the proof, so a wrong reading would be in both.
- `real.py`: example 15 is as in the rule, and so are the counts of trends in Chintamani: by date 110 increasing and 4 without, by year 17 and 97, for storage 114 without, and with running totals 45 decreasing and 1 increasing.

120 watersheds with NDVI of crops and of trees, 240 inputs with 209 dates, take 0.4 s on an Apple M4 Pro, and 0.6 s with 260 dates. `build.sh` takes 10 s.

## The library

Used unchanged: `values`, `rounding`, `means` (means, counts, sums, the running total), `ratios` with `shares` (kharif share), `best` (largest and smallest), `mode` (`votes`, for the weeks of a class), `by_key` (the definition of a sum by year), `fill` (lists and checks of lists).

| Did not fit | On what | Smallest change |
|---|---|---|
| `Rounding.divide`, `Shares.share_of` | parts up to 10^16 in millionths, results up to 10^20 | a rounding whose numbers are `Bigint.t`, as `exact.ml` has |
| `Means.ranges`, `tally` | areas up to 10^14: values are limited to 10^12. The definitions `count` and `sum` serve, the laws and the code do not | a limit on value × places instead of one on each |
| `Ratios.share_of` | no least number of years | an argument `least` and a law or code for the number of places with both values |
| `By_key.sums` | keys from 1 to `n` need an array of `n` + 1 places, and there is no total function that makes one | an argument for the first key |
| `Best` | gives a place, and most callers want the score there | `largest`, as in `report_spec.ml` |

Medians, ranks, sorting and tests of trend have no block. `sorted.ml` and `slope.ml` are not tied to this pipeline: they take any list of up to 260 values up to 10^11.
