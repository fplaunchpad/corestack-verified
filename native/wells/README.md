# From hourly rain to the change of wells

The rule is [rule_1.md](../../experiments/coverage/evapotranspiration/rule_1.md), sections 1 to 5. The program takes its inputs from a file of whole numbers and a file with the runoff of the pixels, and writes one line for each result. It is written in Vox, OCaml with refinement types that Z3 checks.

```
wells/build.sh                      # checks everything, 20 s; needs the Vox compiler in .tools/vox
build/wells/run INPUT RUNOFF        # the pipeline
build/wells/run INPUT               # step 2, a stored archive
python3 wells/test.py [CASES] [SEED]    # random inputs against the rule worked out with fractions
python3 wells/edges.py              # the examples of the rule and the ends of all ranges, 1 minute
python3 wells/breaks.py [WORD]      # 66 deliberate mistakes, each has to be rejected, 2 to 3 minutes
python3 wells/speed.py [PIXELS] [YEARS]
```

The commands are for the folder `native`.

## Files

**INPUT** is whole numbers of 64 bits, signed, the low byte first. `M` is -1,000,000,000,000. A *list* is its length and then its numbers. A *table* is its number of rows and then its rows, each a list. For the pipeline, in this order:

1. The number 1.
2. Sixteen numbers: year, month and day of day 0 (month 7 and day 1), `D`, `C`, `W`, `need`, `begin`, `strict`, `gaps`, `low`, `gap`, `weight`, `each`, `part`, `n`.
3. List of the hours. Table of the rates, a row of `C` for each hour. List of the `id` of the pixels. List of their `cell`.
4. The daily ET grids: number of cells, list of the days, table of the values with a row for each day, tables `centre`, `touched` and `share` with a row for each watershed.
5. The monthly grids in the same way. Days are counted from day 0 and months from 0 for the first July. **Cells of an ET grid are counted from 0.**
6. Lists `covered` (0 or 1), `yield` and `known`, one number for each watershed.
7. Lists `first` and `last`: periods for which ET is asked besides the years, or two empty lists.

**RUNOFF** is numbers of 32 bits, signed, the low byte first: for each day, in order, one for each pixel. The smallest one, -2,147,483,648, is `M`. Nothing may follow the last day.

For an archive, INPUT is the number 2, then `strict`, the mark (0 or 1), west, north, `dx`, `dy`, `nx`, `ny`, west, south, east and north of the area, the lists `have` and `want`, and a table of the rain with a row of `nx` × `ny` for each day of `have`.

**The output** has a name, a number and values in each line. `M` is written as `M`.

| Name | Number | Values |
|---|---|---|
| `cell_rain` | cell, from 1 | each day |
| `day_rain`, `day_runoff` | day, from 0 | each watershed |
| `year_rain`, `year_runoff`, `year_et`, `year_change`, `well_depth` | year in which it begins | each watershed |
| `net_change` | its first year | each watershed |
| `period_et` | period, from 1 | each watershed |
| `refused_input`; `refused_runoff_of_day` | 0; day | |
| `refused_rain_of_year`, `refused_runoff_of_year`, with a second line `of_watershed` | year; watershed | |
| `runoff_file_ends_at_day`, `runoff_file_goes_on_after_day`, `no_input` | day; day; 0 | |
| `archive_days`, `archive_dry`, `archive_gap`, `archive_area`, `archive_usable`, `refused_archive` | 0 | |

## What is proved

**One contract**, `is_outcome` in [output.ml](output.ml), from the words of INPUT and the rows of runoff to the answer. It holds for `run`, whatever the words and rows are. The answer is a refusal with its reason, or all figures: rain of each cell and day, daily means, P, Q, E, change and depth of each year, net changes, ET of the periods. The definition is in [rule.ml](rule.ml), [rain.ml](rain.ml), [zone_mean.ml](zone_mean.ml), [lines.ml](lines.ml), [calendar.ml](calendar.ml) and [accept.ml](accept.ml). The days are one stream inside this contract: the code holds the runoff of one day at a time.

**The figures a second time**, in products and comparisons and without a quotient, for the answer that was returned:

- Rain of a day: hour by hour, from the image with that hour ([rain_laws.ml](rain_laws.ml), `rain_told`).
- Daily means: which pixels count, from the first to the last; missing exactly when no pixel has a value (`day_told`).
- P, Q and net change: the exact sum, missing exactly when a day or a depth is missing, and then with the day or year (`year_told`, `net_told`). P - Q - E = change for each year that has it, and it has one exactly when all three are there.
- Depth: missing exactly for the reasons of the rule and beyond 10 km (`depth_law`).
- ET: which grids are used, missing exactly when a month that is needed has no grid or a part has no value, and the parts over centre or touched cells (`et_law`). The sum of a cell is the sum over the days of the value of the grid of each day ([et_laws.ml](et_laws.ml), [spread.ml](spread.ml)).
- Years and months: from a count of leap years, and with the days of the months written out ([calendar.ml](calendar.ml)).

**What is refused**, in both directions ([refused.ml](refused.ml), `status_told` in [whole.ml](whole.ml), and [archive.ml](archive.ml)): an input is refused exactly when a number, a length or a pair of equal days is not as the rule asks, and the law gives the place. Each verdict on an archive has its reason, and the earlier reasons do not hold.

**The order of the pixels and the tiles** ([maps.ml](maps.ml)): with the pixels of an accepted input in any other order all figures of all watersheds are the same, and the mean of a map in two tiles comes from the added sums and counts. More tiles follow from two.

**Reading and printing**: a file that spells an input is read as this input and no other, each number stands where this page says (`order` in [format.ml](format.ml)), every figure has its line under its name, and there are no other lines (`page_told`).

**No overflow.** All code is checked for 63 bits. The rates of a day are at most 24 × 400,000. A sum over pixels is at most 10⁷ × 10¹¹ = 10¹⁸, so we refuse more than 10¹¹ pixels or images; the rule has no such limit. The sum of a cell of ET stays below 2 × 10⁸ × 14,640 = 3 × 10¹². S can be 3 × 10¹⁸ and 86,400 × S would not fit: S, w and the quotient are numbers without a bound. So are P and Q before they are stored, and 10⁹ × change.

**Two tools with contracts of their own**: `rain_of` in [rain.ml](rain.ml), days from hours in any order, and `zone_mean` in [zone_mean.ml](zone_mean.ml), the mean over a zone with its second list of cells.

## Holes

| Kind | What holds it here |
|---|---|
| Refuses everything | `status_told`: a refused input has a place that is not fine, and the same for a row and for an archive. `run_is_read`: a file that spells an input is not `no_input` |
| Empty after a refusal | A refusal gives no figures at all, as the rule says. The archive is a separate run. A run with too much P or Q does not show the figures of other years |
| Same mistake twice | The laws above, and 50 mistakes in definition and code together in `breaks.py`. For the sum of a cell the law in `told.ml` names the definition `daily_sum` or `monthly_sum`, and the two laws `daily_cell` and `monthly_cell` say what it is |
| One direction | Missing, refused and each verdict are said both ways. `too_much_told` gives one year and watershed, not the first one in each order |
| Length or outside | Lengths of all results are in the contract. `page_told` counts the lines. The numbers in a line are as many as the watersheds or days |
| Empty hypothesis | `run` takes `gives`, what the reader gave for each day, and the caller chooses it. `run_on`, which the runner uses, takes one that is always true. So nothing says that the rows are those of the file. The laws need no other choice of the caller |
| Claims too much | `answer` says for each status what it means. We looked for more and found none |
| Unlinked argument | `id` with `cell`, hours with rates, `first` with `last`, `touched` with `share`: their lengths are checked. Nothing can check that the pixels of INPUT are in the order of RUNOFF. `strict` of the pipeline is only checked for its range, as step 2 has its own |
| The runner is not proved | [run.ml](run.ml), 31 lines: bytes to numbers, the rows of runoff in order, `M` and digits in the output. It stops if a day is asked for out of order. Held by `test.py` and `edges.py` only |
| May stop or never end | All is `@ total` but `space`, `read_days`, `Program.run`, `Output.run` and `run_on`. They make arrays, which stops the program when there is no memory, or call the reader. `read_days` has a proved measure. No function was proved to need little stack |

## Trusted

The Vox compiler and Z3, the OCaml runtime, the array library of Vox (warning 228 of the build names each primitive), and the runner. There are no assumptions and no escape hatches in the files here.

## Not said

- That the inputs are right, or that the rule is.
- Cells of an ET grid, watersheds and rain cells in another order. Only the pixels were taken.
- The words of the lines are proved, the characters are not.
- The laws hold for each figure. Nobody proved that they allow only one answer; the contract does that, as each figure is equal to its definition.
- Hours beyond 63 bits: the runner takes the largest or smallest number, and two of them count as the same hour twice.

## Tested

| | |
|---|---|
| `test.py`, 1,660 random inputs, of which 900 (seeds 11 to 13) with the files as they are | figures or refusal equal, and the same input with one mistake refused; 33,200 archives equal |
| `edges.py` | 246 examples: all 13 of the rule, the points of section 5, both ends of every range and just beyond |
| [edges.ml](edges.ml), proved | 1, 2, 5, 10, 12, 13, and 11 without its rain and ET; point 1 of section 5. Examples 3, 4 and 6 to 9 are only run |
| `breaks.py` | 66 of 66 rejected. Before `read_days` had its measure, the mistake "reads the same day twice" was accepted, as the program then never ends |
| `speed.py`, arm64 Mac mini | 1,000,000 pixels and 2,922 days, 1,000 watersheds: 184 s and 567 MB, one process. That is 63 ms for a day. Rain is held for all cells and days: 8 bytes each |
