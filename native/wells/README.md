# From hourly rain to the change of wells

The rule is [rule_1.md](../../experiments/coverage/evapotranspiration/rule_1.md), sections 1 to 5. The program takes its inputs from a file of whole numbers and a file with the runoff of the pixels, and writes one line for each result. It is written in Vox, OCaml with refinement types that Z3 checks.

```
wells/build.sh                      # checks everything, 25 s; needs the Vox compiler in .tools/vox
build/wells/run INPUT RUNOFF        # the pipeline
build/wells/run INPUT               # step 2, a stored archive
python3 wells/test.py [CASES] [SEED]    # random inputs against the rule worked out with fractions
python3 wells/edges.py              # the examples of the rule and the ends of all ranges, 1 minute
python3 wells/breaks.py [WORD]      # 113 deliberate mistakes, each has to be rejected, 5 minutes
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

**RUNOFF** is numbers of 32 bits, signed, the low byte first. It begins with one row of the `id` of each pixel, the same numbers in the same order as in INPUT. Then there is a row for each day, in order, with one number for each pixel. The smallest number, -2,147,483,648, is `M`. Nothing may follow the last day. So a file for `n` pixels and `D` days has 4 × `n` × (`D` + 1) bytes, and with other ids it is refused.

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
| `runoff_file_of_other_pixels` | the first pixel, from 1, whose `id` is not in RUNOFF at its place | |
| `runoff_file_ends_at_day`, `runoff_file_goes_on_after_day`, `no_input` | day; `D`; 0 | |
| `archive_days`, `archive_dry`, `archive_gap`, `archive_area`, `archive_usable`, `refused_archive` | 0 | |

The program ends with status 0 for every one of these answers, also a refusal: the first name says which it is. Status 2 and a message mean that a file cannot be opened or is not made of whole numbers of its size. When more than one refusal applies, the first of these is given: the input, the ids, then day by day a number out of range or the end of the file, then what follows the last day, then the limit of P and Q.

**Two things to know before use.**

- With `need` 24 and a `begin` other than 0, the first day (`begin` below 0) or the last day (above 0) needs hours outside the years. Unless these are given, that day is missing, and with it P, the change and the depth of the first or the last year, and every net change with this year. `gaps` 1 counts the day as 0 instead.
- Step 6 puts the whole change of storage, P - Q - E, into the aquifer. Soil water, reservoirs, water that comes by canal and flow to the sides are left out, so the depth is that of a balance and not of a well.

## What is proved

**One contract**, `is_outcome` in [output.ml](output.ml), from the words of INPUT and the numbers of RUNOFF to the answer. The answer is a refusal with its reason, or all figures: rain of each cell and day, daily means, P, Q, E, change and depth of each year, net changes, ET of the periods. The definition is in [answer.ml](answer.ml), [stream.ml](stream.ml), [rule.ml](rule.ml), [rain.ml](rain.ml), [zone_mean.ml](zone_mean.ml), [lines.ml](lines.ml), [calendar.ml](calendar.ml) and [accept.ml](accept.ml).

**RUNOFF is a stream inside this contract** ([stream.ml](stream.ml)). `file` is the whole row of its numbers. It is only spoken of, and the code holds one day at a time. The contract names the place of each number: day `d` has the `n` numbers from place `n` × (`d` + 1) on, and figures are given only when the file has exactly `n` × (`D` + 1) numbers. The reader takes a place and gives the next one. Nobody else can make a place, and the type lets each be used once, so no day is read twice, left out or read in another order.

**It returns.** Every function is `@ total`, also `Output.run`, for a reader that returns. The reader and the making of arrays come in as arguments.

**The figures a second time**, in products and comparisons and without a quotient, for the answer that was returned:

- Rain of a day: hour by hour, from the image with that hour ([rain_laws.ml](rain_laws.ml), `rain_told`).
- Daily means: which pixels count, from the first to the last; missing exactly when no pixel has a value (`day_told`).
- P, Q and net change: the exact sum, missing exactly when a day or a depth is missing, and then with the day or year (`year_told`, `net_told`). P - Q - E = change for each year that has it, and it has one exactly when all three are there.
- Depth: missing exactly for the reasons of the rule and beyond 10 km (`depth_law`).
- ET: which grids are used, missing exactly when a month that is needed has no grid or a part has no value, and the parts over centre or touched cells (`et_law`). A grid counts for as many days as fall to it, whether it has values or not (`weights_told`). The sum of a cell is the sum over the days of the value of the grid of each day ([et_laws.ml](et_laws.ml), [spread.ml](spread.ml)).
- Years and months: from a count of leap years, and with the days of the months written out ([calendar.ml](calendar.ml)).

**What is refused**, in both directions ([refused.ml](refused.ml), `status_told` in [whole.ml](whole.ml), and [archive.ml](archive.ml)): an input is refused exactly when a number, a length or a pair of equal days is not as the rule asks, and the law gives the place. For the runoff each status says where the file differs, ends or goes on, and that no earlier refusal applies. Each verdict on an archive has its reason, and the earlier reasons do not hold.

**The order of the pixels and the tiles** ([maps.ml](maps.ml)): with the pixels of an accepted input in any other order all figures of all watersheds are the same, and the mean of a map in two tiles comes from the added sums and counts. More tiles follow from two.

**Reading and printing**: words that spell an input are read as this input and no other, and each number stands where this page says (`order` in [format.ml](format.ml)). For the page that is printed, each figure has a line with its name and number, and there are as many lines as figures (`page_told`), with as many values as days or watersheds (`widths_told`). The characters after the name, read from left to right, give the number and the values back, and `M` exactly for a missing one (`line_told`, [text.ml](text.ml)). The order of the lines is not stated.

**No overflow.** All code is checked for 63 bits. The rates of a day are at most 24 × 400,000. A sum over pixels is at most 10⁷ × 10¹¹ = 10¹⁸, so we refuse more than 10¹¹ pixels or images; the rule has no such limit. The sum of a cell of ET stays below 2 × 10⁸ × 14,640 = 3 × 10¹². S can be 3 × 10¹⁸ and 86,400 × S would not fit: S, w and the quotient are numbers without a bound. So are P and Q before they are stored, and 10⁹ × change.

**Two tools for other programs** ([tools.ml](tools.ml)), for any input, with what they refuse in both directions:

- `days_of_hours`, days from hours in any order. It refuses an hour that comes twice, an image that has not one rate for each cell, and rates, `need` or `begin` out of range.
- `zone_mean`, the mean over a zone with its second list of cells, for values of any sign and any two factors. It refuses a cell beyond the grid, a share below 1, and another number of shares than of cells. A mean beyond 63 bits is `Beyond` and not a number. A cell that stands twice counts twice.

The pipeline uses the functions below them, `rain_of` and `Zone_mean.zone_mean`, for which `accept.ml` has checked the input.

## Which law fails

If the definition and the code were wrong together, this law would not be proved. `breaks.py` has a mistake for each row that names a law.

| What | Law |
|---|---|
| `need`, `begin`, the hours and rates of an image | `rain_told`, which names the lists of the input and not `hourly` |
| `gaps`, `id`, `cell`, a missing runoff | `day_told` with `pixel_says` |
| `low`, the value of a cell of a grid | `values_say`, from the row in the input |
| `gap` | `daily_why`, `monthly_why` and `weights_told` |
| `each`, `covered` | `et_says` |
| `weight`, `centre`, `touched`, `share` | `parts_say` with `zone_says`, for the lists of this watershed (`belongs`) |
| Days and months of a grid | `et_says`, `daily_cell`, `monthly_cell`, `months_say` |
| `yield`, `known`, `part` | `depth_says` |
| `n` | `net_told` |
| `first`, `last` | `period_told` |
| `strict` | none: in the pipeline only its range is checked. In an archive `says` |
| What a year or a net change adds up | `year_says` and `net_told`, with `of_day` and `of_year` for where each number comes from, and `Front.added` for the sum |
| Order of the words of INPUT | `order`, `archive_order` |
| Order of RUNOFF, its ids and its end | `runoff_told` and `status_told` |
| Name, number and values of a line | `page_told`, `refusals`, `names`, `widths_told`; the characters: `line_told` |
| Each status | `status_told`, `answer_is_for`, `verdict_is_for`, `no_input_told` |
| Status of the process | none: it is in the runner |
| The two tools | `found_says`, `rain_says`; what they refuse: `zone_refused`, `hours_refused` |

## Holes

| Kind | What holds it here |
|---|---|
| Refuses everything | `status_told`: a refused input has a place that is not fine, and the same for ids, a row and an archive. `run_is_read`: words that spell an input are not `no_input` |
| Empty after a refusal | A refusal gives no figures at all, as the rule says. The archive is a separate run. A run with too much P or Q does not show the figures of other years |
| Same mistake twice | The table above, and 86 mistakes in definition and code together in `breaks.py` |
| Word shared by a figure and its law | The laws say `item`, `present` and the functions of the calendar as the definitions do. `months_say` and `year_says` say what the last are. The sum of a cell is called `daily_sum` and `monthly_sum` in `et_law`, and [et_laws.ml](et_laws.ml) says what these are |
| One direction | Missing, refused and each verdict are said both ways. `too_much_told` gives one year and watershed, and does not say that it is the first |
| Empty hypothesis | `file` is what the runner promises. If the promise is false, the contract says nothing |
| Unlinked argument | Lengths of lists that belong together are checked, and the ids of RUNOFF are compared. Two pixels of one watershed that change places in one file only are not noticed: `cell` is not in RUNOFF |
| The runner is not proved | [run.ml](run.ml): bytes to numbers, the names of the lines, and four promises. Held by `test.py` and `edges.py` only. A reader that fills a cut row with 0 would break its promise, and no proof would notice |
| May stop | Without memory for an array, or when a list needs too much stack, the program stops. No function was proved to need little stack |

## Trusted

The Vox compiler and Z3, the OCaml runtime, the array library of Vox, and the runner. In the files that are proved an `external` with a claim is an error of the build. The build lists the four promises of the runner:

1. `numbers`: there is such a thing as the numbers of RUNOFF.
2. `reads`: the reader returns, and gives the next `n` numbers from its place on, or those that are left.
3. `start`: the first place is 0.
4. `returns`: there is memory for the arrays.

## Not said

- That the inputs are right, or that the rule is.
- Cells of an ET grid, watersheds and rain cells in another order. Only the pixels were taken.
- The names of the lines are proved as words. The runner prints them.
- That the maps and the cells of rain are those of the runoff: only the ids are compared.
- The laws hold for each figure. Nobody proved that they allow only one answer; the contract does that, as each figure is equal to its definition.
- Hours beyond 63 bits: the runner takes the largest or smallest number, and two of them count as the same hour twice.

## Tested

| | |
|---|---|
| `test.py`, 900 random inputs (seeds 31 to 33) | figures or refusal equal, and the same input with one mistake refused, also with another id or a runoff file that is cut off; 18,000 archives equal |
| `against_reference.py`, seeds 1 and 2, 40 cases each | equal to a program that another author wrote from the rule: 82 whole inputs, 1,600 periods, 1,604 archives |
| `edges.py` | 258 examples: all 13 of the rule, the points of section 5, both ends of every range and just beyond, and the ids and the end of RUNOFF |
| [edges.ml](edges.ml), proved | 1, 2, 5, 10, 12, 13, and 11 without its rain and ET; point 1 of section 5. Examples 3, 4 and 6 to 9 are only run |
| `breaks.py` | 113 of 113 rejected: 86 in definition and code together and 27 in one of the two |
| `speed.py`, arm64 Mac mini | 1,000,000 pixels and 2,922 days, 1,000 watersheds, with another test running: 186 s and 607 MB, one process. That is 64 ms for a day. Rain is held for all cells and days: 8 bytes each |
