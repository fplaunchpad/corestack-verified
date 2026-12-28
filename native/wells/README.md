# From hourly rain to the change of wells

The rule is [rule_1.md](../../experiments/coverage/evapotranspiration/rule_1.md), sections 1 to 5. The program takes its inputs from a file of whole numbers and a file with the runoff of the pixels, and writes one line for each result. It is written in Vox, OCaml with refinement types that Z3 checks.

```
wells/build.sh                      # checks everything and tests the runner, 30 s; needs the Vox compiler in .tools/vox
build/wells/run INPUT RUNOFF        # the pipeline
build/wells/run INPUT               # step 2, a stored archive
python3 wells/test.py [CASES] [SEED]    # random inputs against the rule worked out with fractions
python3 wells/edges.py              # the examples of the rule and the ends of all ranges, 1 minute
python3 wells/runner_test.py        # what no proof says of the runner; part of build.sh
python3 wells/breaks.py [WORD]      # 128 deliberate mistakes, each has to be rejected, 7 minutes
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
7. Lists `first` and `last`: periods for which ET is asked besides the years, or two empty lists. A period has the days from `first` up to, and without, `last`, with 0 <= `first` < `last` <= `D`.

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

The program ends with status 0 for every one of these answers, also a refusal: the first name says which it is. Status 2 and a message mean that a file cannot be read, is not made of whole numbers of its size, or that the output cannot be written, as on a full disk. What was printed before is then of no use. If the reader of a pipe goes away, the system ends the program with a signal. When more than one refusal applies, the first of these is given: the input, the ids, then day by day a number out of range or the end of the file, then what follows the last day, then the limit of P and Q. When P and Q of a year and watershed are both above the limit, P is named. When several years or watersheds are, one is named, and nothing here fixes which: the program takes the first year, in it P before Q, and then the first watershed, but this is not proved.

**Two things to know before use.**

- With `need` 24 and a `begin` other than 0, the first day (`begin` below 0) or the last day (above 0) needs hours outside the years. Unless these are given, that day is missing, and with it P, the change and the depth of the first or the last year, and every net change with this year. `gaps` 1 counts the day as 0 instead.
- Step 6 puts the whole change of storage, P - Q - E, into the aquifer. Soil water, reservoirs, water that comes by canal and flow to the sides are left out, so the depth is that of a balance and not of a well.

## What is proved

**One contract**, `is_outcome` in [output.ml](output.ml), from the words of INPUT and the numbers of RUNOFF to the answer. The answer is a refusal with its reason, or all figures: rain of each cell and day, daily means, P, Q, E, change and depth of each year, net changes, ET of the periods. The definition is in [answer.ml](answer.ml), [stream.ml](stream.ml), [rule.ml](rule.ml), [rain.ml](rain.ml), [zone_mean.ml](zone_mean.ml), [lines.ml](lines.ml), [calendar.ml](calendar.ml) and [accept.ml](accept.ml).

**RUNOFF is a stream inside this contract** ([stream.ml](stream.ml)). `file` is the whole row of its numbers. It is only spoken of, and the code holds one day at a time. The contract names the place of each number: day `d` has the `n` numbers from place `n` × (`d` + 1) on, and figures are given only when the file has exactly `n` × (`D` + 1) numbers. The reader takes a place and gives the next one. Outside this file only the runner makes a place, the first one, and the type lets each be used once, so no day is read twice, left out or read in another order.

**It returns.** Every function in the files that are proved is `@ total`, also `Output.run`, if the reader returns and there is memory and stack. The reader and the making of arrays come in as arguments. Of the runner nothing is proved.

**The figures a second time**, in products and comparisons and without a quotient, for the answer that was returned:

- Rain of a day: hour by hour, from the image with that hour ([rain_laws.ml](rain_laws.ml), `rain_told`).
- Daily means: which pixels count, from the first to the last; missing exactly when no pixel has a value (`day_told`).
- P, Q and net change: the exact sum, missing exactly when a day or a depth is missing, and then with the day or year (`year_told`, `net_told`). P - Q - E = change for each year that has it, and it has one exactly when all three are there.
- Depth: missing exactly for the reasons of the rule and beyond 10 km (`depth_law`).
- ET: which grids are used, missing exactly when a month that is needed has no grid or a part has no value, and the parts over centre or touched cells (`et_law`). A grid counts for as many days as fall to it, whether it has values or not (`weights_told`). The sum of a cell is the sum over the days of the value of the grid of each day ([et_laws.ml](et_laws.ml), [spread.ml](spread.ml)).
- Years and months: from a count of leap years, and with the days of the months written out. The leap years from 1900 to 2140 are those that 4 divides, but for 1900 and 2100 (`leaps_told`). All this is in [calendar.ml](calendar.ml).

**What is refused**, in both directions ([refused.ml](refused.ml), `status_told` in [whole.ml](whole.ml), and [archive.ml](archive.ml)): an input is refused exactly when a number, a length or a pair of equal days is not as the rule asks, and the law gives the place. For the runoff each status says where the file differs, ends or goes on, and that no earlier refusal applies. Each verdict on an archive has its reason, and the earlier reasons do not hold.

**The order of the pixels and the tiles** ([maps.ml](maps.ml)): with the pixels of an accepted input in any other order all figures of all watersheds are the same, and the mean of a map in two tiles comes from the added sums and counts. Only two tiles were proved.

**Reading and printing**: words that spell an input are read as this input and no other, and each number stands where this page says (`order` in [format.ml](format.ml)). For the page that is printed, each figure has a line with its name and number, and there are as many lines as figures (`page_told`), with as many values as days or watersheds (`widths_told`). The characters after the name, read from left to right, give the number and the values back, and `M` exactly for a missing one (`line_told`, [text.ml](text.ml)). A number has one spelling: no 0 in front, and no -0. The order of the lines is not stated.

**No overflow** in the files that are proved, with numbers of 63 bits. The rates of a day are at most 24 × 400,000. A sum over pixels is at most 10⁷ × 10¹¹ = 10¹⁸, so we refuse more than 10¹¹ pixels or images; the rule has no such limit. The sum of a cell of ET stays below 2 × 10⁸ × 14,640 = 3 × 10¹². S can be 3 × 10¹⁸ and 86,400 × S would not fit: S, w and the quotient are numbers without a bound. So are P and Q before they are stored, and 10⁹ × change.

**Two tools for other programs** ([tools.ml](tools.ml)), for any input, with what they refuse in both directions:

- `days_of_hours`, days from hours in any order. It refuses an hour that comes twice, an image that has not one rate for each cell, and rates, `need` or `begin` out of range.
- `zone_mean`, the mean over a zone with its second list of cells, for values of any sign and any two factors. It refuses a cell beyond the grid, a share below 1, and another number of shares than of cells. A mean beyond 63 bits is `Beyond` and not a number. A cell that stands twice counts twice.

The pipeline uses the functions below them, `rain_of` and `Zone_mean.zone_mean`, for which `accept.ml` has checked the input.

## Which law fails

If the definition and the code are wrong together, this law is meant to fail. That was tried with the mistakes in `breaks.py` and not for each word of the table. A mistake in the definition, the code and the law together passes.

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
| Leap years | `leaps_told` |
| P or Q above the limit | `too_much_told`: which of the two; not which year or watershed |
| Each status | `status_told`, `answer_is_for`, `verdict_is_for`, `no_input_told` |
| Status of the process | none: it is in the runner, and `runner_test.py` asks for it |
| The two tools | `found_says`, `rain_says`; what they refuse: `zone_refused`, `hours_refused` |

## Holes

| Kind | What holds it here |
|---|---|
| Refuses everything | `status_told`: a refused input has a place that is not fine, and the same for ids, a row and an archive. `run_is_read`: words that spell an input are not `no_input` |
| Empty after a refusal | A refusal gives no figures at all, as the rule says. The archive is a separate run. A run with too much P or Q does not show the figures of other years |
| Same mistake twice | The table above, and 90 mistakes in definition and code together in `breaks.py`. Others may pass |
| Word shared by a figure and its law | The laws say `item`, `present` and the functions of the calendar as the definitions do. `months_say`, `year_says` and `leaps_told` say what the last are. The sum of a cell is called `daily_sum` and `monthly_sum` in `et_law`, and [et_laws.ml](et_laws.ml) says what these are |
| One direction | Missing, refused and each verdict are said both ways. `too_much_told` gives one year and watershed, and P if both are above the limit. It does not say that the year or the watershed is the first |
| Empty hypothesis | `file` is what the runner promises. If the promise is false, the contract says nothing |
| Unlinked argument | Lengths of lists that belong together are checked, and the ids of RUNOFF are compared. Two pixels of one watershed that change places in one file only are not noticed: `cell` is not in RUNOFF |
| The runner is not proved | [run.ml](run.ml): bytes to numbers, the printing, the status, and four promises. A reader that fills a cut row with 0 would break its promise, and no proof would notice. `runner_test.py`, `test.py` and `edges.py` are examples: `runner_test.py` finds the 9 mistakes in the runner in `breaks.py` |
| May stop | Without memory for an array, or when a list needs too much stack, the program stops. No function was proved to need little stack |

## Trusted

The Vox compiler and Z3, the OCaml runtime, the array library of Vox, and the runner. In the files that are proved an `external` with a claim is an error of the build. [trusted.py](../trusted.py) searches their text for `external`, casts, `assume` and attributes that are not in use, such as one that turns a warning off, and the build ends if it finds one. The build lists the four promises of the runner:

1. `numbers`: there is such a thing as the numbers of RUNOFF.
2. `reads`: the reader returns, and gives the next `n` numbers from its place on, or those that are left.
3. `start`: the first place is 0.
4. `returns`: there is memory for the arrays.

## Not said

- That the inputs are right, or that the rule is.
- Cells of an ET grid, watersheds and rain cells in another order. Only the pixels were taken.
- Which year and watershed is named when several have too much rain or runoff.
- The names of the lines are proved as words. The runner prints them.
- That the maps and the cells of rain are those of the runoff: only the ids are compared.
- The laws hold for each figure. Nobody proved that they allow only one answer; the contract does that, as each figure is equal to its definition.
- Hours beyond 63 bits: the runner takes the largest or smallest number, and two of them count as the same hour twice.

## Tested

| | |
|---|---|
| `test.py`, 900 random inputs (seeds 41 to 43) | figures or refusal equal, and the same input with one mistake refused, also with another id or a runoff file that is cut off; 18,000 archives equal |
| `against_reference.py`, seeds 1 to 3, 40 cases each | equal to a program that another author wrote from the rule: 123 whole inputs, 2,400 periods, 2,406 archives |
| `edges.py` | 258 examples: all 13 of the rule, the points of section 5, both ends of every range and just beyond, and the ids and the end of RUNOFF |
| `runner_test.py` | 26 examples: sizes of both files, long rows, an INPUT of 72 MB, numbers beyond 63 bits, missing files, the status, an output that is closed or a full disk |
| [edges.ml](edges.ml), proved | 1, 2, 5, 10, 12, 13, and 11 without its rain and ET; point 1 of section 5. Examples 3, 4 and 6 to 9 are only run |
| `breaks.py` | 128 of 128 rejected: 90 in definition and code together, 29 in one of the two, and 9 in the runner, which `runner_test.py` finds |
| `speed.py`, arm64 Mac mini | 1,000,000 pixels and 2,922 days, 1,000 watersheds, with other programs running: 182 s and 579 MB, one process. That is 62 ms for a day. Rain is held for all cells and days: 8 bytes each |
