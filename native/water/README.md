# Water areas by season, and their report figures

The rule of [`experiments/pipelines/A/rule.md`](../../experiments/pipelines/A/rule.md), from the pixels of the water bodies (sections 2 and 3) or from a published layer (section 4) to the results of section 6, with all four arguments and the refusals of section 5.

```
water/build.sh                 # checks the proofs; needs the Vox compiler in .tools/vox and z3
build/water/edges              # the worked examples of the rule, 53 checks
python3 water/test.py          # 3,022 small inputs against a plain reading of the rule in Python
python3 water/breaks.py        # 109 deliberate mistakes
python3 water/sweep.py         # 813 small changes to the definition, about 20 minutes
build/water/water INPUT.txt    # the program
```

## What is proved

One contract covers the calculation from the input to the results, in `water_kernel.ml`:

```ocaml
let (answer_of @ total) (i : sorted) : {a : answer | a === answer i}
```

`answer i` is `Refused` when the input is not accepted, and otherwise `Accepted` with every result, in order. `sorted` asks for fewer than 10^18 bodies. No other condition is needed: an input that breaks a rule of section 5 gives `Refused`. The code ends for every input as long as memory lasts, no index is out of range, and no area or figure overflows, since these are whole numbers without a bound.

The definition follows the steps of the rule and can be run. It would go through all pixels again for every body and total. The code sorts the pixels into bodies once, and answers the three questions of step 7 in one pass. The proof is mostly about these two. Steps 4, 5 and 8, the formulas of section 4 and most checks run the definition itself: there the contract says only that nothing else is done, and a slip in the definition is a slip in the program. The laws, the examples and the tests are there for that. See [what catches a slip](#what-catches-a-slip-in-the-definition).

| File | What it holds |
|---|---|
| `water_spec.ml` | the definition of the results |
| `water_valid.ml` | the definition of an accepted input, and `answer` |
| `water_laws.ml` | rounding, and how a body is shared out |
| `water_accept.ml` | what acceptance means for any one place of the input |
| `water_figures.ml` | what holds between the results |
| `water_whole.ml` | what holds for the whole answer: which input is accepted, what is missing and why, which result stands where |
| `water_kernel.ml` | the code and its proof |
| `run.ml`, `prepare.py` | not proved: reading and printing; making an input from published data |
| `edges.ml`, `test.py`, `breaks.py`, `sweep.py` | tests |

Laws, for an accepted input unless said otherwise. After each group stands a mistake that it catches when definition and code both make it.

- **Accepted, in both directions.** Accepted input has each number in its range, no watershed twice in a list, a pixel for each body, and each pixel in the list of its body (`list_ok`, `table_ok`, `pixel_ok`, `a_pixel`, `layer_ok`). Input that meets the conditions of section 5 is accepted, with the limits written as numbers (the laws `takes_…`, from the checks of each table that the laws ending in `_from` build). Two families of inputs are accepted up to the limits, with their areas given (`one_pixel`, `one_shape`), so no law is about nothing. *A program that refuses more than 50 years, or every layer.*
- **Limits on areas.** All extents together, and each total of a body, are at most 10^14 cm² (`bodies_fit`, `body_fits`). The kharif area of a layer differs from the one in the results by at most 1 + extent / 1,000,000 (`area_agrees`), and any such difference is allowed (`takes_difference`). *A sum that is not checked, or a wider tolerance.*
- **Missing, in both directions.** A total from pixels is missing only because of a pixel without data, and the law gives the pixel (`why_missing`); such a pixel makes it missing (`gone_is_missing`). For a watershed the cause is a body with a part in it (`gap_spreads`, `gap_has_cause`), and with no part `bare` decides (`bare_decides`). A year in which one of the tables of its cropped land has no number does not count in 8b (`value_of_year`). *A missing number that counts as 0, or a gap that spreads too far.*
- **Which result stands where.** Result number `b` is that of body `b`, and number `w` that of watershed `w` with its own cropped land (`body_result_of`, `shed_result_of`, `left_over_of`). There is one for each body, watershed and year. *Watersheds in reverse order, or the land of watershed 1 for all.*
- **Nothing is lost** (`results_add_up`). For each season and year and for the extent, the watersheds and the left-over add up to the total of all bodies, if no body lacks it. This holds for both values of `split`, and `body_shared_out` says it for one body.
- **Seasons and extent.** In a year all three seasons are missing, or zaid is at most rabi, that at most kharif, and that at most the extent, for bodies and watersheds (`body_nested`, `shed_nested`). The same order holds in 8a and 8c, and 8d is from 0 to 10,000 or -1 (`figures_in_order`). No area is negative but -1. *Two seasons that change places.*
- **Figures 8a to 8d.** A year counts exactly when the water is there and, for a share, what it is compared with is above 0 (`value_of_year`). A figure is -1 when no year counts, 0 when all years that count are dry, and 1,000,000 when the water is all of the whole in each of them (`idle_figure`, `dry_figure`, `full_figure`). A mean of equal areas is that area (`steady_area`). The mean and the ratio are the nearest whole numbers (`mean_nearest`, `ratio_nearest`). In 8b the land of a season is the sum of its own cells of the tables, in that watershed and year (`whole_of`). *Land with two crops counted twice, a dry year left out, a mean rounded down.*
- **A layer.** A given extent is the extent (`given_extent`). One that is missing or 0 comes from the newest year with an area and a share, and without such a year from the total area (`extent_recovered`, `newest_of`, `no_year`). Shares made by step 4 give back each area as closely as section 5 asks (`there_and_back`).
- **Rounding** (for all inputs). `R` is the nearest whole number, a half up (`nearest`), and equals `Rounding.Nearest` of the library where that one applies. Equal parts differ by at most one, the first are the larger, and they add up (`one_part`, `given_all`).
- **Order of the pixels** (for all inputs). When two pixels change places, every sum and every answer to a question about the pixels of a body stays the same (`sum_exchange`, `some_exchange`).

## What catches a slip in the definition

`breaks.py` plants 109 mistakes: 27 in the code alone, the others in the definition or in both. 70 of them are grouped by eight kinds of hole that a contract can have, such as a program that refuses everything, a condition that says when a flag may be set and not when it must be, or a result of the wrong length. Vox rejects all of them.

`sweep.py` makes one small change at a time in `water_spec.ml` and `water_valid.ml`: a comparison, a number, a season, an argument, a field, an index. It leaves the code out and runs the changed definition, as if the same slip were in both.

| Of 755 changes that compile as OCaml | |
|---|---|
| Vox refuses the definition itself, such as an index out of range | 63 |
| a law fails | 689 |
| all laws hold, and `test.py` finds a wrong answer | 0 |
| nothing notices | 3 |

The three change nothing in a result: two are the value for a year or a list that does not exist, and one skips the search for a repeated watershed in a list of one. The sweep ends with status 1 because of these three. The numbers are of one full run, with line 160 of `water_spec.ml` and line 113 of `water_valid.ml` run again after the last two laws were added.

A slip of one word or number is a narrow kind of mistake. Many laws have a limit or a class table in them that was copied from the rule, so they catch a slip and not a wrong reading.

The tests and the definition have one author. They find slips. They do not find a rule that was read wrongly.

## What is not proved

- That the definition says what the words say.
- That an input is accepted exactly when section 5 says so, in one statement over all places. The laws go from the places to each table, and from the tables to the input.
- That any order of the pixels gives the same results. Every order comes from exchanges of two, but this step, and the step from sums to the whole answer, are not proved. The pixels of Chintamani in random order give the same output.
- Reading the file and printing (`run.ml`), and everything in `prepare.py`: the conversion of hectares and percent, which pixels are in a body or watershed, and the area of a pixel.
- The Vox compiler, Z3, the run-time system and its `Bigint`, which is C code, are trusted.

## The input file

Whole numbers and words, separated by blanks or ends of line. The words are written as shown and in this order. `n` is the number of years, oldest first, `W` of watersheds, `B` of bodies, `P` of pixels.

```
years n
watersheds W
gaps 0
split 0
base 0
bare 0
bodies B
m w1 ... wm            B lines: the length of the list of a body, and the list
only_kharif            then n lines of W areas in cm2: one crop in kharif
only_other             then n lines of W: one crop outside kharif
double                 then n lines of W: two crops
triple                 then n lines of W: three crops
```

Then, from pixels:

```
pixels P
area body watershed c1 ... cn        P lines, with the class in each year
```

Or from a layer, with areas in cm² and shares in ten-thousandths of a percent, and -1 for a missing one:

```
layer
extent                 then one line of B
total                  then one line of B
area                   then n lines of B
k                      then n lines of B
kr                     then n lines of B
krz                    then n lines of B
```

A file that cannot be read this way, has a negative count or length, or has a number outside -2^62 to 2^62 - 1, ends with a message and status 2. That is not the answer of the rule.

The output is the one word `refused`, or

```
body b class extent, 3 n areas, 3 n shares of the extent                                       B lines
watershed w extent, 3 n areas, 3 of 8a, 3 of 8b, 2 of 8c, 8d                                   W lines
left extent, 3 n areas
```

with blanks only and no commas. Triples are kharif, rabi, zaid, year after year.

## How the words were read

- **Left-over with `split` = 1.** A body has a part there if its list has a 0 or if one of its pixels lies in 0. So a missing total makes the left-over -1 in both cases. Several 0s in a list count once here.
- **Sum of the extents of a layer.** A missing extent adds nothing.
- **"A year has `A`".** `A` is not -1. An `A` of 0 is checked too.
- **Order of rabi and kharif, and the check of `A`,** apply only in years with all three shares.

## Real data

Chintamani: 2,676 bodies, 9 years, 114 watersheds. `prepare.py` makes the inputs from the published layer, or from the land cover inside the published shapes, and compares the bodies with the layer.

| | Largest difference from the layer | Time |
|---|---|---|
| From the layer | extents, shares and size classes: none; area in kharif: 0.49 m² | 0.2 s |
| From 393,345 pixels, `split` = 0 | see below | 0.7 s |
| From the same pixels, `split` = 1 | the same bodies | 3.5 s |

Times are of single runs with reading and printing, on an Apple M4 Pro with other work on it. The time for the watersheds grows with bodies × watersheds.

From the pixels, 24 bodies have another extent than the layer, by more than 1 m². All 24 lie at the edge of the watersheds, where the published layer cuts the shape and keeps the area of the whole body. For the other 2,652 bodies all areas agree within 0.49 m², all shares within one unit, and all size classes.

From a layer the areas and shares are calculated from its own shares, so that agreement says little. The figures of the watersheds were not compared with anything: there is no published sheet here.

## Blocks

Used: `library/values.ml` (`item`, `get`), and `library/rounding.ml` in one law.

| Block | Did not fit | Smallest change |
|---|---|---|
| `rounding.ml`, `divide` | 1,000,000 × an area of 10^14 is above an `int` | a dividend in `Bigint` |
| `shares.ml` | parts up to 4 × 10^12 for a millionth, and 10^14 is needed. The unit is right | the same |
| `means.ml` | values up to 10^12. Areas go to 10^14, and shares of cropped land to 10^16 | sums in `Bigint`, or a bound on value × places that the caller gives |
| `ratios.ml` (8d) | the unit of 1 in 10,000 is there, but the values stop at 10^12 and the first sum at 4 × 10^14. Here it goes to 10^16 | the same |
| `levels.ml` | it fits. Three cuts in the text of the definition are shorter than an array and the proof about it | a scale that can be written in a definition |
| `areas/zone.ml` | sums by class in rows of one pixel area. Here the total is over a body, by season or by any year | pixels with their own area, and a test in place of one code |
| `runoff/arith.ml` | products up to 4 × 10^18, and 10^20 is needed | none: `Bigint` does this |
