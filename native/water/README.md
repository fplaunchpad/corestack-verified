# Water areas by season, and their report figures

The rule of [`experiments/pipelines/A/rule.md`](../../experiments/pipelines/A/rule.md), from the pixels of the water bodies (sections 2 and 3) or from a published layer (section 4) to the results of section 6, with all four arguments and the refusals of section 5.

```
water/build.sh                 # checks the proofs; needs the Vox compiler in .tools/vox and z3
build/water/edges              # the worked examples of the rule, 53 checks
python3 water/test.py          # 3,022 small inputs against a plain reading of the rule in Python
python3 water/breaks.py        # 57 deliberate mistakes
python3 water/sweep.py         # 813 small changes to the definition, about 25 minutes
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
| `water_kernel.ml` | the code and its proof |
| `run.ml`, `prepare.py` | not proved: reading and printing; making an input from published data |
| `edges.ml`, `test.py`, `breaks.py`, `sweep.py` | tests |

Laws, for an accepted input unless said otherwise:

- **Nothing is lost** (`results_add_up`). For each season and year and for the extent, the results of all watersheds and of the left-over add up to the total of all bodies, if no body lacks it. A result of -1 counts as 0. This holds for both values of `split`, and `body_shared_out` says it for one body.
- **Seasons and extent** (`body_nested`, `shed_nested`). In a year all three seasons are missing, or zaid is at most rabi, that at most kharif, and that at most the extent. This holds for bodies and for watersheds, from pixels and from a layer. No area is negative but -1 (`total_positive`, `shed_positive`).
- **Missing data.** One body without a total makes its watersheds miss it (`gap_spreads`). A watershed without a body has -1 or 0 as `bare` says, and the left-over then has 0 (`without_body`). A year that is there with `gaps` = 1 is there with 0 (`all_is_some`). A year that nobody saw has no water in its sum (`unseen_is_dry`).
- **Shares.** The mean share of water (8a) is from 0 to 1,000,000 or -1, for each season and both values of `base` (`water_range`). For kharif with `base` = 0 it is 1,000,000 or -1 (`kharif_is_all`).
- **A layer.** The extent is recovered from the newest year with an area and a share (`newest_of`), and without such a year it is the total area (`no_year`). Shares made by step 4 give back each area as closely as section 5 asks (`there_and_back`).
- **Rounding** (for all inputs). `R` is the nearest whole number, a half up (`nearest`), and equals `Rounding.Nearest` of the library where that one applies (`as_library`). Equal parts differ by at most one, the first are the larger, and they add up (`one_part`, `given_all`).
- **Order of the pixels** (for all inputs). When two pixels change places, every sum and every answer to a question about the pixels of a body stays the same (`sum_exchange`, `some_exchange`).
- **Acceptance, in both directions.** Accepted input has each number in its range, no watershed twice in a list, a pixel for each body, and each pixel in the list of its body (`list_ok`, `table_ok`, `pixel_ok`, `a_pixel`, `layer_ok`). And when a condition holds at each place, the check of the table says yes (the laws ending in `_from`). The second direction is proved for each table, not for the whole input at once.
- **Number of results.** There is one for each body, watershed and year (`all_the_bodies`, `all_the_sheds`, `all_the_years`).

## What catches a slip in the definition

`sweep.py` makes one small change at a time in `water_spec.ml` and `water_valid.ml`: a comparison, a number, a season, an argument, a field, an index. It leaves the code out and runs the changed definition, as if the same slip were in both.

| Of 755 changes that compile as OCaml | |
|---|---|
| Vox refuses the definition itself, such as an index out of range | 63 |
| a law fails | 527 |
| all laws hold, and `test.py` finds a wrong answer | 158 |
| nothing notices | 7 |

The seven change nothing in a result: four are the value for a year or list that does not exist, two replace -1 by another number that also does not count as cropped land, and one skips the search for a repeated watershed in a list of one. The changes to `water_spec.ml` were run before the last laws were added, so the laws may catch a few more of them than this says. The sweep ends with status 1 because of these seven.

What only the tests catch is mostly what the words fix and nothing else does: which classes are water or data, the limits of section 2, and which areas make up the cropped land. 8b, 8c and 8d have no law of their own, except that the sums and the rounding in them are those of 8a.

The tests and the definition have one author. They find slips. They do not find a rule that was read wrongly.

## What is not proved

- That the definition says what the words say.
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
