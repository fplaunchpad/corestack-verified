# Water areas by season, and their report figures

The rule of [`experiments/pipelines/A/rule.md`](../../experiments/pipelines/A/rule.md), from the pixels of the water bodies (sections 2 and 3) or from a published layer (section 4) to the results of section 6, with all four arguments and the refusals of section 5.

```
water/build.sh                 # checks the proofs; needs the Vox compiler in .tools/vox and z3
build/water/edges              # the worked examples of the rule, 53 checks
python3 water/test.py          # 3,022 small inputs against a plain reading of the rule in Python
python3 water/breaks.py        # 180 deliberate mistakes, about a minute and a half
python3 water/sweep.py         # 813 small changes to the definition, about 20 minutes
build/water/water INPUT.txt    # the program
```

## What is proved

One contract covers the calculation from the input to the results, in `water_kernel.ml`:

```ocaml
let (answer_of @ total) (i : sorted) : {a : answer | a === answer i}
```

`answer i` is `Refused` when the input is not accepted, and otherwise `Accepted` with every result, in order. `sorted` asks for fewer than 10^18 bodies. No other condition is needed: an input that breaks a rule of section 5 gives `Refused`. The code ends for every input as long as memory lasts, no index is out of range, and no area or figure overflows, since these are whole numbers without a bound.

The definition follows the steps of the rule and can be run. It would go through all pixels again for every body and total. The code sorts the pixels into bodies once, and answers the three questions of step 7 in one pass. The proof is mostly about these two. Steps 4, 5 and 8, the formulas of section 4 and most checks run the definition itself: there the contract says only that nothing else is done, and a slip in the definition is a slip in the program. The second description below, the laws, the examples and the tests are there for that.

| File | What it holds |
|---|---|
| `water_spec.ml` | the definition of the results |
| `water_valid.ml` | the definition of an accepted input, and `answer` |
| `water_laws.ml` | rounding, and how a body is shared out |
| `water_accept.ml` | what acceptance means for any one place of the input |
| `water_second.ml` | the second description of every result, and the proof that both agree |
| `water_refused.ml` | every reason to refuse an input, and the proof that an input is refused exactly when one holds |
| `water_figures.ml` | what holds between the results |
| `water_whole.ml` | what holds for the whole answer: limits, what is missing and why, which result stands where |
| `water_text.ml` | the lines that are printed, what each number in them is, and the check of an input against its text |
| `water_groups.ml` | the places of a list sorted into one group for each key: each is in the group of its key as often as in the list, and in no other; a group of a falling list is falling |
| `water_kernel.ml` | the code and its proof |
| `run.ml`, `prepare.py` | not proved: characters to words, words to an input, numbers to characters; making an input from published data |
| `edges.ml`, `test.py`, `breaks.py`, `sweep.py` | tests |

### Every result twice

`water_second.ml` describes every result again. The two descriptions are equal for every accepted input, whatever the number of years, pixels, bodies and entries.

| Result | Second description | Equal by |
|---|---|---|
| rounding | the quotient, and one more if the remainder is a half or more | `near_is` |
| areas and extent of a body, from pixels | one pass that counts the pixels with and without data. A class is a number of seasons with water, and the extent has the pixels with at least one in their wettest year | `body_is` |
| the same from a layer | the number of the newest year with an area and a share, then the formulas of section 4 | `body_is` |
| shares of the extent, size class | `percent`, and the number of limits that are reached | `percent_is`, `class_is` |
| areas and extent of a watershed, and the left-over | the number of its bodies, of those without the total, and the parts of the others. An equal part is the quotient, and one more for the first entries | `shed_is` |
| 8a, 8b, 8c | the values and their number in one pass over the years | `mean_is` |
| 8d | sum over sum from the same pass | `ratio_is` |

Some parts are the same formula in other words, since there is only one way to say them: which area is compared with which (`base`), the sums of cropped land, the order in which section 4 looks for an extent, the sums over the years of 8d, the parts by pixels, and every limit and class. There the second description catches a slip and not a wrong reading. Both also share `cell`, `line` and `list_of`, which look up a place in a table.

`water_refused.ml` does the same for section 5. It names 24 reasons, each with its place: the year, body, pixel, watershed or entry. An accepted input has none of them (`no_fault`), and for a refused one `find_fault` gives one that holds. The limits are written as numbers.

`water_text.ml` follows the results to the printed line. For every number of every line it says which result of the second description it is, and that the line ends there (`body_line`, `shed_line`, `left_line`). The lines of the bodies come first, then the watersheds, then the left-over (`line_of_body`, `line_of_shed`, `line_of_left`, for fewer than 10^18 watersheds).

### Other laws

These hold for an accepted input unless it is said otherwise. They relate results to each other instead of giving a formula for one.

- **Nothing is lost** (`results_add_up`). The watersheds and the left-over add up to the total of all bodies.
- **Seasons and extent.** All three seasons are missing, or zaid is at most rabi, that at most kharif, and that at most the extent, for bodies and watersheds (`body_nested`, `shed_nested`). The same order holds in 8a and 8c, and 8d is from 0 to 10,000 or -1 (`figures_in_order`).
- **Limits.** All extents together are at most 10^14 cm² (`bodies_fit`). The kharif area of a layer is as near to the published one as section 5 asks (`area_agrees`).
- **Missing.** A missing total comes with the pixel or the body that is the cause (`why_missing`, `gap_has_cause`).
- **Rounding** (for all inputs). `R` is the nearest whole number, a half up (`nearest`), and equals `Rounding.Nearest` of the library where that one applies. The equal parts of a total add up to it (`given_all`).
- **A layer from pixels.** Shares made by step 4 give back each area as closely as section 5 asks (`there_and_back`).
- **Order of the pixels** (for all inputs). When two pixels change places, every sum and every answer to a question about the pixels of a body stays the same (`sum_exchange`, `some_exchange`).

Some laws speak only of a special input. Alone they would let a mistake pass that needs two of something. The second description covers the general case of each:

| Law | Only when | General form |
|---|---|---|
| `one_pixel`, `one_shape` | one body and one year, from one pixel or one layer line. They show that accepted input exists | `body_is` |
| `results_add_up`, `body_shared_out` | no body, or not this one, lacks the total | `shed_is` |
| `dry_figure`, `full_figure`, `steady_area`, `idle_figure` | all years that count are alike, or none counts | `mean_is` |
| `kharif_is_all` | `base` = 0 | `mean_is` |
| `data_gives_extent`, `in_extent` | one direction: data give an extent, water is in it | `body_is` |
| `crops_ok`, `crops_small`, `layer_ok` | the range of one number, without the gap from 1 to 9,999 and without the size of the table | `no_fault` |
| `newest_of`, `no_year` | some year has an area and a share, or none has | `extent_is` |

Laws that only repeat a line of the definition are `given_extent`, `extent_recovered`, `without_body`, `value_of_year` and the laws `takes_…`. They catch a slip.

## What catches a slip in the definition

`breaks.py` plants 180 mistakes. 171 are in the proved files: 11 in the grouping of the pixels, 37 in the code of the calculation alone, 7 in the lines of the output, the others in the definition or in the definition and the code. Vox has to reject each at the law or function that is named with it. 67 of them are the changes of two reviewers that Vox once accepted, here or in a copy with weaker contracts. The other 9 are in `run.ml`, one of them in the format as well. The program then stops because the input is not that of the text, or it prints another text for one of 40 inputs of `test.py`.

`sweep.py` makes one small change at a time in `water_spec.ml` and `water_valid.ml`: a comparison, a number, a season, an argument, a field, an index. It leaves the code out and runs the changed definition, as if the same slip were in both.

| Of 755 changes that compile as OCaml | |
|---|---|
| Vox refuses the definition itself, such as an index out of range | 63 |
| the second description fails (`water_second.ml`, `water_refused.ml`), with the laws before it taken as proved | 587 |
| only another law fails, or a law that the second description uses | 102 |
| all proofs hold, and `test.py` finds a wrong answer | 0 |
| nothing notices | 3 |

The three change nothing in a result: two are the value for a year or a list that does not exist, and one skips the search for a repeated watershed in a list of one. The sweep ends with status 1 because of these three. A slip of one word or number is a narrow kind of mistake.

The two descriptions, the laws and the tests have one author. They find slips. They do not find a rule that was read wrongly. `compare.py` compares the program with a second program, in `reference/water`.

## What is not proved

- That the definition says what the words say.
- That any order of the pixels gives the same results. Every order comes from exchanges of two, but this step, and the step from sums to the whole answer, are not proved. The pixels of Chintamani in random order give the same output.
- In `run.ml`: which characters make a word or a number, the names of the words, and how a number or the first word of a line is printed. Its step from words to an input is not proved, but `reads` in `water_text.ml` compares the input with all words of the file before anything is calculated, and the program stops if they differ. `reads` is the definition of the format below, and only the tests check that it says the same.
- Everything in `prepare.py`: the conversion of hectares and percent, which pixels are in a body or watershed, and the area of a pixel.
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
| From 393,345 pixels, `split` = 0 | see below | 1.1 s |
| From the same pixels, `split` = 1 | the same bodies | 4.5 s |

Times are processor time of single runs with reading and printing, on an Apple M4 Pro with other work on it. The time for the watersheds grows with bodies × watersheds.

From the pixels, 24 bodies have another extent than the layer, by more than 1 m². All 24 lie at the edge of the watersheds, where the published layer cuts the shape and keeps the area of the whole body. For the other 2,652 bodies all areas agree within 0.49 m², all shares within one unit, and all size classes.

From a layer the areas and shares are calculated from its own shares, so that agreement says little. The figures of the watersheds were not compared with anything: there is no published sheet here.

## Blocks

Used: `library/values.ml` (`item`, `get`) and `library/rounding.ml` in one law.

| Block | Did not fit | Smallest change |
|---|---|---|
| `rounding.ml`, `divide` | 1,000,000 × an area of 10^14 is above an `int` | a dividend in `Bigint` |
| `shares.ml` | parts up to 4 × 10^12 for a millionth, and 10^14 is needed. The unit is right | the same |
| `means.ml` | values up to 10^12. Areas go to 10^14, and shares of cropped land to 10^16 | sums in `Bigint`, or a bound on value × places that the caller gives |
| `ratios.ml` (8d) | the unit of 1 in 10,000 is there, but the values stop at 10^12 and the first sum at 4 × 10^14. Here it goes to 10^16 | the same |
| `levels.ml` | it fits. Three cuts in the text of the definition are shorter than an array and the proof about it | a scale that can be written in a definition |
| `areas/zone.ml` | sums by class in rows of one pixel area. Here the total is over a body, by season or by any year | pixels with their own area, and a test in place of one code |
| `runoff/arith.ml` | products up to 4 × 10^18, and 10^20 is needed | none: `Bigint` does this |
