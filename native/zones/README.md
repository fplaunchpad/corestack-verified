# Water bodies from maps of land cover, and their zones of influence

The program finds the water bodies in yearly maps of land cover, with their pixels, area, centre and zone of influence. It also gives the centre, area and zone of an outline, the zone around a given centre, and the years of a window. It follows [rule_1.md](../../experiments/coverage/zones/rule_1.md), all sections. It is written and proved in Vox, and the numbers that are not fractions are proved in Lean with Mathlib.

    ./build.sh            # proves with Vox (about 30 s), builds, runs 180 examples
    ./build.sh lean       # the same, and the proofs in Lean (unpacks 3 GB and removes them)
    python3 -I breaks.py  # deliberate mistakes, each of which has to be rejected (about 5 minutes; with `lean` the 17 in real_spec.ml)

Everything is built in `native/build/zones_proof`; the program is `build/zones` there.

## What is proved

`Program.run` takes the characters of the input file and the maps. Its contract, `is_output`, says that the lines and the numbers of the pixels are those of an answer that is `right` for this input. `right` is the definition, in the `*_spec.ml` files. That it says what the rule says is shown by the laws, which state each figure once more in other words. A law holds for every input and is about what the program returns.

| Part of the rule | Law |
|---|---|
| Two wet pixels with a number have the same one exactly when there is a walk over wet pixels between them, for 4 and for 8 neighbours | `walk_one_number`, `one_number_walk` (which gives the walk), `neighbours` |
| A wet pixel without a number can reach fewer than `least` pixels, and one with a number at least `least`. A dry pixel has no number | `left_out_is_small`, `kept_is_large`, `numbered_is_wet` |
| Bodies are in the order of their first pixels, and no number is passed over | `in_order`, `numbers_used`, `no_more_numbers` |
| Which pixels are wet, for the years used and both values of `gap` | `wet_when`, `dry_when`, `dry_without_water`, `wet_when_known` |
| The order of the years does not matter with `all`. There is one right answer | `order_of_years` (two neighbouring years change places), `same_answer` |
| Number of pixels, area and centre of a body, by a sum over rows and columns | `figures_right`, `centre_within` |
| More than 2 degrees, in both directions | `wide_when`, `pair_when_wide` |
| Every reason to refuse a run holds when it is given, and a run for which none holds is accepted | `refused_is_wrong`, `accepted_is_right`, `right_is_accepted` |
| Outlines: triangle, rectangle, direction, repeated corner, empty ring, holes, moving the outline | `outline_laws.ml` |
| Refusals of an outline in both directions, and its figures | `refusal_laws.ml` |
| The point of a zone; a larger radius loses none | `north_south`, `east_west`, `larger_radius` |
| Windows: a year counts when some day (`accept`) or every day (`whole`) of it is in the window | `window_laws.ml` |
| Numbers in texts: every text with a value has the form of section 11, and the value of its digits | `decimal_laws.ml` |

**The numbers that are not fractions.** `real_spec.ml` works them out in whole numbers without a bound. `lean/Results.lean` says, for every area from 1 to 10^15 cm² and every latitude up to 60 degrees:

- the bounds are 10^-12 mm on either side for the radius and for `m`, and 10^-9 mm for `kx` and `ky`, and the number of the rule is between them;
- when `sure` is true, `R`, `kx`, `ky`, the area of the zone and `beyond` are exactly the numbers of the rule, for all three values of `round`. When it is false, `R` is at most half a unit and 10^-12 mm from the value, so it is one of the two whole numbers on either side;
- with `none` and with `whole` a larger area never has a smaller radius, whether `sure` is true or not.

`laws.ml` proves in Vox that every zone that is given out has an area and a latitude in these ranges.

**The step between Vox and Lean is not proved.** Both speak of the same file: `lean/translate.py` writes `real_spec.ml` in Lean, and Vox compiles it. So no statement is compared by eye. But the translator (about 100 lines) is trusted, and so is that the whole numbers of Vox and of Lean, with their division, are the same. All divisors are above 0.

## What is trusted

- Vox and Z3; Lean, Mathlib and its three usual axioms; the translator.
- The array and text files of `.tools/vox/verification/library`, and one external of `maps_spec.ml`, the code of a character.
- `run.ml`, which reads files and prints: about 40 lines, tested only.
- `Format_`, the reading of the lines, is total code that is its own definition. The proof says that the answer belongs to what it reads. That it reads what this page says is tested by the examples. Proved are the numbers in it.

## Not said

- It ends for every input, except for making new arrays (`Fill.blank`, `Iarray.init`), which stop the program when memory runs out. The functions that call them (`blank`, `tally`, `table`, `find_bodies`, `array_of`, `run`) are not marked `total` for this reason.
- Nothing is proved about speed or memory. A map of 50,000 by 50,000 pixels is accepted by the proof but needs about 150 GB.
- That `sure` is always true is not known. It was true for 90,000 areas with the three roundings, for 60,001 latitudes and, for the area of the zone, for every radius from 1 to 2,760,000 mm.
- That 1.0 and 1.00 give the same result is not stated as a law. All positions of a map or an outline are exact fractions with one common denominator.
- That `second` can fall is only shown by the examples 23 and 24.

## Holes

| Hole | What holds it here |
|---|---|
| Refuses everything | `right_is_accepted` for maps; the contract of an outline is an equation in both directions with `wrong`, and `refused_rightly`, `ring_far`, `wide_apart`, `few` say it in other words; for windows the laws `accepted`, `whole` and `refuse`. Whether a file is readable is held by the examples only |
| Empty after a refusal | An accepted run has its bodies: `numbers_used`, `no_more_numbers`. The lines of a refusal have a name and no figures, by `lines_of` |
| Same mistake twice | The laws; `breaks.py` plants 37 mistakes in definition and code together, and 17 in `real_spec.ml`. It sees that a proof in a file of laws fails, which is not a proof that the law is false. Not held by a law: the words of the format and the order of the numbers in a line |
| One direction | Walks, refusals, wide bodies, wet pixels, windows and forms of numbers are stated both ways |
| Length or outside | The number of a place outside the map is -1 (`number_is`); the length of the numbers is that of the map (`found_right`) |
| Empty hypothesis | The laws about bodies ask for `accepted`, and `right_is_accepted` shows when it holds. The examples run through all of them. That an accepted input exists is shown by the examples, not by a proof |
| Claims too much | `sure` is proved to be right when true. Nothing says that it is ever true, except the examples |
| Unlinked argument | `right` takes every argument from what was read. Mistakes in this are planted in `breaks.py` |
| The runner is not proved | Nothing but the runs. It is short and does no arithmetic |
| May stop or never end | `total`, except where memory runs out, see above. The recursions over lists are as deep as a list of rows, corners or bodies is long; none is as deep as a body is large |

## How unclear words were read

- When several reasons to refuse hold, the first is given: for maps in the order of section 9; for an outline few corners, corner out of range, too wide, no area, centre out of range, area out of range.
- A map with 0 or more than 50,000 rows or columns is refused as `do_not_fit`.
- A first corner that is repeated at the end is not counted as one of the 3 corners.
- "Spaces" around a stored area are the character 32 only.
- A year is given as Y2 = 0 to 9998 or Y1 = 1 to 9999, so that its day is a date of the calendar.
- A body from maps that is too wide or too large is a line of its own among the others.

## Files

**Input**: a text file with one value on each line and no empty lines, except where a stored area is meant. Positions and steps are decimals of any length, also like `1e-05`, with a power of 10 between -400 and 400. The first line is the kind of job. A file that does not follow this gives `unreadable`.

    zones INPUT                          for outlines, window and circle
    zones INPUT NUMBERS INSIDE MAP...    for bodies

`bodies`: rows, columns, `x0`, `y0`, `dx`, `dy`, `all` or `but_last`, `ignore` or `strict`, `8` or `4`, `least`, `none` or `second` or `whole`, and then the area of a pixel in cm² for each row. INSIDE and each MAP are files with one byte for each pixel, row after row from the north, the oldest year first. In INSIDE 0 is outside. NUMBERS is written: 4 bytes for each pixel, the lowest first, with the number of its body or -1.

`outlines`: how many, and for each: `body` or `watershed`; `stored` or `shape`; the rounding; the stored area as `=` with its text behind it, or `-` for none; the number of parts; for each part the number of rings; for each ring the number of corners, and for each corner a line for `x` and one for `y`. For a watershed lines 2 to 4 are not looked at.

`window`: year, month and day of the first date, or three times `none`; the year in place of it, or `none`; the same four lines for the last date; `accept`, `whole` or `refuse`.

`circle`: longitude and latitude of the centre in whole 10^-9 degrees, area in cm², rounding, number of points, and `x` and `y` of each point in degrees.

**Output**, on lines with a name and whole numbers. Positions are in 10^-9 degrees, 1 is true.

| Line | Numbers |
|---|---|
| `accepted` | first line for bodies and outlines |
| `body` | its number, pixels, area, x, y, and *zone* |
| `too_wide`, `too_large` | number of the body, pixels: this body is refused |
| `centre` | number of the outline from 0 on, x, y |
| `zone` | number of the outline, x, y, area of the outline, area used, and *zone* |
| `circle`, `inside` | *zone*; for each point whether it is in the zone |
| `years` | first and last year |
| `refused REASON` | nothing, or the number of the outline |

*zone*: `kx`, `ky`, both sure; `R`, sure; area of the zone, `beyond`, both sure.

## Speed

On an Apple M-series Mac mini nine maps of 5,000 by 5,000 pixels with 12,000 bodies take 8 s and 1.7 GB, and one body in the form of a snake of 12.5 million pixels takes no longer. A zone takes about 0.25 ms, so that a map with a million bodies takes 5 minutes.
