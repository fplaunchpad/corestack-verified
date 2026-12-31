# Water bodies from maps of land cover, and their zones of influence

The program finds the water bodies in yearly maps of land cover, with their pixels, area, centre and zone of influence. It also gives the centre, area and zone of an outline, the zone around a given centre, and the years of a window. It follows [rule_1.md](../../experiments/coverage/zones/rule_1.md), all sections. It is written and proved in Vox, and the numbers that are not fractions are proved in Lean with Mathlib.

    ./build.sh            # proves with Vox (about a minute), builds, runs 196 examples and the program 600 times on files
    ./build.sh lean       # the same, and the proofs in Lean (unpacks 3 GB and removes them)
    python3 -I breaks.py  # deliberate mistakes, each of which has to be rejected (about 30 minutes; with `lean` the 17 in real_spec.ml and the 3 in the statements of Lean)

Everything is built in `native/build/zones_proof`; the program is `build/zones` there.

## What is proved

`Program.plan` reads the characters of the input file, and `Program.run` takes what was read and the maps. Its contract, `is_output`, says that the lines and the numbers of the pixels are those of an answer that is `right` for what was read. `right` is the definition, in the `*_spec.ml` files. Laws say the parts of the rule in the table below in other words, or write them out once more from the text of the rule. They hold for every input and are about what the program returns. "Not said" lists what no law says, and the laws that are close to the definition.

| Part of the rule | Law |
|---|---|
| Two wet pixels with a number have the same one exactly when there is a walk over wet pixels between them, for 4 and for 8 neighbours | `walk_one_number`, `one_number_walk` (which gives the walk), `neighbours` |
| A wet pixel without a number can reach fewer than `least` pixels, and one with a number at least `least`. A dry pixel has no number | `left_out_is_small`, `kept_is_large`, `numbered_is_wet` |
| Bodies are in the order of their first pixels, and no number is passed over | `in_order`, `numbers_used`, `no_more_numbers` |
| Which pixels are wet, for the years used and both values of `gap` | `wet_when`, `dry_when`, `dry_without_water`, `wet_when_known` |
| The order of the years does not matter with `all`. There is one right answer | `order_of_years` (two neighbouring years change places), `same_answer` |
| Number of pixels, area and centre of a body, by a sum over rows and columns | `figures_right`, `centre_within` |
| More than 2 degrees, in both directions | `wide_when`, `pair_when_wide` |
| Every reason to refuse a run holds when it is given and none before it does, and a run for which none holds is accepted | `refused_is_wrong`, `first_refusal`, `accepted_is_right`, `right_is_accepted` |
| Outlines: triangle, rectangle, direction, repeated corner, empty ring, moving the outline. Every hole is taken away once and every part added once, wherever it stands and however many there are | `outline_laws.ml`, there `hole_taken`, `part_added` |
| Refusals of an outline in both directions, the first reason that holds, and the figures. How many corners a ring has: one less when the last one has both numbers of the first | `refusal_laws.ml`, there `first_reason`, `corners_counted` |
| The zone is a circle: for every point, by the squares of its distances to the east and to the north. A larger radius loses no point, and no point is left out that is nearer in both directions than one inside | `north_south`, `east_west`, `larger_radius`, `nearer`, `circle` |
| The area of the zone, `beyond` and `sure` belong to the radius that is given out, and that one is the radius of the asked rounding | `figures_of_radius` |
| `sure` is true exactly when both bounds have the same nearest whole number | `sure_exactly`, `scales_sure_exactly` |
| The scales are those of the latitude of the centre that is given out, for bodies, outlines and circles | `bodies_given`, `outline_given`, `circle_given` in `laws.ml` |
| Windows: a year counts when some day (`accept`) or every day (`whole`) of it is in the window. A year in place of a date is its 1 July or the 30 June after it. Which years have a 29 February, for every year, by counting them | `window_laws.ml`, there `year_is_date`, `leap_counted` |
| Numbers in texts: every text with a value has the form of section 11, and the value of its digits | `decimal_laws.ml` |
| A stored area is a number between spaces, with at most 40 characters in all, and has the value of that number. No other text has one | `stored_between`, `stored_is`, `stored_form` |
| A byte of INSIDE, of a map or of the input is its code, for each of the 256 codes. With one map and `ignore` a pixel is wet when its code in INSIDE is not 0 and that in the map is 2, 3 or 4 | `byte_told`, `pixel_told` in `laws.ml` |
| Exactly the files that are described under "Files" are read. Each of them is read as what it means: every position exactly, every word and number in its place. For each file that is read there is such an input, so a file that is answered with `unreadable` is none of them | `read_as_meant`, `only_meant`, `unreadable_told` in `reading_laws.ml`; for the whole program `unreadable_file`, `readable_file` |
| Every input can be written, with line feeds and with returns, if the lines that are not looked at and the stored areas have no return in them | `can_be_written` |
| A reader who cuts the printed page at its blanks and line feeds finds the words and numbers of the answer, and nothing else. A number has no plus and no 0 in front | `page_told`, `written_one_way` |
| Which figure stands where in a line, and which line belongs to which body or outline | `body_told`, `outline_told`, `circle_told`, `years_told`, `refusal_told`, `accepted_told` |
| The numbers of the pixels are given out for every accepted map, also without a body. Their four bytes, read with the lowest first, are the number | `numbers_given`, `bytes_told` |
| Each value that was read goes where it is meant: the head of the maps, the areas of the rows, the ends of a window, the points | `maps_given`, `job_given`, `point_told`, `answer_of_outline` |
| From the characters of the file to those of the page, in one law | `from_file_to_page` in `laws.ml` |

**The numbers that are not fractions.** `real_spec.ml` works them out in whole numbers without a bound. `lean/Results.lean` says, for every area from 1 to 10^15 cm² and every latitude up to 60 degrees:

- the bounds are 10^-12 mm on either side for the radius and for `m`, and 10^-9 mm for `kx` and `ky`, and the number of the rule is between them;
- when `sure` is true, `R`, `kx`, `ky`, the area of the zone and `beyond` are exactly the numbers of the rule, for all three values of `round`. When it is false, `R` is at most half a unit and 10^-12 mm from the value, so it is one of the two whole numbers on either side;
- with `none` and with `whole` a larger area never has a smaller radius, whether `sure` is true or not.

`laws.ml` proves in Vox that every zone that is given out has an area and a latitude in these ranges.

**The step between Vox and Lean is not proved.** Both speak of the same file: `lean/translate.py` writes `real_spec.ml` in Lean, and Vox compiles it. The translator (about 100 lines) is trusted, and so is that the whole numbers of Vox and of Lean, with their division, are the same. All divisors are above 0. A comment could hide from Vox what the translator reads, so the translator takes only comments of plain letters and signs, without a quote or a comment inside, and `build.sh` runs it each time. `Results.lean` writes the formulas of the rule in the words of Lean. That these are the formulas of rule_1.md has to be read, as for every definition here. [`Said.txt`](lean/Said.txt) has what the theorems and the translated definitions say as Lean has read them, without notations and with the full names. It was read beside the files that it comes from, and `lean/check.py` refuses any other text.

## What is trusted

- Vox and Z3; Lean, Mathlib and its three usual axioms; the translator.
- The array and text files of `.tools/vox/verification/library`, and one external of `maps_spec.ml`, the code of a character. That the code of a byte is its number from 0 to 255 is part of this trust; `runner_test.py` tries all 256 in INSIDE and in a map.
- `run.ml`, about 20 lines. It reads the files, makes one array of the length that `plan` asks for, hands the maps over in the order of the arguments, prints each character of each line, and writes each byte of NUMBERS. `runner_test.py` runs the built program 600 times and compares all bytes that it writes. This is a test.
- The words of the files in `words.ml`, which are written there as codes of characters. The examples and `runner_test.py` compare them with words.
- That this page and `reading_laws.ml` mean the same by an input file. The lines are written out there in the order of this page.

## Not said

- `plan` and `run` are `total`, and so is all that they call: they end for every input and raise no exception of their own. Two things are outside of this. `run.ml` reads the files and makes the array `room` before it calls `run`, which copies its other large arrays from it. And any program stops when memory runs out: a proof of `total` does not count memory.
- Nothing is proved about speed or memory. A map of 50,000 by 50,000 pixels is accepted by the proof but needs about 150 GB.
- `figures_of_radius`, `scales_of_latitude`, `circle`, `circle_given`, `outline_given`, `maps_given`, `job_given` and the laws of the lines (`body_told`, `outline_told`, `circle_told`, `years_told`, `refusal_told`) write the definition out once more. They catch a slip in one of the two places, and no wrong understanding of the rule. What the figures of a radius and a latitude are is said in other words by `lean/Results.lean`. The order of the numbers in a line is held by nothing but this second writing, the table under "Files" and the examples.
- `only_meant` is about the lines as `reading_laws.ml` describes them. That this is the description under "Files" has to be read.
- A position whose last digit stands more than 400 places behind the point is unreadable. This limit is a choice of this program.
- That fewer than 2^31 bodies come out of a map is not proved. The bytes of a number are right below that. It holds for this reason: two wet pixels side by side are in one body, so at most half of the 50,000 pixels of a row begin a body, which is 1.25 · 10^9 in all.
- That `sure` is always true is not known. It was true for 90,000 areas with the three roundings, for 60,001 latitudes and, for the area of the zone, for every radius from 1 to 2,760,000 mm.
- That 1.0 and 1.00 give the same result is not stated as a law. All positions of a map or an outline are exact fractions with one common denominator.
- That `second` can fall is only shown by the examples 23 and 24.

## Holes

| Hole | What holds it here |
|---|---|
| Refuses everything | `right_is_accepted` for maps; the contract of an outline is an equation in both directions with `wrong`, and `refused_rightly`, `ring_far`, `wide_apart`, `few` say it in other words; for windows the laws `accepted`, `whole` and `refuse`. The files that are readable are exactly those of this page: `read_as_meant`, `only_meant` |
| Empty after a refusal | An accepted run has its bodies: `numbers_used`, `no_more_numbers`. The lines of a refusal have their words and at most the number of the outline: `refusal_told`, `outline_told` |
| Same mistake twice | The laws. `breaks.py` plants 99 mistakes in the definition and the code together, or in what is both at once, and 17 in `real_spec.ml`. 3 more are statements that hide a notation, have a name of their own in the place of a real one, or say less, with proofs that fit; Lean finds nothing wrong in them, and the comparison with `lean/Said.txt` refuses them. It sees that a proof in a file of laws fails, which is not a proof that the law is false. Some laws only write the definition out once more, see "Not said". The words are held by the examples |
| One direction | Walks, refusals, wide bodies, wet pixels, windows, forms of numbers and readable files are stated both ways |
| Length or outside | The number of a place outside the map is -1 (`number_is`); the length of the numbers is that of the map (`found_right`) |
| Empty hypothesis | The laws about bodies ask for `accepted`, and `right_is_accepted` shows when it holds. The examples run accepted inputs of every kind of job. They do not evaluate the laws. That an accepted input exists is shown by the examples, not by a proof |
| Claims too much | `sure` is proved to be right when true. It is true whenever both bounds round alike: `sure_exactly`. That they do is shown by the examples and runs only |
| Unlinked argument | `maps_given`, `job_given`, `answer_of_outline`, `point_told` and the laws of the scales say of each argument of a definition where it comes from. INSIDE and the maps are arguments of the program, and that the runner hands over the right files is tested |
| The runner is not proved | `runner_test.py`, with up to 1,001,000 pixels, eleven maps, an input of 117,000 characters, every code of a byte, and a limit of a minute for each run. It also runs without room for the output, where the program has to end with 2. `breaks.py` plants 17 mistakes in `run.ml`, and each is seen |
| May stop or never end | `total`, except for `run.ml` and where memory runs out, see "Not said". The recursions over lists are as deep as a list of rows, corners or bodies is long; none is as deep as a body is large |

## How unclear words were read

- When several reasons to refuse hold, the first is given: for maps in the order of section 9; for an outline few corners, corner out of range, too wide, no area, centre out of range, area out of range.
- A map with 0 or more than 50,000 rows or columns is refused as `do_not_fit`.
- A first corner that is repeated at the end is not counted as one of the 3 corners.
- "Spaces" around a stored area are the character 32 only.
- A year is given as Y2 = 0 to 9998 or Y1 = 1 to 9999, so that its day is a date of the calendar.
- A body from maps that is too wide or too large is a line of its own among the others.

## Files

**Input**: a text file with one value on each line and no empty lines, except those that are not looked at. Positions and steps are decimals of any length, also like `1e-05`, and the last digit stands at most 400 places before or behind the point. The first line is the kind of job. Any other file gives `unreadable`. A whole number is a sign (`+` or `-`) or none and at least one digit, also with zeros in front. A count is 0 or more. Lines may end with a return and a line feed, and the last one may stand without a line feed.

    zones INPUT                          for outlines, window and circle
    zones INPUT NUMBERS INSIDE MAP...    for bodies

`bodies`: rows, columns, `x0`, `y0`, `dx`, `dy`, `all` or `but_last`, `ignore` or `strict`, `8` or `4`, `least`, `none` or `second` or `whole`, and then the area of a pixel in cm² for each row. INSIDE and each MAP are files with one byte for each pixel, row after row from the north, the oldest year first. In INSIDE 0 is outside. NUMBERS is written for an accepted run, also when it has no body: 4 bytes for each pixel, the lowest first, with the number of its body or -1. After a refusal it is not written, and a file of that name from before stays as it is.

`outlines`: how many, and for each: `body` or `watershed`; `stored` or `shape`; the rounding; the stored area as `=` with its text behind it, or `-` for none, and any other line makes the file unreadable; the number of parts; for each part the number of rings; for each ring the number of corners, and for each corner a line for `x` and one for `y`. For a watershed the preference, the rounding and the stored area are not looked at.

`window`: year, month and day of the first date, or three times `none`; the year in place of it, or `none`, and beside a date any line, which is not looked at; the same four lines for the last date; `accept`, `whole` or `refuse`.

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

On an Apple M-series Mac mini nine maps of 5,000 by 5,000 pixels with about 11,000 bodies take about 9 s and 1.7 GB, and one map with one body in the form of a snake of 12.5 million pixels takes about 6 s. A zone takes about 0.25 ms, so that a map with a million bodies takes 5 minutes.
