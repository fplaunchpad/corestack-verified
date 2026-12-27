# Suitability of land for plantations

For each pixel of 30 m, 24 facts get a label, the labels are averaged with weights in five themes, and the score gives a class. A site gets one answer from its pixels. The rule in words is [rule.md](../../experiments/pipelines/E/rule.md), and [boundary.md](../../experiments/pipelines/E/boundary.md) says what is taken as given. Sections 3 to 10 of the rule are here, with the readings of section 12.

```
suitability/build.sh              # needs the Vox compiler in .tools/vox and z3; 25 s
python3 suitability/breaks.py     # 120 deliberate mistakes, each has to be rejected; 8 minutes
python3 suitability/tokens.py     # changes the definition one token at a time; hours
python3 suitability/test.py       # random small cases against the rule in plain Python
python3 suitability/speed.py      # a large map where the nearest "yes" is far
python suitability/real.py prepare; python3 suitability/real.py check    # Chintamani
```

`prepare` needs rasterio, and `check` needs scipy. Everything is built in `native/build/suitability`.

## Files

| File | What it holds | Definition / law / code |
|---|---|---|
| `spec.ml` | The definition, in the order of the rule, and the contract `is_result` | 474 / 27 / 58, which are constants |
| `products.ml` | Products of two variables: squares, and weights times scores | 0 / 40 / 0 |
| `near_laws.ml` | The smallest distance taken apart into columns and rows | 13 / 136 / 20 |
| `near.ml` | The nearest "yes" pixel of every pixel, fast | 7 / 1 / 143 |
| `fill.ml` | Arrays filled place by place, with what is known of every place | 6 / 15 / 28 |
| `pixel.ml` | Labels and figures of one pixel | 0 / 0 / 115 |
| `whole.ml` | All pixels, all sites, and what is refused: `Whole.run` | 4 / 1 / 113 |
| `laws.ml` | What the contract means for one pixel and one site, and general laws | 0 / 251 / 22 |
| `faults.ml` | The reasons to refuse an input, and that there are no others | 129 / 359 / 295 |
| `meaning.ml` | Labels, classes and the reading of maps in other words | 17 / 221 / 80 |
| `scores.ml` | What each variable adds to a score, in numbers without a bound | 57 / 175 / 0 |
| `places.ml` | Distances, the state of a pixel, counts and answers of a site in other words | 27 / 112 / 57 |
| `default_rule.ml` | The default profile label by label, in the units of the rule | 64 / 0 / 3 |
| `default.ml` | The default tables and weights as data, and that they say the same | 6 / 490 / 35 |
| `doubts.ml` | Arguments that do not seem to belong together | 22 / 88 / 33 |
| `format.ml` | What the numbers of an input file mean | 118 / 0 / 1 |
| `format_laws.ml` | That a file has one meaning, and the order of its fields | 0 / 113 / 0 |
| `format_size.ml` | How many numbers an input takes, and that the reader accepts them | 35 / 146 / 1 |
| `format_read.ml` | From the numbers to an input | 5 / 40 / 145 |
| `written.ml` | What the numbers of a result mean, and writing them | 29 / 56 / 28 |
| `program.ml` | From the numbers of an input to those of its result: `Program.run` | 4 / 22 / 42 |
| `words.ml`, `run.ml` | Bytes, files and what is printed | not proved |
| `edges.ml` | The 18 worked examples of the rule, and files and doubts, 69 checks | test |
| `rule.py`, `test.py`, `real.py`, `speed.py`, `breaks.py`, `tokens.py` | The rule again in Python, comparisons, time, mistakes | test |

In the files of laws, "code" is a proof that finds something: the place of a fault, or the nearest road. The program does not run it.

## What is proved

`Program.run` takes the numbers of a file. Numbers that are no input give `None`. Otherwise it gives the input that they spell (`Format.input_is`), a result with the contract below, the numbers of the result (`Written.is_written`), and doubts. It is total: no step of it raises an error, and it comes to an end for any numbers. That leaves out memory and the depth of calls, which Vox does not look at. So is `Whole.run`, which calculates the result. Only `Program.store` is not total. It makes the arrays that the program fills, and stops when there is no memory.

`Whole.run` takes everything that the rule lists as input, with any numbers in it, and returns a result `r` with `is_result input r`:

- `r.accepted` is true exactly when section 9 does not refuse the input (`acceptable`). A refused input has no figures at all (`Laws.refused`).
- An accepted one has, for each pixel, the figures of the definition: state, class, class of land, five themes and the final score (`Laws.pixel`), and for each site the answer, the confidence and the two names (`Laws.site`).

**The nearest pixel.** The definition says it as the rule does: the smallest `dx² + dy²` over all "yes" pixels of the map, one by one. Two laws say it without the recursion: `Near_laws.none_nearer`, no "yes" pixel is nearer, and `Near_laws.nearest`, there is one at that distance unless the answer is `nowhere`. The code is proved to give this number for every pixel, for roads and drainage lines at 30 m and for built-up land at 10 m from the centre of each 30 m pixel. There is no limit on how far it looks.

The comparison with a limit of `c` metres is `n × A < c² × 10,000` in numbers without a bound. The code does it with one division.

**Laws of the definition**, for every accepted input:

- `Whole.run` refuses an input only for one of 26 stated reasons, and for each of them (`Faults.none`, `Faults.find`, below);
- each label is absent or from 1 to 5, and 0 or 1 in an own profile (`label_range`, `code_label_range`);
- a theme is at most 1,000,000 and a final score at most 500,000,000, with any weights (`climate_range` to `final_range`), and each is the exact sum, so nothing overflows (`Scores`);
- when the weights have to add up to 100, a score is a mean of labels: the final one is from 1,000,000 to 5,000,000, and from 0 to 1,000,000 in an own profile (`final_range`);
- the confidence is from 5,000 to 10,000 when there is an answer (`confidence_range`);
- the class of three years is that of one of them, or none, and never above 13 (`of_a_year`). The order of the years matters only for the tie `latest` (`any_order`);
- a map without a "yes" gives the last label of the table (`no_yes`).

**Files.** A number in a file is a word. Words spell at most one input (`Format_laws.one_input`), so the format leaves out no field, mark or choice. A file that spells an input, and is as long as the input needs, is accepted (`Format_size.accepted`). `Format_laws.order`, `order_after`, `choices_named` and `site_named` give the order of the fields and the numbers of the choices a second time, without the names of places in `format.ml`. `Written.pixel_named` and `site_named` do so for the results. A list of anything but numbers has at most 1,000,000 things, and a file with a longer one is no input.

**The default profile.** `Default_rule` gives the label of every value, distance and code with plain comparisons, from the other end of the scale than the tables in most cases. `Default.measured`, `far_away` and `coded` show that a pixel gets that label, or the one for a missing or unlisted value, for every number there is. `profile_sound` and `weights_sound` show that the default profile and its weights are accepted, also with `refuse`, and `weights_named` gives each weight in numbers.

## The definition in other words

Vox can run a definition. Where the definition is fast as it stands, the program runs it: the check of the input, a table of codes, the class of three years, the weighted sums, the classes. There a mistake in the definition is a mistake in the program, and the contract holds all the same. So each part of the definition is described a second time by laws that do not repeat it, for every accepted input:

| Part | In other words |
|---|---|
| What is refused | `Faults.is_fault` names one place that is wrong: a cell, a row, a limit, a line given twice, a weight. An accepted input has no such place (`none`), and `find` gives one for every other input. |
| A table | The label is that of the piece between two limits in which the value lies (`Meaning.piece`), for measured values and for distances. |
| No label | The worst label is not below any label of the table, and is one of them (`worst_is_worst`, `worst_place`). A label is absent only when a choice says so (`label_there`, `code_there`). |
| A table of codes, a list of wanted codes, wanted ranges | The line with the code gives the label. Without a line, or range, or code, the choice or 0 does. Each in both directions. |
| The class of three years | Two equal years decide. Otherwise the number of years with a class does, and then the tie (`two_years`, `no_two_years`). |
| Scores | Each variable adds its label times the weights on its way (`Scores.climate_shares` to `final_shares`). A score is absent exactly when one of the 24 labels is (`no_score`). |
| Classes | With `five`, the score in labels rounded to the nearest whole number, a half up, from 1 to 5. The two others compare with 3 labels and with half a label. |
| Distances | There is a nearest road, and no other road pixel is nearer (`Places.road_from`). The same holds for drainage lines, and for built-up land from the middle one of the nine pixels of 10 m. |
| A pixel | State and class from the numbers in the maps. Outside, all figures are -1 and the state is 1 (`pixel_state`). |
| A site | Its pixels counted by columns, while the definition counts by rows. The confidence is `q` with `q x n <= 10,000 x agree < (q + 1) x n`, without a bound on the numbers (`answer_means`). |
| Names | The aridity class in plain numbers. A direction is within 22.5 degrees of the middle of its name (`names_mean`). |

The weights, the variables and the maps are named by their place in the lists of `spec.ml`. That map 4 holds the pH of the topsoil is a comment, and no law can say it.

**Measured.** `tokens.py` changes one token of a definition: a comparison, a sign, a number by one, or a name for one of its kind. The program follows the change, because it is replaced by a slow one that calculates what the definition says. There are 1,659 such changes. Every third one was tried:

| 553 changes | Without `faults`, `meaning`, `scores`, `places` | With them |
|---|---|---|
| Not a program | 138 | 138 |
| Rejected by a proof inside the definition | 43 | 43 |
| Rejected by a law | 213 | 369 |
| Found only by the examples | 92 | 0 |
| Found only by 300 random cases | 46 | 0 |
| Found by nothing | 21 | 3 |

The last three say the same as the definition: the lower of two equal numbers, twice, and a limit of 100,000,001 that is not a whole number of metres.

A law counts as rejecting a change when its proof fails, and a proof can fail while its law still holds. By reading, that is so for about 54 of the 213, where one name is taken for another in a label or a score and the law only gives a range. The laws of `scores.ml` and `places.ml` name each place, but for these 54 they were not tried by themselves. In `breaks.py` three mistakes of that sort have the proof of the range changed to fit, and the new laws reject them.

`breaks.py` has 42 mistakes that definition and program share. Of the 33 in `spec.ml`, the four files of laws reject 29 that pass without. The changes above are in `spec.ml` only, and not in `Fill.every`.

`tokens.py FILE` does the same for the newer definitions, here with every change and the program as it is:

| Changes in | Not a program | Rejected | Found by nothing |
|---|---|---|---|
| `format.ml` | 194 | 332 | 11 |
| `written.ml` | 21 | 72 | 4 |
| the numbers in `default.ml` | 0 | 594 | 0 |
| `default_rule.ml` | 49 | 631 | 5 |
| `doubts.ml` | 14 | 75 | 1 |

By reading, the 21 in the last column change nothing that the program does: another negative number for "none", a limit on the size of a list that the program does not reach, a comparison that an earlier one has decided. The laws in `default.ml` repeat each number of the tables, so there a rejected change is partly one of text. `breaks.py` has four where the laws are changed to fit.

## How the nearest pixel is found

Down the rows and back up, each column carries the number of rows to its nearest "yes" above and below. Then each row is solved by itself. Of two columns, the one that is nearer at some place is nearer at every place further to its own side (`right_of`, `left_of`). So the middle place of a row is tried against all columns, and its winner is the last column that places to the left need and the first for places to the right. A row of `w` places takes about `w log w` steps, wherever the "yes" pixels are.

## What is not proved

- **That the definition is the rule.** `spec.ml` is written to be read beside it. The laws in other words, the examples and `test.py` were all written by the author of `spec.ml`, so a sentence of the rule that was misread is misread in all of them.
- **Bytes and files.** `words.ml` turns bytes into numbers and back, and `run.ml` opens the files. A mistake there, such as 0 for a missing value, is found by two examples only.
- **The data.** `real.py` reads the maps, rounds the measured values, finds the coarse pixel at a 30 m pixel, draws the roads, chooses the streams of order 3 to 7 and calculates the areas of pixels.
- **What belongs together.** The rule lists what is refused, and the results are what it says also when two arguments do not fit each other. `Doubts` looks for three such things, and the runner prints them:
  - a pixel of 30 m is not as large as its nine pixels of 10 m, by more than 5 cm2, which is what rounding can do;
  - the weights inside the themes of an own profile are not those of the default one;
  - the area comes within 240 m of the end of the map. Without this doubt, no road, line or house outside the map is nearer than 240 m to a pixel of the area (`beyond`, `beyond_small`). An own profile may have longer distances, and those are not looked at.

  The input cannot show that the three years are in order, the latest last, or that the means of a site are those of its pixels.
- **Text.** Ranges, directions and percentages come as numbers. A direction of an own profile is given as its one or two ranges.
- **The tools.** The Vox compiler, Z3, the run-time system, and the types of library functions. The arrays that are filled in place come from the Vox library `Borrow_iarray` in `.tools/vox/verification/library`, whose primitives are written in C and trusted. The compiler names each of them with warning 228, which `build.sh` turns off for these files.

## How the words were read

- Inside the area, land without a class has the class 0 in the results. Outside, and for a refused input, everything is -1, and the state is 1 outside.
- With `five`, a site has no answer and no confidence, but still its two names.
- The means of a site for section 10 are part of the input. A mean outside the range of a measured value is refused; one that is only without a meaning, such as an aspect of 400, has no name.
- "Above `a`" without an upper end holds every larger number, also an aspect above 360, and a distance on a map without a "yes".
- A test in a table may say "unlisted". That is how slope below 0 and aspect below 0 are written.
- A site is a map of 0 and 1 of the size of the area, so sites may overlap.
- A map of 10 m has at most 1,000,000 columns and rows, so one of 30 m has at most 333,333.

## Blocks of the library

| Block | |
|---|---|
| `values` | Used: reading an array with an answer for a place outside it. |
| `levels` | Used for the names of section 10. |
| `shares`, `rounding` | Used for the confidence. |
| `levels`, for the tables of section 3 | Did not fit: a distance is not an `int`, but is compared as `n × A` with `c²`. The smallest change would be to take the comparison as an argument. Also, a level is a number of cuts, so a second table would turn levels into labels. |
| `codes` | Did not fit: its table has one place for each code in a row, so a code that is given twice cannot be seen and refused. It would need a table of lines with a code and an answer, and a check that no code is repeated. |
| `mode` | Did not fit: the tie `none` cannot be stated, and `latest` needs a key for each place. It also makes an array for each pixel, too slow for 23 million. It would need a third tie, "no answer". |
| `areas` | Its types are for the codes 0 to 15 and one zone. Only its compiler script is used. |

Three pieces are general and may be of use to other calculations. `fill.ml` is an array of any type with a stated fact for each place. The first half of `format.ml`, `format_read.ml` and `format_laws.ml` is a list of anything in a file, with its reader and the law that it has one meaning (`list_end`, `list_is`, `list_`, `list_same`). `Doubts.one_area` compares the areas of two grids.

## Vox

- The product of two variables is unknown to the prover, but a question about bits makes it exact. A line such as `let _bits : {t : int | t = d land 0} = d land 0` turns it into one. With that `(d + 1) * (d + 1) = d * d + d + d + 1` and `w * s <= 100_000_000` for bounded numbers are proved at once, so the definition can write `dx * dx` and `weight * label` as they are.
- The value of a constant is not known in another file. Its type has to say it: `let absent : {n : int | n = -1} = -1`, and the other file has to name it once.
- The contents of an array that is a constant are known only in its own file. So the laws about the default tables stand in `default.ml`.
- A definition given to another function with its last argument open has to have its arrays marked `@ immutable total`, or it counts as a function that is complete too early.
- `x = y` for two values of a type with constructors is refused in a total function, so there is a `match` instead.

## Comparison and speed

- `edges`: all 69 checks agree. 52 are of the 18 examples of the rule, 9 are about files and 8 about doubts.
- `test.py`: 3,000 random cases of at most 20 by 12 pixels agree, 748 of them refused (seeds 20261227 and 99). They have both kinds of profile, made-up tables, missing and unlisted values, values at limits and beside them, and every choice.
- `real.py`: on Chintamani, 1,417 by 1,834 pixels with 1,618,446 inside, all figures agree with the rule in numpy, whose distances come from scipy. This was run with an NDVI of 0.3 and of 0.7 everywhere, since there is no map of it, and with land cover of version 4. Only classes 2 and 3 occur.

These are two readings of the rule by one author. Nothing was compared with CoRE Stack or with a published map.

Calculating took 3.2 s for Chintamani, and 3.0 s for 1,800 by 1,400 pixels with one "yes" in the far corner or none at all. This includes the check of the format and the doubts. Each has nine times as many pixels at 10 m. These are single runs on an Apple silicon Mac mini, one thread. Reading the bytes took another 0.4 s. The second map needed 4.1 GB of memory: every number takes 8 bytes, and the numbers of the file are held beside the maps made from them.
