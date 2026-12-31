# The area that two shapes share, and what is made of it

From outlines and a layer of polygons or pixels: shared areas, shares, the largest, the list, yield, rocks and aquifer class, extraction stage, zones, villages, the mean of a raster and the cropping intensity. The rule in words is [rule.md](../../experiments/coverage/overlaps/rule.md).

```
native/overlaps/build.sh               # the proofs in Vox, the program, the examples and 40 cases of each kind beside the
                                       # independent program; needs .tools/vox and z3
python3 native/overlaps/lean/check.py  # the proofs in Lean; unpacks Mathlib (3 GB) and removes it; `keep` leaves it
python3 native/overlaps/breaks.py      # deliberate mistakes; needs both of the above, the second with `keep`
python3 native/overlaps/against_reference.py 1 100   # beside an independent program, on made-up cases
python3 native/overlaps/speed.py       # time, and a comparison with Shapely, which it needs
```

## What the area is

[area_spec.ml](area_spec.ml) is the definition, and the program runs it as it stands. It cuts a strip of latitude at every corner and at every crossing of two edges, measures the length that is inside at the middle of each slab, and adds up length times height, in whole numbers of any size. That is a way to calculate. It would be worth little as a definition, so Lean proves that its value is the area of a set of points.

The set and its area are written in Lean in the words of sections 2 and 3 of the rule:

- `Crosses`, `InRing`, `InPart`, `InShape` ([Points.lean](lean/Points.lean)): a ray to the east crosses an odd number of edges; an odd number of rings; at least one part. `in_ring_by_rays` shows for a point on no edge that this is the ray that points slightly further north and meets no corner.
- `ground` ([Strips.lean](lean/Strips.lean)): the sum over all strips `j` of 100,000 · `K_j` · the area of the part of the set in the strip. The area in square degrees is `volume` of Mathlib on the plane, the Lebesgue measure.

| Proved in Lean, for every shape and every unit above 0 | |
|---|---|
| `area_is_area` | the value of `area` is that area of the points of the shape |
| `shared_is_area` | the value of `shared` is that area of the points that are in both |
| `measure_ok` | `whole` is A and `cover` is C; `each` has every key whose region shares an area above 0, once, in growing order, with I(k), and no other |
| `double_iff` | the sum of the I(k) is above C exactly when two regions share an area inside the shape |
| `pixels_ok` | the list has every pixel of the grid with a shared area above 0, once, row by row, with that area |
| `cell_nearest` | each of the 12,000 `K_j` from 60° south to 60° north is the whole number nearest to the area on the WGS 84 ellipsoid. It is calculated by the definition of [native/ground](../ground/README.md), and no table is stored |
| `constants_of_wgs84` | the radius is 6378137 m and one over the flattening 298.257223563, in the theorems and in the definition |
| `box_on_the_ellipsoid` | what `area` gives for a box of 1/1000 by 1/100 degree in a strip is within half a square centimetre of the area on the ellipsoid |
| `cell_degrees`, `area_in_degrees` | with `degrees` every strip counts the same, and the area is 100,000 times the square degrees |
| `place_region` | where polygons are taken one by one, the region of the key `k` is the `k`-th polygon of the list if its number is at least the one asked for, and else nothing |
| `measures_are_sound`, `pixels_are_sound` | what the laws in Vox take as given holds for every shape that the program accepts |
| `ground_union`, `rectangle_area`, `shared_comm`, `shared_self`, `shared_nonneg`, `shared_le`, `shared_and_rest` | areas of disjoint sets add up; a rectangle is width times height; shared area is symmetric, not below 0, at most each area; a shape shares its own area with itself; inside plus outside is the whole |

`area_is_area` holds however the shape is cut, so one more cut changes nothing.

**What Lean has read** is in [lean/Said.txt](lean/Said.txt): the theorems and the translated definitions below them, without notations and with the full names. It was read beside the files that it comes from, and `lean/check.py` refuses any other text.

**By reading, and not proved**: that these Lean definitions say what the rule says; that [translate.py](lean/translate.py) writes `area_spec.ml` in Lean faithfully. It works on the syntax tree of the compiler. It leaves out what stands in `ghost_` and one lemma that it knows by name, `size_least`. At a definition without `[@def]`, a name that is bound twice, a module, an open, an attribute or a string it stops, and `breaks.py` tries 13 such texts.

## What Vox proves of the figures

[figures_spec.ml](figures_spec.ml) defines the figures from the areas, on exact fractions, with one rounding at the end. The laws say each of them twice.

The **first** has in part the shape of the definition, and some of its functions are used by both.

| Section | Said again | In |
|---|---|---|
| 5 | each line has its key in order, its area and its share as rounded values, no share above 1; open and double share | `shares_say` |
| 6 | the largest is met, all others come after it, `tie` exactly when another has the same area, `enough` exactly when reached; the list falls, all in it reach `least`, and none that reaches it is left out | `top_says`, `list_says` |
| 7 | the sum along the list of polygons by position; not known exactly when the known share is too small or 0; between the least and the greatest yield | `yield_says` |
| 8 | dominant by rock or by polygon, class 0 exactly without a dominant rock, open and double share | `rocks_say` |
| 9 | the largest with its class, or no polygon reaches `enough` | `stage_says` |
| 10 | the laws of section 6: `list` with 1/1000, `largest` with 0 | |
| 11 | value by its place in the file; not known exactly when nothing counts or too little; within half a unit of the least and the greatest value | `mean_says` |
| 12 | codes in other words; the number of maps with a crop; from 0 to 30,000; one line for each map | `year_says` |
| 13 | every village is given, or has less than half a square metre; the double share | `villages_say` |
| 14 | the first cause that holds is named, and without a refusal none holds; one answer for each shape | `refusal_says`, `answer_says` |

The **second**, in [plain.ml](plain.ml), says every number again from those areas, the numbers of the polygons and the values of the maps. It has its own sums, order, places, codes and limits, and in what it says it calls no function that the definition or the first statement uses to decide or to add up. Its proofs do use them. A rounded number is said there as an inequality: `q` is `n / d` rounded when `2 (q d - n) <= d` and `2 (n - q d) < d`, so a half goes up.

| Line | Number or word | Second statement |
|---|---|---|
| all | number of the shape | `tell_all`, one answer after the other |
| `area` | area; in `villages` square metres | `cm2_is`; `villages_plain` |
| `key`, `rock` | key, area, share | `all_lines_plain`; in a list `lines_in_order`, with `how_many_lines` as many as keys that reach the limit |
| `largest`, `polygon` | key, and which key wins a tie | `comes_first` in `top_plain` |
| | area, share | `line_plain` |
| `dominant` | key | `top_plain`, or `rock_on_top` for the largest single polygon |
| | area, share, which are those of the rock and not of one polygon | `line_plain` with `area_at` |
| `village` | village, square metres, share of its exact area | `village_lines_plain` |
| `open`, `none` | share | `open_plain`: what is not open is covered |
| `double` | share | `double_plain`: the sum of the areas less what is covered |
| `tie` | yes or no | `tie_counts`: two keys or more have this area |
| `enough` | yes or no | `given_when` |
| `whole` | yield | `yield_plain` with `yield_total` |
| `known` | share in `yield`; in `mean` | `yield_plain`; `mean_plain` with `valued` |
| `over-known` | yield, or `-` | `yield_plain`: the same sum over `add_up`, and `given_when` |
| `class` | rock; stage | `rocks_plain`; `stage_plain` with `nth` |
| `mean` | mean, or `-` | `mean_plain` with `value_total`, and `given_when` |
| `year` | number of the year | `after_years`, and `year_places` |
| | known share | `year_plain` with `coded` |
| | cropped share, for both kinds of gap | `year_plain` with `farmed` |
| | intensity | `year_plain` with `harvest_total` over `farmed` |
| `none` alone | nothing is met or reaches the limit | `is_empty`; `list_plain` |
| `refused` | cause of a run | `refusal_plain`: the first cause of which the input is not free, by `free_of`, and without a refusal it is free of all |
| | `corner`, `no-area` | `answer_plain`: the farthest corner is beyond 180 or 60 degrees, on both surfaces; the area is not above 0 |
| `unsound` | | `answer_plain`: something fails that Lean proves, `lean_says` |

**From the input to the areas.** [plain.ml](plain.ml) begins at areas that are given to it. [direct.ml](direct.ml) says which they are, from the input itself, and `figures_plain` joins the two for each calculation:

- `about`: the areas are those of `area` and `shared` in `area_spec.ml`, on the surface that the input names. Each key has what the shape shares with all parts of its number, and what is covered is shared with all parts of all numbers above 0. No polygon of the layer with a number above 0 that shares an area is left out. The program passes over the parts whose box does not meet that of the shape; `about` speaks of the whole layer.
- The polygons that count one by one are for `yield` those with a yield, 0 too; for `stage` all, also without a class; for the largest single polygon of `rocks` those with a rock.
- `about_pixels`: each pixel has what the shape shares with the rectangle at its row and column. That no pixel with a shared area is left out is `pixels_ok` in Lean, and Vox does not say it.

`direct.ml` uses `area`, `shared`, `measure`, `pixels` and `sound` of the definition, whose values Lean proves, and no function of the first statement or of `figures_spec.ml` that chooses a surface or polygons.

**The places in a line.** `in_place` in [places.ml](places.ml) looks up each number by the number of its line and its place in the line: in a `year` line the known share is at 4, the cropped share at 5 and the intensity at 6. It says how many cells a line and how many lines a shape has.

Without a second statement, and for the examples only: how the names are spelled, and the factors that turn an area or a sum into the unit of a figure, such as 10,000 for square metres, which stand in every statement. The second statement also has these conventions of its own, and each has an example on both sides: the value 0 is a value and -1 is none; codes 1 to 13, with their seasons; row 0 is the first in the text and lies in the north; alluvium is class 1.

[whole.ml](whole.ml) has the contract of the whole result, `result_says`, and [program.ml](program.ml) that from characters to characters, `is_output`. Every function there is `@ total`: it ends and does not raise.

The answer `unsound` is in the program because Vox does not see the proof in Lean. `measures_are_sound` and `pixels_are_sound` say that it is never given. That Vox asks for exactly what Lean proves is by reading: both name `sound`, `sound_pixels` and `shape_in` of `area_spec.ml`.

## What Vox proves of reading and writing

A text is read from its end by a machine with a state, [text.ml](text.ml). The contract does not speak of that machine. It has three parts, each apart from the reader:

- `words` ([words.ml](words.ml)) cuts the text at every blank. The letters of the words and the blanks are together all characters of the text (`words_size`).
- `spells` says which text is which word: the letters of a name, or a minus or nothing and then one or more digits, whose value is the sum of digit times power of ten.
- `tokens` ([grammar.ml](grammar.ml)) lists the words of an input in their order.

`read_right`: a text is read as `i` **exactly** when its words are `tokens i`, one by one. So each word of an accepted text is used once and in its place, rings have pairs, a part has its rings and a shape its parts. `answered`, about what `run` returns: take any input whose words are those of the text, and its result is written. So `unreadable` is only said of a text that is that of no input.

What is written is characters too. `is_output` cuts them at line feeds and blanks, and reads each line beside the figure that it stands for ([print_laws.ml](print_laws.ml)): number of the shape, name, then key, area, share, tie or class.

Two conventions are said once more: `blanks_are`, that a text of one character has no word exactly for the space, the tab, the line feed and the return, and `map_order`, that the numbers of a map are west, north, width, height, rows, columns and parts of a unit.

## Tests

- [edges.ml](edges.ml): all 47 examples of the rule, eight of the 12,000 `K_j` and strip 516, which tells WGS 84 from GRS 80, halves, ties, limits, conventions, both sides of each choice of surface and polygons, and texts that say nothing; 264 checks from text to text. For most limits there is an example on each side, but not for every limit with every calculation.
- [runner.sh](runner.sh), which `build.sh` runs: 274 runs of the runner. Each of the 256 bytes stands once between two words. One file has 288 KB and 9,000 shapes, one more than 1,000,000 bytes and one more than 8,000,000, one two lines, eight have a byte that must not be taken for a blank or a small letter, and three are not there or are no file. One run has two files and one has no room for its output.
- [breaks.py](breaks.py): 216 deliberate mistakes, all found. 60 are in the definition or the program alone, and Vox rejects them. 93 are in the definition of reading, of a figure, of a refusal or of a line, most with the first law changed to agree. The first law rejects one of them, and the others fail in the second statement, in the laws of reading and writing, or where these are joined. Lean rejects 25: in one all areas are halved in the theorems too, and in one the theorems have the ellipsoid GRS 80. The examples find 4 that all statements share, `runner.sh` 14 in the runner, `trusted.py` two steps without a proof, and `translate.py` stops at 13 texts. In 5 Lean finds nothing wrong, and the comparison with [lean/Said.txt](lean/Said.txt) refuses them: a hidden notation, a name of our own in the place of a real one, a statement that says less, a definition with the name `decide`, which the translator writes itself, and a second `area` behind a definition so deep that the translator drops what follows it. A proof that fails shows that it depends on the changed line, and not by itself that the statement is false.
- [against_reference.py](against_reference.py): the lines of a second program, by another author from the rule alone, all of them and in their order. Seeds 1 to 3 make 3,597 cases, and none that is compared differs. At least a third of the means and yields are in degrees. 85 are skipped: 58 `villages` in degrees, which only this program refuses, and 27 inputs for which its format has no word. Refusals are compared without their reason. 300 intensities are run once more with codes in parts of a unit, and all are refused; the second program is not asked about these.
- [speed.py](speed.py): 114 shapes of 160 corners and 1,000 polygons of 120 corners, made up, take 16 seconds. In degrees all 1,226 shares are within the rounding of those of Shapely.
- The same 114 shapes as one shape with 114 parts, and 20 keys of 50 polygons each, take 130 seconds. The time grows with the square of the number of edges in a strip.

No figures of real layers have been compared.

## Kinds of hole

| Kind | What holds it |
|---|---|
| Refuses everything | `refusal_says`, `answer_says`, `refusal_plain` and `answer_plain` say when there is no refusal; two mistakes in `breaks.py` |
| Empty after a refusal | a refusal is a case of its own, without figures |
| Same mistake twice | areas are tied to sets of points, and reading, the choice of areas, every number and every refusal have a second statement beside the first law. A mistake that all of them share is found by the examples or by nothing: four in `breaks.py` |
| One direction | not known, none, tie, enough, left out, unreadable: each says when, and when not |
| Length or outside | one answer for each shape, one line for each key and year; a map with too few or too many values is refused; pixels are proved to lie on the grid |
| Empty hypothesis | the contract of `run` has none. The hypotheses `sound` and `sound_pixels` are proved in Lean |
| Claims too much | nothing is said of positions beyond the file; the file does not say what datum it uses |
| A step on trust | `build.sh` ends with an error when [trusted.py](../trusted.py) lists a step without a proof in this folder. It searches the text, and only for what it knows |
| An input that is not used | the table of the input below |
| Unlinked argument | `is_output` starts from the characters that are read and ends with those that are written |
| The runner is not proved | 7 lines in [run.ml](run.ml): the bytes of a file to a list, and a list to the output. A file that cannot be read ends it with exit code 2 |
| May stop or never end | all is `@ total`. Memory and the stack are not modelled |

**No proof holds these, and the examples only where they reach:**

- **The tables of names.** `letters` has the names that are read and `spelling` those that are written, and the laws use the same tables. That `tie` is written t, i, e is for the examples, which have every name that is written except `unsound`.
- **The ranges in degrees**: 180, 90 and 60 stand in the definition and in every statement.
- **The factors of the units**: the 10,000 of a square metre, a million for shares, and those of yields, means and intensities stand in every statement.
- **What the numbers of a corner and the words of an input mean**, apart from the order of the numbers of a map: `tokens` is read beside the table below.

**Of the runner nothing is proved.** What it does to the characters is held by the 274 runs, and only for texts like those. A runner that loses what is after the ten millionth byte would pass.

## Trusted

The Vox compiler and Z3, Lean and Mathlib, `translate.py`, `lean/check.py`, and the run-time system with its whole numbers of any size.

## Input and output

`run FILE` reads one text. Words stand between blanks, tabs or line ends, and every number is digits alone or a minus and digits. The order is fixed: a word in another place makes the text `unreadable`.

A **position** is a whole number of units, and `u` units are a hundredth of a degree, so a position `p` is `p / (100 u)` degree. With 8 decimals, `u` is 1000000 and a position is the number without its point. For any fraction `a / b` degree take `u = b` and write `100 a`; for 64-bit numbers `b` is a power of two that fits all of them. Nothing is rounded on the way in.

```
CALCULATION steps u  POLYGONS  SHAPES  MAPS
```

| Calculation | Entries | Number of a polygon |
|---|---|---|
| `shares` | section 5 | key, 0 for none |
| `largest n d` | 342: `largest 0 1` | key |
| `list n d` | 245: `list 1 1000` | key |
| `yield n d` | 23 and 24: `yield 1 2` | yield, -1 for none |
| `rocks K by-rock` or `by-polygon`, K the key of alluvium | 25 | rock, 0 for a blank name |
| `stage n d` | 26 | class, 0 for none |
| `villages` | 287 | village, 0 for none |
| `mean n d` | 246, one map; two are `unreadable` | not used |
| `intensity n d gap-known` or `gap-zero` | 250, one map for each year | not used |

`n d` is the fraction `n / d` of the argument `enough`, `least` or `known`. With `degrees` for `steps` every strip counts the same, and only shares are given.

- A polygon is `polygon NUMBER` and its parts, a shape is `shape` and its parts. A part is `part` and its rings, a ring is `ring x y x y ...`.
- A map is `map x0 y0 dx dy rows columns per` and then `row v v v ...` for each row. Values are whole numbers of `1 / per`, and below 0 where there is none. For `intensity` they are codes, and `per` has to be 1: a map with another `per` is refused with `codes`.
- A corner or yield that is not a number has to be written as a number out of range. A missing value of a raster is -1 and a class that is not whole is 0. The caller does this.

**Where each word and number is used.** Every one is read, and a text with one too many is `unreadable`.

| Input | Used for |
|---|---|
| calculation, `by-rock`, `by-polygon`, `gap-known`, `gap-zero` | which figures |
| `n d` | the limit of the calculation; both have to give a fraction from 0 to 1 |
| `K` | the class of the dominant rock, with both ways to choose it |
| `steps`, `degrees` | the surface of every area, and whether areas are given; `villages` takes `steps` alone |
| `u` | the size of a position, for all corners and grids, and their ranges |
| polygon NUMBER | key, yield, rock, class or village. **In `mean` and `intensity` no figure uses it**; only its range is tested |
| `x y` of a polygon | the shared areas, and the range of 180 and 90 degrees. **In `mean` and `intensity` no figure uses them**; only their range is tested |
| `x y` of a shape | its area and the shared areas, and the range of 180 and 60 degrees |
| `x0 y0 dx dy` | where the pixels are; all maps have to have the same |
| `rows columns` | the borders of the grid, and how many values there have to be |
| `per` | in `mean` the value is divided by it; in `intensity` it has to be 1 |
| `v` | in `mean` the value, and all below 0 is none; in `intensity` the code, and all but 1 to 13 is none |

So the layer of a `mean` and an `intensity` is the one input that is read and used in no figure. It can only refuse the run.

Each line of the output begins with the number of the shape, from 1. Areas are square centimetres, for `villages` square metres. Shares and yields are millionths, means and intensities ten-thousandths. `-` is not known or not given.

| Lines | |
|---|---|
| `N area A` | the area of the shape |
| `N key K AREA SHARE`, `N rock ...`, `N village ...`, `N polygon ...`, `N largest ...`, `N dominant ...` | one line for each, in the order of the rule |
| `N open S`, `N double S`, `N none S` | shares without a key or in several. `rocks`, `yield` and `villages` have `double` too. `N none` alone: nothing is met |
| `N tie yes`, `N enough no` | |
| `N whole Y`, `N known S`, `N over-known Y` | yield |
| `N class C` | `alluvium`, `hard-rock` or `no-data`; for `stage` its number, 0 for No Data |
| `N known S`, `N mean M` | mean |
| `N year T KNOWN CROPPED INTENSITY` | |
| `N refused corner`, `N refused no-area` | the shape is refused, and the others are not |
| `refused CAUSE` | the whole run: `unit`, `layer-corner`, `number`, `limit`, `degrees`, `no-map`, `no-pixel`, `codes`, `grid-range`, `other-grid`, `unreadable` |

## How we read the words

- **Order of the causes of a whole run.** The rule leaves it open. It is that of the table above, except that `unreadable` comes first.
- **`villages` with `degrees`** is refused, as there are no square metres.
- **Codes** of land cover are whole numbers in section 12, so `per` of such a map is 1. Codes in another unit are refused and not divided.
- **`rocks`**: the key of alluvium has the range of the other keys, 1 to 10^9.
- **A grid at 60° or 180°** is within the ranges, and so is a corner there.
- **Section 9 without a largest or not `enough`** gives class 0 and nothing else.

## The library

No block of [native/library](../library/README.md) is used, for one reason: they work on `int`, with 63 bits, and a shared area is a fraction of numbers with up to hundreds of digits.

| Block | Where it would fit | Smallest change |
|---|---|---|
| `rounding`, `shares` | every rounded share | the same with `Bigint.t` for `n`, `d`, `part` and `q`. The bounds against overflow fall away |
| `best` | the largest with ties to the lower key | a comparison of two places as argument in place of a score in `int`, and `tie` as a result |
| `ratios` | yield, mean, intensity | weights that are fractions |
| `spelled` | the input | words that are `Bigint.t` |

From [native/ground](../ground/README.md) the definition of the area of a pixel and its proof in Lean are used unchanged. Vox and Lean are joined in the way of that folder.
