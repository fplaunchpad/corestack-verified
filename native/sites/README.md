# Soil, nutrients and direction of a site

The [rule](../../experiments/coverage/sites/rule_2.md) in Vox, all of its sections: which way a pixel faces (2), figures and the most frequent class of some pixels (3), the soil of a watershed (4), its nutrients (5), the summary of a plantation site (6), and the classes of a profile as codes (7). These are the half on aspect of entry 223 of the catalogue, and entries 242, 240, 232 and 236.

```
native/sites/build.sh             # proves everything, links the program and tests it; with `lean` it took 4 minutes
native/sites/build.sh lean        # the same, and then the bounds of the aspect in Lean, with about 3 GB unpacked and removed again
python3 -I native/sites/breaks.py # deliberate mistakes, two at a time, after build.sh
native/build/sites/sites IN OUT   # one question: the answer or the reason why it is refused
```

| Exit code | Meaning |
|---|---|
| 0 | OUT is written, and `done` is printed. A refused question is an answer like others: the reason is in OUT |
| 1 | the words behind the program are not two names |
| 3 | a file cannot be read or written, the stack is full, or anything else fails. OUT is then as it was. When writing itself failed it is not complete. When only `done` cannot be printed, OUT is complete |
| 134 | the system has no more memory. The runtime of OCaml then ends the program. This has no test here |

OUT is opened when the whole answer is there, so IN and OUT can be one file. A file named `-` is a file. An ending by a signal is no success.

## IN

A row of whole numbers of 8 bytes with a sign, the lowest byte first (numpy `<i8`), and nothing else. The first number is the question. `M` = -10^18 means missing.

A *map* is a row of values, and in questions 1, 2 and 5 behind them as many weights. Values are in millionths of the unit of the rule, classes and sectors are their codes. Questions 3 and 4 have no weights: each pixel counts 1.

| Numbers | Asks |
|---|---|
| `1 zero p n`, then one map | the five figures of section 3. `zero`: 0 `value`, 1 `missing`. `p` is the percent in **millionths**, so 5% is 5000000. In this way a percent that is not whole can be given, and is refused |
| `2 zero table listed n`, then one map | the most frequent class of section 3. `table`: 1 topsoil, 2 subsoil, 3 available water, 4, 5 and 6 drainage by `from0`, `from1` and `turned`. `listed`: 0 `before`, 1 `after` |
| `3 drains listed n1 ... n12`, then twelve maps | section 4. `drains`: 0 `from0`, 1 `from1`, 2 `turned` |
| `4 n1 ... n5`, then five maps | section 5 |
| `5 drains n1 ... n22`, then 22 maps | section 6. `listed` is not asked: the rule fixes `before` |
| `6 drains m n`, then m and n numbers | section 7: the m characters of `variable` and the n of the text, each as its number in Unicode |
| `7 H W e s r c`, then `east`, `south` and the heights | section 2. `e` and `s` are how many numbers `east` and `south` have, `r` and `c` the rows and columns of the heights. For a right question they are H, H, H and W. The heights are in cm, row after row from the north |

The maps in their order:

- 3: bulk density, exchange capacity, organic carbon and pH, each of the topsoil and then of the subsoil; texture of the topsoil, texture of the subsoil, available water, drainage;
- 4: N, K, P, OC, OC_OLM;
- 5: rain, temperature, aridity, evapotranspiration, elevation, slope; pH, bulk density, organic carbon and exchange capacity, each of the topsoil and then of the subsoil; texture of the topsoil, texture of the subsoil, drainage, available water; direction (0 to 7, 10^18 for flat, or `M`); the distances to roads, drainage lines and settlements in millionths of a metre.

## OUT

For questions 1 to 6 text, a line for each figure, with a line feed at its end. The first line is 0, or the reason. A minus alone is a missing figure.

| Question | Behind the 0 |
|---|---|
| 1 | count, known share, mean, smallest value, percentile |
| 2 | the code |
| 3 | twelve lines: a number, or the name of the class |
| 4 | 14 lines for each map: count, known share, mean, and the percentiles 5, 10, 20, 30, 40, 50, 60, 70, 80, 90 and 95 |
| 5 | mean and known share of each of the first 14 maps, the names of the two textures and of the drainage, the available water in mm per m, the sector or `flat`, and the three distances in mm. These are 28 + 3 + 1 + 1 + 3 = 36 lines |
| 6 | for each code of the variable, in growing order, `code mark` |
| 7 | the bytes `0` and line feed, and then 6 bytes for each pixel, which are no text |

The 6 bytes of a pixel, in numpy `[('sector', 'u1'), ('sure', 'u1'), ('aspect', '<u4')]`: the sector, 8 for flat, 9 for missing; `sure` 1 or 0, or 2 where there is no aspect; the aspect in thousandths of a degree, or 4294967295 where there is none.

A refused question has one line in OUT:

| Line | Reason | Questions |
|---|---|---|
| 1 | the file is no question: another first number, fewer numbers than stand in front of the maps or lists above, a choice that is not listed, or a length `n` or `m` below 0 | all |
| 10 | *Size* | 1 to 5 |
| 2 | the file is longer or shorter than its maps, lists or texts, also by a part of a number | all |
| 11, 12, 13 | *Weight*, *Value*, *Percent* | 1 to 5, 13 for 1 alone |
| 30 | *Long* | 6 |
| 31, 32 | *Variable*, *Empty* | 6 |
| `33 k` | *Name*, and `k` is its place | 6 |
| 20, 21, 22, 23, 24 | *Size*, *Lists*, *Ground*, *Map*, *Height* | 7 |

The first reason is given, in this order: 1, 10, 2, 11, 12, 13 for questions 1 to 5; 1, 30, 2, 31, 32, 33 for 6; 1, 20, 21, 2 when the two lists do not fit in the file, 22, 23, 2 when the heights do not, 24 for 7. For questions 1 to 5 each reason is looked for in all maps before the next.

## What is proved

The statements are written out in `build.sh`, which compiles them as `contract.ml`.

- The laws in front of these fix what the words of the second statement mean, in numbers and letters written there once more: the names and codes of every table, the table of each map and where a 0 is missing, the limits of a value, weight, size, percent, height and size on the ground, the order of the reasons for each question, that a half goes up and a tie goes to the lowest code, that shares and means are by weight, the order of the fields with the eleven percentiles, the two falls of a pixel with all, one or none of its neighbours, and the sectors of eight directions. Behind them each other word of the second statement has an equation with full names, so that it is also fixed of which function a word speaks: among them the byte at a place, the number of eight bytes, where the maps begin, which pixels count, and which heights are there. `build.sh` ends when a word marked `[@def]` has no equation. So a change of one of these that is made alike in the definition, the code and the second statement ends the build. The types of the second statement can be made from any parts, and have no other forms than those that the contract lists.
- `right` is the second statement as a whole, and is written out there too.
- `text_as_defined` and `map_as_defined`: a text that the program gives is the one of the definition, and so is each pixel of a map.
- `everything`: for all bytes of IN, the bytes that a copy of the loop of `run.ml` makes are right by a second statement, which says the rule again in other words. This covers the refusals. The copy is `asked` in the contract. That `run.ml` does the same, and writes these bytes, is not proved but tested.
- `no_other`: two outputs that are right by the second statement for one IN are the same, byte for byte, refusals included. For the aspect this rests on the theorem `aspect_one`, that no direction has two aspects by the bounds. It is proved in Lean, and Vox takes it as an argument.
- In Lean ([Asked.lean](lean/Asked.lean)), for the angle itself, a real number: each direction has one angle; when `sure` is 1 the aspect is the nearest number of thousandths, with 0 for a full turn; `sure` is 1 when no half step is within 10^-9 of a degree; when it is 0 the aspect is the number below a half step that is so close. So the answer is one that the rule allows, and another allowed one differs only near a half step. Lean speaks of `bounds_spec.ml`, translated from the file. `Asked.lean` has the statements and is compiled before the proofs, which it does not know. [look.py](../lean/look.py) and [Look.lean](../lean/Look.lean) of native/lean then read all compiled files as data, give them to the kernel of Lean a second time, and look that each statement has its theorem, which rests on no axioms but `propext`, `Classical.choice` and `Quot.sound`. [Said.txt](lean/Said.txt) has what the theorems, the statements and the translated definitions say as Lean has read them, without notations and with the full names. It was read beside the files that it comes from, and `lean/check.py` refuses any other text. So a file of proofs that changes the language cannot change what is asked, and a comment, a notation or a name that means something else than it seems to mean is seen. This part runs with `build.sh lean` only. Without it nothing but the tests holds the bounds to the angle.

The rule allows two answers near a half step. `no_other` speaks of the bounds in `bounds_spec.ml`, so for these there is one answer. A second program with other bounds may differ near a half step and be right too. From the size of its bounds this one should be sure down to about 10^-18 of a degree. That figure is not proved: `runner_test.py` has 523 directions closer than 10^-9 where it is sure, and 40 within about 10^-19 where it is not.

| Files | |
|---|---|
| `number_spec`, `pixel_spec`, `names_spec`, `question_spec`, `codes_spec`, `answer_spec`, `aspect_spec`, `bounds_spec` | the definition, in the words of the rule |
| `pixel_code`, `order_code`, `percent_code`, `class_code`, `question_code`, `answer_code`, `quarter_code`, `aspect_code`, `program` | the code, proved equal to the definition |
| `plain`, `names_plain`, `codes_plain`, `text_plain`, `aspect_plain` | the second statement |
| `number_laws`, `layout_laws`, `sum_laws`, `rank_laws`, `winner_laws`, `pixel_laws`, `refusal_laws`, `names_laws`, `codes_laws`, `text_laws`, `aspect_laws` | what the definition says is right by the second statement |
| `one_laws`, `whole_laws` | one answer, and all of it together |

How the second statement differs: numbers are read from the last byte and without a bound; maps are found from the end of the file; sums run over the first pixels; the percentile is looked for by counting how many values are at most as large; the winner is found among the pixels and not among the codes; the text of section 7 is not cut, a name is a place in it; the names are spelled by places in the alphabet, and by code; the answer is read from its front; a direction is a fall between two ends, and its sector is the one whose middle is less than 22.5 degrees away.

## What has to be read

A change of the definition alone is caught by the proofs, but for `bounds_spec.ml`, which both statements share: there Lean has to catch it, so only `build.sh lean` does. A change of the second statement alone or of both is caught by the equations of the contract, which say each word again. A mistake that is in these too is caught by a reader or by a test only. So a reader has to read:

- the contract in [build.sh](build.sh), with `right` and the laws. The equations of its part "The other words of the second statement" have the same words as the files below, some in another order: who reads them there, against the rule, does not have to read the files;
- [plain.ml](plain.ml), all: `longer`, `whole`, `as_int`, `within`; `asks`, `choices`, `how_many`, `has_weights`, `size_at`, `behind`, `begins`, `pixels`, `value_at`, `weight_at`; `no_value`, `flat_mark`, `table_at`, `zero_counts`, `only_listed`, `counts`; `adds`, `total`, `of_map`; `is_nearest`, `rounded`, `is_nothing`, `is_number`, `share_says`, `mean_says`, `ranked`, `smallest_says`, `percent_says`, `leading`, `class_says`, `some_flat`, `way_says`, `percents_say`, `map_says`, `maps_say`; `some_negative`, `some_large`, `bad_choice`, `unread`, `bad_value`, `some_wrong`, `some_map`, `is_percent`, `reason`, `pixels_say`;
- [names_plain.ml](names_plain.ml), all: the letters, `coarse_to_fine`, `clay_to_sand`, `moisture`, `dry_to_wet`, `compass`, `code_name`, `has_code`, `water_of`, `land_name`, `land_code`, `same_text`, and the seven words at its end;
- [codes_plain.ml](codes_plain.ml), all: `spelled`, `letters`, `letter`, `is_comma`, `is_blank`, `fresh`, `over`, `a_name`, `word_at`, `land_at`, `code_at`, `known_at`, `no_name`, `stranger`, `has_mark`, `variable_from`, `its_table`, `flags_say`, `alone`, `codes_say`;
- [text_plain.ml](text_plain.ml), all: `is_digit`, `eats`, `unsigned`, `signed`, `behind`, `spelled`, `line_of`, `shows`;
- [aspect_plain.ml](aspect_plain.ml), all: `high`, `wide`, `level`, `stands`; `west`, `east`, `north`, `south`, `fall_east`, `fall_north`, `way_east`, `way_north`, `no_way`, `level_ground`, `to_east`, `to_north`; `east_of`, `north_of`, `near_middle`, `in_sector`; `is_byte`, `four_bytes`, `pixel_says`, `rows_say`; `some_beyond`, `area`, `map_reason`, `aspect_says`;
- the statements of [Asked.lean](lean/Asked.lean): `faces`, `nearest`, `close`, `allowed`, `faces_some`, `aspect_right`, `aspect_clear`, `aspect_one`, `aspect_allowed`, `aspect_free`. `Ground.Vox.aspect_is` and `Ground.Vox.aspect_sure` there are those of [bounds_spec.ml](bounds_spec.ml).

**Shared by both statements**, so that a mistake there would be in both: in `number_spec.ml` the byte at a place (`at`) and how many numbers a file has (`count`); in `pixel_spec.ml` the type of a line of the answer; `bounds_spec.ml` with `sine` and `angle` of [native/ground](../ground), which the theorems in Lean fix. The contract says `at` and `count` in other words, and that a line of the answer has four forms. The tables of names are written twice, in the contract a third time, and the examples have them again. `build.sh` compiles the files of the second statement once more in a folder where only these shared parts are. `marks.py` refuses a name that is given twice in one of these files, or that hides one of OCaml or of a file that is opened, so a word means the same in both compilations. Names of fields are left out of this, as their type says which is meant. The shared `code_of` of native/zones, the number of a character, and `Vox_iarray.at` have no equation of their own.

## Reading a map of directions

**The sector must not be read off the printed aspect.** The sector comes from the direction itself, and the aspect is rounded. A printed 22,500 can be north, as for the fall (408, 985), or north-east, as for (169, 408), and it is the same at each of the eight limits.

## What is not proved

- `run.ml`: its loop, reading, asking, writing, exit codes. `runner_test.py` tests it.
- That the sectors are those of the angle in degrees. The definition is step 5 of the rule as it stands there, and it is proved equal to "nearest middle", with the tangent of 22.5 degrees as √2 - 1. That this is the tangent is not proved here.
- That enough memory and stack is there.
- What the rule itself leaves to others: which pixels a map has, whether a CHOICE is the right one, and what the maps say of the ground.

Trusted: the Vox compiler, its standard library and runtime, and Z3 (known by their checksums), the C compiler and linker of the system (not known by a checksum), Lean (known by one checksum of its program, libraries and compiled files, in the folder of the user's home that the system names) and Mathlib (a checksum is compared, and another one is said and is no error), the array library of Vox, `Fill.blank` of [native/library](../library/README.md), which makes an array and is not total for want of memory, `code_of` of [native/zones](../zones), `translate.py` of native/ground with the four changes that `lean/check.py` names, and `vox2lean.py` of native/lean, which it uses to read the syntax tree, that the theorem `aspect_one` of Lean is the type `aspect_one` of `whole_laws.ml`, the Python at `/opt/homebrew/bin/python3`, and `build.sh`, `trusted.py`, `marks.py`, `lean/check.py`, and `look.py` and `Look.lean` of native/lean themselves.

## Tests

- `examples.py`: the examples of the rule and others, worked out by hand from its words: on and beside each limit, each reason, ties of the mean, share, percentile, smallest value, distance and class, each name of each table, signs that look like others.
- [against_reference.py](against_reference.py): the same made-up questions for a [second program](../../reference/sites/README.md), which another author wrote from the rule alone. Every figure and name is compared, and the reason of each refusal.
- `effects.py`: each number of seven questions changed alone. The list of those without an effect has to be the expected one.
- `runner_test.py`: files, pipes, exit codes, small stacks and large files, among them a map of 3,780,000 pixels with 37,800 different surroundings, and `model.py`, a second program in Python by the same author, on made-up questions and on directions near half steps, with 40 where the program is not sure.
- `breaks.py`: 268 planted changes, with the outcome that each has to have; the run takes 26 minutes. 136 are in the definition, the code or the second statement, and the proofs reject them. 33 are made alike in the definition, the code and the second statement, and a law of the contract rejects them. 25 are in `run.ml` or in the bounds and are found by tests, 38 in the files of the build, 18 in what Lean checks and 2 with another home folder. 3 statements that hide a notation, have a name of their own in the place of a real one, or say less, with proofs that fit, are refused by the comparison with `lean/Said.txt`. 5 say the same in other words and have to pass. 8 are other settings, with and without the line that keeps each away. A full turn of 360,000 in `bounds_spec.ml` passes every proof in Vox and is caught by Lean alone.

## How the words were read

- The percentage is asked for in millionths, as above, since the rule refuses one that is not whole.
- A class that is not in the table is a missing class in the answer with `after`, also when it is 0 with `zero` = `value`.
- With `listed` = `before`, a code that is not in the table still has to be from -1,000,000 to 1,000,000.
- "Fewer numbers" and a wrong length of the file are no reasons of the rule. They stand where the program cannot look further: *Size* and *Long* are seen before the length.
- In section 2 a list has as many numbers as `e` or `s` says. The rule's order puts *Ground* before *Map*, so the sizes are looked at even when the map has another shape.
- A direction of a site with ties counts flat pixels neither for nor against.

## Lines, reuse and speed

| Definition | Laws | Code | Not proved | Tests |
|---|---|---|---|---|
| 840 | 1602 | 475 | 19 | 1163 |

Lines without comments and empty ones, counted by `experiments/reuse/count.py`. The definition has both statements. The laws have the proofs in Lean with them. The tests are the files in Python, `marks.py`, `breaks.py` and `lean/check.py` with them. `build.sh`, with the contract, is not counted. `lean/Look.lean` is used by other folders and not by this one.

Reused: `Fill` of native/library for the tables of the aspect; the bounds of the sine from native/ground, and part of the proof from [native/forest_maps](../forest_maps/README.md) in `lean/Bounds.lean`, as the file says; `code_of` from native/zones. `mode` of the library works on arrays of small codes with counts and not on weights up to 10^12, and `rounding` on machine numbers, where sums here pass 64 bits. `marks.py` and `build.sh` come from [native/farm_water](../farm_water/README.md) with changes.

On a Mac mini:

| Input | Time | Memory |
|---|---|---|
| question 1, 10,000,000 pixels with weights, 160 MB | 3.0 s | 0.9 GB |
| question 2, 10,000,000 pixels with weights | 2.3 s | 1.2 GB |
| question 4, one map of 10,000,000 pixels; five such maps, 400 MB | 3.6 s; 17 s | 1.0 GB; 1.5 GB |
| question 7, 3163 by 3163 pixels, 80 MB | 3.9 s | 0.15 GB |

About 2 s of question 7 go to its tables, which are made for more than 3,000 pixels. The largest inputs that the rule allows, as 10^9 pixels or a map of 40,000 by 40,000, were not run.
