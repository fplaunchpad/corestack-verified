# The water and the drought of a farm

The [rule](../../experiments/coverage/farms/rule_2.md) in Vox, all of its sections: one map from the maps of several zones (2), evapotranspiration corrected by the cropping intensity (3), the moisture adequacy index (4), how often drought comes and how strong it is (5), and the same for moderate and severe years (6). These are entries 247, 248, 249, 253 and 254 of the catalogue. All choices of the rule are arguments.

```
native/farm_water/build.sh             # proves everything, links the program and tests it, about 90 s
python3 -I native/farm_water/breaks.py # deliberate mistakes, two at a time, after build.sh
```

`native/build/farm_water/farm_water` has two forms. `farm_water IN OUT` takes the questions of sections 3 to 6, one on a line. `farm_water maps IN OUT` takes one question of section 2. A file of questions that is called `maps` has to be given as `./maps`.

| Exit code | Meaning |
|---|---|
| 0 | OUT is written, and `done` is printed. A refused line of questions is an answer like others |
| 1 | the words behind the program are not one of the two forms |
| 2 | the maps are refused. The reason is printed, and OUT is not touched |
| 3 | a file cannot be read or written, the stack is full, or anything else fails. OUT is then as it was. When writing itself failed it is not complete. When only `done` cannot be printed, as when standard output is closed, OUT is complete |
| 134 | the system has no more memory. The runtime of OCaml then ends the program. This is what the first review reports, and it has no test here |

A pipe that nobody reads any more is a failure like others, and ends with 3. OUT is opened when the whole answer is there, so IN and OUT can be one file.

## Sections 3 to 6: lines

Numbers are whole, decimal, of any size, with an optional minus, and with blanks, tabs or returns between them. `M` = -1000000000000000000 means missing. Units are those of the rule. One line is written for each line of IN, also for an empty one.

| Line | Asks |
|---|---|
| `3 gaps y x`, then 12 AET from July | section 3. `gaps`: 0 `skip`, 1 `empty`, 2 `scale` |
| `4 water decide annual aetyear petyear over under`, then `AET PET W` for each of 12 months | section 4. `water`: 0 `raw`, 1 `only`, 2 `mixed`. `decide`: 0 `exact`, 1 `rounded`. `annual`: 0 `band`, 1 `corrected` |
| `5 need dry n`, then for each of n years `MAI class` of July, August, September, October | section 5 |
| `6 need kind n`, then the same | section 6. `kind`: 0 `mode`, 1 `worst` |

W is the exact corrected month, in 10^-14 mm a day. The exact corrected year is `over` / `under`, in 10^-14 mm. `under` is at least 1, and the fraction need not be in lowest terms. The year is missing when the fraction is `M`: write `M 1`. Section 3 gives W, `over` and `under` just as section 4 takes them.

An answer begins with 0:

| Asked | Behind the 0 |
|---|---|
| 3 | places 1 to 12: the corrected months, rounded to units. 13: the year in units. 14: how many months are there. 15 to 26: the exact months W. 27 and 28: the exact year, `over` and `under`. With `scale` this is S · D over T |
| 4 | places 1 to 24: MAI and class of each month. 25: MAI of the season. 26: MAI of the year. 27: how many months had a ratio above 1 |
| 5 | the word, N, D, the return period in hundredths of a year, the intensity. The word is 0 for `no data`, 1 for `none`, 2 for `drought` |
| 6 | these five for the moderate years, and then for the severe years |

Any other line is one number, the reason:

| Number | Reason |
|---|---|
| 1 | a word of the line is no whole number |
| 2 | the numbers are no question: another first number, a choice that is not listed, fewer numbers than stand in front of the lists above, or `under` below 1 |
| 31, 32, 33, 34 | section 3: *Year*, *Months*, *AET*, *Intensity* |
| 41, 42, 43, 44 | section 4: *Months*, *Rate*, *Corrected*, *Year* |
| 51, 52, 53, 54, 55, 56 | section 5: *Need*, *Dry*, *Years*, *Months*, *Value*, *Pair* |
| 61, 62, 63, 64, 65 | section 6: *Need*, *Years*, *Months*, *Value*, *Pair* |

The first reason in this order is given.

## Section 2: maps

IN is a row of whole numbers of 8 bytes with a sign, the lowest byte first (numpy `<i8`), and nothing else:

1. `low` (0 `mark`, 1 `zero`), `by` (0 `band`, 1 `pixel`), K, B, P;
2. for each map its number of bands and its number of pixels, which have to be B and P;
3. the values: map after map, in it band after band, in this pixel after pixel.

OUT has 9 bytes for each value, band after band and in it pixel after pixel: the value (`<i8`) and one byte with the place of its map, 1 to K, or 0. In numpy this is `[('v', '<i8'), ('k', 'u1')]`.

| Printed | Reason |
|---|---|
| 1 | the file has fewer than 40 bytes, or `low` or `by` is not 0 or 1 |
| 21 | *Size* |
| 22 | *Map*: the file has not the length that K, B and P ask for, or a map has other bands or pixels |
| 23 | *Value* |

## What is proved

| File | |
|---|---|
| [rule_spec.ml](rule_spec.ml), [question_spec.ml](question_spec.ml), [text_spec.ml](text_spec.ml) | the definition for sections 3 to 6, in whole numbers without a bound. The first two are also the code |
| [scan.ml](scan.ml), [program.ml](program.ml) | the code that reads and writes lines |
| [plain.ml](plain.ml), `line_right` in [whole_laws.ml](whole_laws.ml), parts of [text_laws.ml](text_laws.ml) | the second statement: which numbers are right for a line |
| [mosaic_spec.ml](mosaic_spec.ml), [mosaic.ml](mosaic.ml), [mosaic_plain.ml](mosaic_plain.ml) | definition, code and second statement for section 2 |
| files with `_laws` and `_unique` | the theorems that join them |

**From bytes to bytes.** [build.sh](build.sh) writes out what has to be proved, `contract` for lines and `maps` for maps, with full names. The program is asked for one piece of the answer after the other until there is none, as `run.ml` does. What comes is the answer of the definition, and it is right by the second statement, for every input, accepted or refused. This code ends and raises nothing, as long as there is memory and stack.

**The second statement** uses no function of the definition for figures, refusals and places. It names each number by its place in the line or in the file.

| Figure | Definition | Second statement |
|---|---|---|
| rounding | a division | 2a - b < 2mb and 2mb ≤ 2a + b |
| the numbers `k(m)` | the table of the rule | the formula of the rule, with the root of 3 to 16 places. `rate_told` and `root_told` prove the table for a number just below the root and for one just above |
| days | the calendar of the Gregorian year | every fourth year; the two agree for the years that are taken |
| year of section 3 | sums down a list of months | sums over the exact months that are given out |
| class | nested limits | two conditions, each in both directions |
| season | sums over the input | the mean of the numbers that are given out |
| type of a year | comparing three counts | the class that beats each other class |
| intensity | a sum of twelfths | the sums of the years with 1, 2, 3 and 4 months, apart |
| map of a pixel | a search from the first map on | the value of a map with none in front of it that settles the pixel |
| number of a file | two halves of 32 bits | eight bytes, one after the other |

**One answer only.** Two outputs that are both right by the second statement for one input are equal, character by character or byte by byte, refusals included: `only_one` in [same_laws.ml](same_laws.ml) for lines, and in [mosaic_unique.ml](mosaic_unique.ml) for maps. This does not say that the one answer is what the rule means. That is by reading, and the examples test it.

**The order of the years has no effect**, from the characters of a line to those of its answer, in sections 5 and 6, refused lines too: `order_of_years` in [order_laws.ml](order_laws.ml). It is said of two lines whose numbers are the same but for exchanges of a year with the one behind it, as many as one likes, one after the other. That such exchanges reach every order is well known, and no theorem here says it.

**The two sections agree.** For one farm, section 5 with `dry` 1 and section 6 with `worst` are both refused or both answered, N is the same, and D of the moderate and of the severe years add up to D of the drought years (`sections_agree`). The exact sums of the yearly means add up too (`types_add_up`). The rounded intensities need not. These theorems are in what `build.sh` writes out.

**Shared by both statements.** What a mistake here means is not caught by comparing the two:

- `lines_from` and `cut`, which cut text into lines and words. Laws of their own say what they are, and that no other way of cutting is right (`cut_into`, `is_cut`, `one_cutting`, `one_cut`). `append` and the byte at a place, `at`, are used in these laws.
- The numbers of a line: `values` and the meaning of a digit are said a second time in `text_laws.ml`, and the numbers of the answer are read back with the same `values`.
- The number of a character, `code_of`; and that a byte outside 0 to 255 would count as 0, which does not occur.
- The limits, the format and the numbers of the refusals are written in both. The whole numbers and lists are those of Vox.

## What is only tested

[run.ml](run.ml) is not proved: files, exit codes, messages, and putting the pieces one behind the other.

- [examples.py](examples.py): all examples of the rule, and others that were worked out from its words, for each reason, and for two reasons at once: 3,468 lines and 592 files of maps. The limits of the refusals, of the classes, of `need` and `dry`, of the ratio 1 and of a value that is there have an example on both sides. A half is tried in each figure that is rounded; in the year of section 3 with `skip` and `scale`. With `empty` no intensity from 0 to 30,000 gives a half, which a run over all of them showed. Where one value could stand in for another, each is tried with the other missing or 0: AET and W for each `water`, the two years for each `annual`, and MAI and class of a month. Each month, each place of a year, each of 100 maps and bands and each crop year from 1900 to 2098 is tried alone. Among the others are a corrected year below 1 unit, `mark` with `pixel`, the factor 10^10, the year as a fraction, and values without effect that are refused.
- [model.py](model.py): the rule once more in Python with fractions. It agrees with each example whose file is made of whole numbers.
- [effects.py](effects.py): changes each number of 13 questions alone, and has a list of those that do not show.
- [runner_test.py](runner_test.py): 942 runs of the built program on exact bytes, made-up questions, large files, answers above 1 GB, links, pipes, also closed ones, a full disk, a full stack, and closed or full standard output and error.
- [against_reference.py](against_reference.py): the program that another author wrote from the rule alone ([reference/farms](../../reference/farms/README.md)) gives the same answers and refusals for 30,000 made-up cases. Of 16 mistakes in a copy of that program all are seen.
- [breaks.py](breaks.py): deliberate mistakes.

| Mistake | How many | Found by |
|---|---|---|
| in the definition and the code | 90 | a file of laws, in Vox |
| 999 years in section 6, also in the second statement | 1 | `order_laws.ml`, in Vox: section 5 takes 1,000 |
| in the code alone | 19 | Vox |
| in the second statement, which then says less | 36 | a file of laws, in Vox |
| in the definition, the code and the second statement alike | 22 | `examples.py`; every proof holds |
| in `run.ml` | 27 | `runner_test.py` |
| in the definition or the code, without the laws | 14 | the test that is named |
| a step on trust, a weaker law, another compiler or interpreter, a function of the shell and so on | 35 | `build.sh` |

Five other ways to write the same are accepted, and three settings and one old file do not change what `build.sh` does.

That the program catches each kind of failure, and not only those that a test brings about, is by reading: a change that lets a rare one through is not found. One example is a memory that is too small for the answer.

**The first review**, of version 1, made 62 changes and found no wrong answer in the program. In version 1 they were found so:

| Change | How many | Found by Vox | Found by a test alone | Not found |
|---|---|---|---|---|
| in the definition and the code | 20 | 20 | | |
| the same 20, also in the second statement and in the laws where that was needed | 20 | 5 | 11 | 4 |
| in what both statements share or both write down | 2 | 1 | 1 | |
| in the proved code alone | 8 | 8 | | |
| in `run.ml` | 12 | | 8 | 4 |

The four that were made alike and not found: a half in the year of section 3 that goes down, 999 years at most in section 6, no look at the shape of map 5 and later, and P below 10^8. A fifth, a year of section 3 with water 0 as missing, was seen by made-up questions in `runner_test.py` and by no example. All five have examples of their own and are in `breaks.py`. The 999 years are found by a proof too, since the two sections have to agree. Of the four in `run.ml`, an empty OUT that is deleted and an answer that is cut at 1 GB have tests and are in `breaks.py`; one that catches only some failures is not found; and one, that does not close standard output before the program ends, changed nothing that the reviewer could see. The review also found the closed pipe that ended the program with a signal, and that `build.sh` could be led to another `python3`, or to a function of the shell in its place.

**The second review**, of version 2, made 64 changes and found no wrong figure. In version 2 they were found so:

| Change | How many | Found by Vox | By `examples.py` | Only by `runner_test.py`, one of them by `effects.py` too | Not found |
|---|---|---|---|---|---|
| in the definition and the code | 21 | 21 | | | |
| the same 21, also in the second statement and in the laws where that was needed | 21 | | 19 | 2 | |
| in the proved code alone | 13 | 13 | | | |
| in `run.ml` | 9 | | 4 | 3 | 2 |

So a rule that is misread alike in both statements passes every proof, and only the tests show it. The two that no example showed took one year of section 4 where the other is missing. The two that nothing found were in the runner: an IN whose name begins with `maps` was taken for a mistake, and refused maps above 1 MB all had the reason 22. All four have tests and are in `breaks.py`. The review also found that `build.sh clean` kept the settings of the caller. It takes no words, and looks at its settings itself.

## How the rule was read

- *A number that is not whole* is refused by the reason for that number, says the rule. In this format such a word is no number of a place, and the line has the reason 1. The bytes of a map are always whole numbers.
- *Another word for a choice* is a mistake of the caller, for which the rule has no reason. Here it is 2, and 1 for maps.
- *A year without four MAI and four classes*: the line does not have 8n numbers behind n. So a wrong n is *Months*, and n above 1,000 is *Years* before that. n below 0 is *Months*.
- *Two numbers for each map* stand in the file so that a map of another shape can be refused as *Map*. A map with too few values shows only in the length of the file, and which map it is is not said.
- *The word* is a number from 0 to 2.
- *The number of months above 1* counts a month only when its ratio is there, with the exact water of step 1, also with `rounded`.
- *Years have no year number*, so a year that is given twice counts twice, and nobody is told.

## Not said

- That AET, PET, the intensity and the maps are right, that maps are in the order of their zones, or that all are on one grid.
- That W, the corrected year and the yearly bands fit to each other, or MAI to its class. The rule does not check it either.
- The mean of a map over a farm, which stands between sections 2 and 3, is in [native/overlaps](../overlaps/README.md). No theorem joins it with these. The values of section 2 are in millionths of a mm, and section 3 takes AET in ten-thousandths: 100 of the first are one of the second. Nothing here divides by 100, and nothing would notice if it were forgotten, but for values above the limit of section 3.
- That an answer of section 3 is a question that section 4 takes, or an answer of section 4 one that section 5 takes. No theorem joins them. The second review ran 300 chains from section 3 to 5, and none was refused. Another run took 2,400 made-up farm-years through sections 3 and 4, and 8 years of each of 300 farms on to 5 and 6, with the same result.
- What a reader has to know before the figures are used: [section 7 of the rule](../../experiments/coverage/farms/rule_2.md#7-what-a-reader-of-the-figures-has-to-look-at). Its last three points weigh most here: the correction does not ask how much of the farm is cropped, `scale` is too low when the monsoon months are missing, and an AET of 0 counts as measured.
- That the rule is what the team wants, or what CoRE Stack does.

## Trusted

Vox and Z3, the OCaml compiler and its system, and the array library of Vox, whose ten files `build.sh` compares with a checksum. One step on trust is compiled here, `code_of` in `native/zones/maps_spec.ml`: a character has a number, always the same. That it is the number of the byte is tested, for all 256.

`build.sh` ends with an error when `trusted.py` finds another such step, when `marks.py` finds a function that is not total or a step that runs at the start, when the contract does not follow, when a file holds a module with the name of another, when `order.txt` has other files, or when the compiler, `areas/voxc` or Z3 has not the known checksum. `OTHER_VOX=1` allows another, and the last line says so. It clears old files. It takes no words. When it finds other settings than those that its first lines name, it runs itself again without them. It takes the system's own folders first for commands.

What is still trusted of the machine:

- the system with `/bin/bash`, `/usr/bin/env`, `shasum`, `grep` and the other commands in its folders;
- the Python at `/opt/homebrew/bin/python3`, which runs `trusted.py`, `marks.py` and the tests. Its place is fixed, and its version is printed. It has no checksum. `PYTHON` names another, which needs `OTHER_VOX=1`;
- the C compiler, the linker and the standard library of OCaml that the compiler uses;
- that `build.sh` is started as a program. With `bash build.sh`, functions of the shell from the caller could stand for its first commands;
- `build.sh`, `trusted.py` and `marks.py` themselves, which nothing checks.

It does not catch a definition or second statement that is changed to say something else and still allows one answer. So a reader has to read

- [plain.ml](plain.ml) and [mosaic_plain.ml](mosaic_plain.ml), all of them;
- `line_right` and `all_right` in [whole_laws.ml](whole_laws.ml);
- in [text_laws.ml](text_laws.ml) how the input is cut: `sort_of`, `bytes`, `stop_of`, `no_feeds`, `glued`, `cut_into`, `solid`, `after` and `is_cut`; what a word is worth: `places`, `value`, `stands_for`, `some_bad` and `values`; and how a line is written: `neat`, `bare` and `one_line`;
- `append`, `at` and `cut` in [text_spec.ml](text_spec.ml), which these use.

## Library, lines and speed

`areas/voxc` is used, and `code_of` from [native/zones](../zones). No block of [native/library](../library/README.md) is. They work on machine numbers in arrays, and the exact year here is above 64 bits: `rounding` and `levels` would need a form in Bigint, `mode` one over a list. `scan.ml`, `text_spec.ml`, `program.ml`, `text_laws.ml`, `same_laws.ml`, `marks.py` and `build.sh` come from [native/dry_weeks](../dry_weeks/README.md) with changes.

| Definition | Laws | Code | Not proved | Tests |
|---|---|---|---|---|
| 488 | 981 | 284 | 27 | 788 |

Lines without comments and empty ones, counted by `experiments/reuse/count.py`. The tests are the seven files in Python, `breaks.py`, `marks.py` and `against_reference.py` with them. The definition has both statements, and most of it for sections 3 to 6 is also the code. `build.sh` is not counted.

On a Mac mini that was also doing other work:

| Input | Time | Memory |
|---|---|---|
| section 3, 100,000 farm-years; 800,000 | 3 s; 20 s | 0.6 GB for the larger |
| section 4, 100,000 farm-years; 800,000 | 4.5 s; 36 s | 0.6 GB for the larger |
| section 5, 100,000 farms with 9 years | 3 s | |
| section 2, 2 maps of 12 bands and 5,000,000 pixels, `pixel`, 960 MB | 3 s | 1.5 GB |

The time of the lines goes to whole numbers without a bound. It also grows with the square of the digits of a number: one of 100,000 digits takes 3 s, and one of 200,000 takes 11 s. The input and the answer are in memory: 510,000,000 empty lines, with an answer of 1 GB, take 11 s and 2.6 GB. A line of a million numbers needs more than a small stack; with a full stack the program ends with 3.
