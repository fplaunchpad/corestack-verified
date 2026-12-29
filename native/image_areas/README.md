# Means of images in an area, and pixels in rings

Sections 2 and 3 of the [rule](../../experiments/coverage/images/rule_3.md) in Vox, from the bytes of a file to the bytes given out. One program answers four questions: the figures of groups of pixels over many images; in which ring around a point each pixel lies; the groups for a series of images in which each image names its class map; and the groups of the rings, from the places of the pixels to the figures. [boundary.md](../../experiments/coverage/images/boundary.md) says where the rule stands. The images, the weights, the classes, the heights and the length of a degree are inputs. Nothing here says that they are right.

```
native/image_areas/build.sh             # proves everything, links the runner and tests it, about 3 min
python3 -I native/image_areas/breaks.py # deliberate mistakes, two at a time, about half an hour
```

## Input and output

`native/build/image_areas/image_areas IN OUT`. IN is one question: a row of whole numbers of 8 bytes each, the lowest byte first and with a sign (`<i8` in numpy), and nothing else. `M` is -10^18. That is outside the range of every number of the rule, so -1, -9999 and -10^12 are numbers like others.

| Question | The first numbers | Then |
|---|---|---|
| 1, groups | `1 n G T lo hi least a b` | the length of each of the `G` lists, -1 for the word `all`; the lists, one behind the other; `n` weights; `n` classes; `T` images of `n` values |
| 2, rings | `2 n R w px py h kx ky inner step` | the `w` wanted classes; `n` times x; `n` times y; `n` classes; `n` heights |
| 3, a series | `3 C a' b'`, then `1 n G T lo hi least a b` | the lengths and the lists as in question 1; `n` weights; `C` class maps of `n` classes; `T` images of `n` values; for each image the number of its class map, from 1 to `C` |
| 4, groups of rings | `4`, then all numbers of a question 2, then `1 n G T lo hi least a b` | the rest of question 1 without its classes, for the same pixels. The code of a pixel is its class |

The calculations of section 4 of the rule. *In full* is from the values of the pixels, with their classes and weights, to the figures, in one question. The weights are an input as in the other counted proofs: that they are the shared areas is not said here. How the value of a pixel comes from many images is outside this folder for all of them.

| Entry | | Question | What the caller brings beside the values, the classes and the weights |
|---|---|---|---|
| 3, 148, 230 | in full | 1 | nothing |
| 231 | in full | 3 with `T` = 0, a class map for each year, `a'` = 1 and `b'` = 100,000: S in cm² and in 0.001 ha | nothing |
| 155 | in part | 3, with a class map for each July-June year | which class map each image has. By the rule it is the one of the year from July of the calendar year in which the window of 364 days begins. Nothing here can see that another one is named |
| 149 | in part | 4 | the NDMI, already made from its two bands and rounded to millionths; `kx` and `ky`, the length of a degree at the point; and the height of the point |

OUT is text with one figure on each line, and a minus alone for `M`. The first line is 0, or the reason for a refusal, and then there is no other.

| Question | Behind the 0 |
|---|---|
| 1 | n, W, `open`; for each group m, S, share; then for the first group in each image, the second group in each image and so on: mean, reason, k, K, known share |
| 2 | the code of each pixel |
| 3 | n, W; for each class map `open`, and for each group m, S, share, S'; then for the first image each group, for the second image each group and so on: mean, reason, k, K, known share, with the classes of the map that the image names. S' is nearest(S · `a'` / `b'`), rounded once from the exact sum |
| 4 | that of question 1 |

| Refused | |
|---|---|
| 1 | no question: the first number is not 1, 2, 3 or 4, there are fewer than 9, 11, 13 or 12 numbers, or the question inside 3 or 4 does not begin with 1 or 2 |
| 2 | the file is longer or shorter than its numbers say |
| 11 to 17 | *Size*, *Weight*, *Class*, *Limits*, *Value*, *Least*, *Scale*. In question 3, *Size* has `C` from 1 to 1,000 and `n` · `C` up to 10^9 too, and *Class* is about all maps, also one that no image names |
| 18, 19 | only in question 3: *Map*, an image names a class map that is not there; *Unit*, `a'` is not from 1 to 10^9 or `b'` not from 1 to 10^12 |
| 21 to 27 | *Size*, *Point*, *Degree*, *Ring*, *Position*, *Class*, *Height* |

The first that holds is given, in this order but for 2, which comes behind *Size*, as the length follows from the sizes. A file without room for the lengths of the lists has 2, before these lengths are looked at. Question 4 has 21; then 2 when there is no room for the first numbers of question 1 or its 1 is not there; then 22 to 27; then the reasons of question 1, with 2 also when its `n` is another one.

The program prints `done` and ends with 0, also for a refusal. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, a reader goes away, the stack is full or anything else fails. OUT is opened when the whole answer is there, so it is as it was when IN cannot be read. After a full disk it can be there in part. IN and OUT can be one file, and then a failure to write loses the input.

## Files

| | |
|---|---|
| [file_spec.ml](file_spec.ml) | a row of numbers: the stored file, or one put together from pieces of it and from codes |
| [group_spec.ml](group_spec.ml), [ring_spec.ml](ring_spec.ml), [asked_spec.ml](asked_spec.ml), [made_spec.ml](made_spec.ml), [answer_spec.ml](answer_spec.ml) | the definition: section 2, section 3, the places in a row with the refusals, questions 3 and 4, and writing |
| [tally_laws.ml](tally_laws.ml), [tally_code.ml](tally_code.ml), [layout_laws.ml](layout_laws.ml), [group_code.ml](group_code.ml), [circle_laws.ml](circle_laws.ml), [ring_code.ml](ring_code.ml), [made_code.ml](made_code.ml), [program.ml](program.ml) | the code. One pass over the pixels for each image fills a table with the sums of each class, and a group adds up its classes. The ring is found by halving. The code takes a function that reads a number, so the rows of questions 3 and 4 are never built |
| [plain.ml](plain.ml), [plain_groups.ml](plain_groups.ml), [plain_rings.ml](plain_rings.ml), [plain_made.ml](plain_made.ml), [plain_answer.ml](plain_answer.ml) | the second statement |
| [file_laws.ml](file_laws.ml), [figure_laws.ml](figure_laws.ml), [place_laws.ml](place_laws.ml), [list_laws.ml](list_laws.ml), [account_laws.ml](account_laws.ml), [group_laws.ml](group_laws.ml), [ring_laws.ml](ring_laws.ml), [refusal_laws.ml](refusal_laws.ml), [row_laws.ml](row_laws.ml), [series_laws.ml](series_laws.ml), [both_laws.ml](both_laws.ml) | that both say the same |
| [whole_laws.ml](whole_laws.ml) | that the second statement allows one answer |
| [heart_laws.ml](heart_laws.ml), [together_laws.ml](together_laws.ml), [met_laws.ml](met_laws.ml) | what a reader would expect, and that the conditions of these laws are met |
| [run.ml](run.ml) | opens files and writes, not proved |
| [build.sh](build.sh), [marks.py](marks.py) | the checks, and the contract written out once more |
| [model.py](model.py), [examples.py](examples.py), [effects.py](effects.py), [runner_test.py](runner_test.py), [breaks.py](breaks.py) | tests |
| [against_reference.py](against_reference.py) | a test beside build.sh: made-up questions, answered by [a second program](../../reference/image_areas/README.md) that another author wrote from the words of the rule alone. For the seeds 1, 4 and 5, 29,507 questions of all four kinds, none of the answers differs. Questions with more than a million numbers are not among them. Of 48 changes in the part of that program for questions 3 and 4, 33 give another answer and 3 crash it; the other 12 are in comments, in checks of a wrong form, or in sizes that need files of some GB |

## Proved

**The program** (`contract` in [build.sh](build.sh)). For each file, accepted or refused, it gives the text of the definition, and this text is right by the second statement. All proved code is total: it ends and raises nothing, as long as there is memory and stack.

**The second statement** says the rule in another way:

| | Definition | Second statement |
|---|---|---|
| places in the file | counted from its front | the pixels counted from its end |
| a number of the file | cut off at the ends of `int` | without a bound |
| sums | over the list of the members, and of those with a value | accounts that go from pixel to pixel. Each pixel adds its weight times its value once, or nothing |
| a quotient | a division | held between two products |
| reason | the first that holds | what each number says of n, m, S, k and K |
| ring | D between two squares of radii, the first ring that fits | how many circles the pixel is beyond, by (r - e)(r + e) < n², with e to the east and n to the north |
| code | five steps in their order | the least of three marks: 0 surely not, 1 not known, 2 yes |
| class maps, images and names in question 3 | behind the weights, counted from the front | in front of the end, counted from it |
| refusals | what is in its range | what is outside |
| text | written | read from its front |

It compiles in a folder without the definition. There it finds only the byte at a place and how many numbers a file has (from `number_spec.ml`), what a row is and how many numbers it has (from `file_spec.ml`), and the type of a figure. Both statements share these, so a mistake there is one for both.

They also share the way in which questions 3 and 4 are answered: both put a row together for question 1. The order of the numbers in the file, the limits and the order of the reasons are written once more in the second statement, but by the same author from the same words. A misreading of these would stand in both, and only the examples and the second program can show it.

**One answer only** (`no_other`). Two texts that are right by the second statement for one file are equal, sign by sign, and so are the figures that they show.

**What a reader would expect.** Each law is about lists of pixels, with weights from 1 up where it says *fair*.

| Law | |
|---|---|
| `mean_within` | when each value used is from u to w, the mean is from nearest(u · a / b) to nearest(w · a / b). With `a` = `b` it is from u to w. `means_in_the_limits`: for each file, with `lo` and `hi` as u and w |
| `outsider_figures` | a pixel that is no member changes none of the five figures of a group and an image. There has to be another pixel: else the reason is 1 without it and 2 with it. It does change W, and so the share of the group |
| `any_order` | lists with the same pixels, each as often, have the same n, W and `open`, and the same m, S, k, K and Q for each group. All figures are made from these |
| `parts_of_the_whole` | 0 ≤ k ≤ m ≤ n and 0 ≤ K ≤ S ≤ W, and both shares are from 0 to 1,000,000 |
| `heavier_figures` | all weights times one c from 1 up: the same mean, reason and shares |
| `added_up` | the sums of two groups without a common class add up to those of the group with both lists |
| `twice_is_once` | a class that is twice in a list counts once |
| `groups_fill_the_area` | when each class of a pixel is in one group, the S of the groups and `open` add up to W. `classes_fill_the_area`: for each file, with one group for each class |
| `rings_then_groups`, `its_numbers` | question 4 is question 2 and then question 1: its figures are those of question 1 about the row whose classes are the answer of question 2, and each other number of the row is one of the file |
| `series_is_question_1` | in question 3 the five figures of a group in an image are those of question 1 with the class map that the image names. That question 1 is not refused (`map_accepted`), so the laws above hold for it |
| `maps_are_question_1` | in the answer to a question 3, n, W and, for each class map, `open` and the m, S and share of each group are the figures that question 1 answers about this map, each at its place in the file of answers, and S' is nearest(S · `a'` / `b'`) for the exact S. It holds without an image too, which is entry 231. As question 1 is not refused, `parts_of_the_whole`, `added_up` and `groups_fill_the_area` hold for each map |
| `same_area` | all class maps of a question 3 have the same W |
| `one_ring` | a distance is in one ring at most |
| `the_disc` | the rings together are what lies beyond the inner circle and not beyond the outer one, and the point itself when `inner` is 0 |
| `must_be_sure` | when no class and no height is missing, the code is a number |

**The conditions are met.** The pixels of each accepted file are fair (`pixels_are_fair`), and its point fits the laws on rings (`point_told`). Two neighbours in a list can change places (`swapped`). For each n, `G` and `T` within the limits there is an accepted file (`any_question_about_groups`), for each n and `R` one about rings, for each n, `G`, `T` and `C` a series (`any_series`), and for each n, `G`, `T` and `R` one of the kind 4 (`any_question_about_both`). Vox knows no character with a given number, so these four laws take as given that there is one for each number from 0 to 255.

**What the words mean.** `words.ml`, which `build.sh` writes, has an equation for each of 260 words, but for one: all of the definition, of the second statement and of the eight files of laws that the contract speaks of. `marks.py` holds each against the text of its definition, sign by sign. The three constants of `number_spec.ml` and `pixel_spec.ml` have it as their type. The one without is `count`. It has a law in its place, as Vox does not allow its division in a statement. The files that come from other folders define words that are not used here, and these are among the 260.

None of this says that the rule is right, or that both statements read it right. Where they misread it in one way, only the examples can show it.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones, which takes a character as its number; `Fill.blank`, which makes an array of a given length and is not total, as memory can end; and [run.ml](run.ml), with a checksum of the text that was read and tested.

## Tested only

- `examples.py`: 2,277 questions, with all examples of the rule. The answers were worked out by hand from its words; many of the refusals are made in loops, with the reason written beside each kind.
  - *Ranges.* The least and the largest of each range with its neighbours, a number beside the range on both sides, and lists of 1, 2, 3, 255, 256 and 257 classes.
  - *Refusals.* In each question every reason is there alone, and at least one fault of it with one fault of the next reason. That is not each fault with each other: for the questions 1 and 4, pairs of reasons that are further apart are mostly not tried. For question 3 all pairs are there, with three maps and three images: 29 faults, those in classes, values and names at each map, image and pixel in turn, each alone, with a number too few, and with each other one. Each refusal is there too with nothing that needs it: without a pixel, an image, a class or a value, with the word `all`, with no member, and for the rings with a pixel at the point, far away, or without a class or a height. `n` · `T` = 10^9 + 1 is there with four numbers of images, and `n` · `C` with two.
  - *Sizes.* 8 questions have another answer at each far place, worked out by a formula in `examples.py` and not by `model.py`: 1,000 images with 300 groups of 256 classes, 1,000 maps with 1,000 images, 300 maps that turn, 255 rings with 1,000 images, and 100,000 pixels in each of the four questions. 24 more have a fault at the last place. Above 100,000 pixels only `runner_test.py` looks, at 200,000 and 10,000,000. That `n` · `T` = 10^9 is allowed is proved, and the examples only show that it is no *Size*, as such a file has 8 GB. Question 3 with more than 100,000 pixels and question 3 with both many maps and many pixels are not tried.
  - Each bound and each comparison of `model.py` was changed by one, once, by a script that is not kept here: the examples find all but those that change no answer.
- `model.py`: the rule once more in Python, by the same author. 12,000 made-up questions of the four kinds, no difference. It finds slips and no wrong reading.
- `effects.py` changes each of 190 numbers of 6 questions alone. Each leads to another answer, but for 11 that are listed there with the reason.
- `runner_test.py`: 21,239 runs, 12,000 of them the made-up questions. Each of the 256 bytes at each of the 8 places of two numbers, each number of five questions with a power of two added, pipes, links, names such as `-` and `.csv`, a full disk, standard error closed or full, signals, a full stack, one file for IN and OUT, 10,000,000 pixels without an image, around a point, with 320 MB in, and in groups of rings, with 480 MB in.
- `breaks.py` plants 226 mistakes and settings, and each is found where it should be. A solver that gives up counts as not found:

| Kind | | Rejected by |
|---|---|---|
| in the definition, some of them in the code too | 48 | a proof in the code or in a law |
| in the code alone | 27 | its contract |
| in the second statement, which then says less | 27 | a law |
| in the definition, the code, the second statement and the laws alike | 11 | `words.ml`, and `examples.py` |
| in `run.ml` | 11 | `runner_test.py` |
| in a program built without proofs | 9 | the test that is named |
| steps on trust, laws that are not total or say less, files left out, links, names given twice or hidden, types with a condition, words without an equation or with a weak one, emptied scripts, another compiler, library, solver or interpreter | 67 | `build.sh` |
| made in `build.sh` too | 1 | `examples.py`, as all proofs pass |

  The other 25 are 4 changes that are no mistake and are accepted, and 21 runs that show what a setting of the caller, an old file or a planted compiled file changes: nothing, but without the lines of `build.sh` for it something. A mistake that is made alike everywhere, and shows only for numbers that no example has, would pass.

- `against_reference.py`, beside `build.sh`: a second program by another author, [reference/image_areas](../../reference/image_areas/README.md), for all four questions. Not tried: memory that ends in the middle of the work, and a file of more than 480 MB.

## Speed

Measured once each on a Mac mini (arm64) with other work on it:

| Question | Pixels | Images | Groups | IN | Time | Memory |
|---|---|---|---|---|---|---|
| 1 | 1,000,000 | 20 | 4 | 176 MB | 3.0 s | 238 MB |
| 1 | 1,000,000 | 20 | 300 | 176 MB | 2.9 s | 247 MB |
| 1 | 10,000 | 1,000 | 300 | 80 MB | 7.1 s | 476 MB |
| 1 | 10,000,000 | 2 | 3 | 320 MB | 3.6 s | 385 MB |
| 2, 29 rings | 10,000,000 | | | 320 MB | 4.3 s | 880 MB |
| 3, 10 class maps | 1,000,000 | 20 | 4 | 248 MB | 3.5 s | 318 MB |
| 3, 1,000 class maps | 10,000 | 1,000 | 300 | 160 MB | 13.3 s | 710 MB |
| 4, 29 rings | 10,000,000 | 1 | 4 | 480 MB | 8.5 s | 504 MB |
| 4, 29 rings | 1,000,000 | 20 | 30 | 200 MB | 7.1 s | 231 MB |

In question 4 the code of a pixel is worked out again for each image. That is slower than keeping it, and needs no memory.

The whole file and the whole answer are in memory. The largest question that the rule allows, `n` · `T` = 10^9, is a file of 8 GB, and was not run.

## Reused, without a changed line

| From | What | |
|---|---|---|
| [native/sites](../sites/README.md) | `number_spec`, `pixel_code` | the numbers of a file, in both statements |
| | `pixel_spec` | rounding, the type of a figure and `missing`. Its sums are not used |
| | `text_plain`, `text_laws` | the text a second time, and that there is one |
| [native/library](../library/README.md) | `fill` | an array of a given length |
| [native/zones](../zones/README.md) | `real_spec`, `walk_spec`, `maps_spec` | only `code_of` in the last, which needs the others |

`build.sh` has one checksum for all of these.

What did not fit:

- *`number_laws.ml` of native/sites* is about the stored file. `file_laws.ml` has its laws for rows.
- *The means of native/sites and native/village_records.* The first has no reasons, no `least`, no groups and one image in a question. The second has no weights. Here the sums are kept for each class, so one pass over an image serves all groups.
- *`answer_spec.ml` of native/sites* opens the questions of that folder. Its first half, which writes a figure, is copied with the same names, so that `text_laws.ml` compiles unchanged.
- *The ring of native/zones* is one circle with a fixed radius, for the whole numbers of its own maps.
- *Sums in native/library* are over `int`. A sum here reaches 10^32.
- *The reader and the text format of native/village_texts* make a list of the characters and of the words. For 20,000,000 values that takes a deep stack and gigabytes, so the format here is that of native/sites.

## How the words were read

- **`M` that could be said.** The rule says that `M` means "it cannot be said". But with `h` = -100,000 no pixel is lower than the point, and with all 256 classes wanted a missing class is wanted too. By the order of the steps both give `M`, and so it is here.
- **The order of the answers** "for each group and each image" is taken as all images of the first group, then those of the second.
- **A wrong length of a list**, such as -2, is *Size* like 0 and 257. Only -1 is the word `all`.
- **An image with more or fewer entries than pixels** is no question by section 1, and nothing is said of it. In this format it is a file of another length and has the answer 2.
- **`M` in a list of classes**, or as `lo`, `hi` or any other number that the rule does not let be missing, is outside the range and refused by its name.
- **Two class maps.** By section 3b of the rule an image names its map, and the groups have their m, S, share and `open` for each map. In question 3 the figures stand image by image, and in question 1 group by group.
- **S in 0.001 ha.** The rule gives S in cm². Here the exact sum is divided once, a half up.
- **Rings with their groups.** Example 24 of the rule asks both together. An `M` of question 2 is a pixel without a class in question 1, and 0 is a class like others. So the list 0 is a group too. It is not the pixels in no ring: it also has those that lie in a ring and have a class that is not wanted, or are not lower than the point.
- **The first ring with `inner` = 0** has the point itself, by the exception. All other pixels follow the general rule.
