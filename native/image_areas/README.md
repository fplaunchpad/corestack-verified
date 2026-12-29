# Means of images in an area, and pixels in rings

Sections 2 and 3 of the [rule](../../experiments/coverage/images/rule_3.md) in Vox, from the bytes of a file to the bytes given out. One program answers both questions: the figures of groups of pixels over many images, and in which ring around a point each pixel lies. [boundary.md](../../experiments/coverage/images/boundary.md) says where the rule stands. The images, the weights, the classes, the heights and the length of a degree are inputs. Nothing here says that they are right.

```
native/image_areas/build.sh             # proves everything, links the runner and tests it, about 2 min
python3 -I native/image_areas/breaks.py # deliberate mistakes, two at a time, about 14 min
```

## Input and output

`native/build/image_areas/image_areas IN OUT`. IN is one question: a row of whole numbers of 8 bytes each, the lowest byte first and with a sign (`<i8` in numpy), and nothing else. `M` is -10^18. That is outside the range of every number of the rule, so -1, -9999 and -10^12 are numbers like others.

| Question | The first numbers | Then |
|---|---|---|
| 1, groups | `1 n G T lo hi least a b` | the length of each of the `G` lists, -1 for the word `all`; the lists, one behind the other; `n` weights; `n` classes; `T` images of `n` values |
| 2, rings | `2 n R w px py h kx ky inner step` | the `w` wanted classes; `n` times x; `n` times y; `n` classes; `n` heights |

OUT is text with one figure on each line, and a minus alone for `M`. The first line is 0, or the reason for a refusal, and then there is no other.

| Question | Behind the 0 |
|---|---|
| 1 | n, W, `open`; for each group m, S, share; then for the first group in each image, the second group in each image and so on: mean, reason, k, K, known share |
| 2 | the code of each pixel |

| Refused | |
|---|---|
| 1 | no question: the first number is not 1 or 2, or there are fewer than 9 or 11 numbers |
| 2 | the file is longer or shorter than its numbers say |
| 11 to 17 | *Size*, *Weight*, *Class*, *Limits*, *Value*, *Least*, *Scale* |
| 21 to 27 | *Size*, *Point*, *Degree*, *Ring*, *Position*, *Class*, *Height* |

The first that holds is given, in this order but for 2: it comes behind *Size*, as the length follows from the sizes. A file without room for the lengths of the lists has 2, before these lengths are looked at.

The program prints `done` and ends with 0, also for a refusal. It ends with 1 for other words than two files, and with 3 when a file cannot be read or written, a reader goes away, the stack is full or anything else fails. OUT is opened when the whole answer is there, so it is as it was when IN cannot be read. After a full disk it can be there in part. IN and OUT can be one file, and then a failure to write loses the input.

## Files

| | |
|---|---|
| [group_spec.ml](group_spec.ml), [ring_spec.ml](ring_spec.ml), [asked_spec.ml](asked_spec.ml), [answer_spec.ml](answer_spec.ml) | the definition: section 2, section 3, the places in the file with the refusals, and writing |
| [tally_laws.ml](tally_laws.ml), [tally_code.ml](tally_code.ml), [layout_laws.ml](layout_laws.ml), [group_code.ml](group_code.ml), [circle_laws.ml](circle_laws.ml), [ring_code.ml](ring_code.ml), [program.ml](program.ml) | the code. One pass over the pixels for each image fills a table with the sums of each class, and a group adds up its classes. The ring is found by halving |
| [plain.ml](plain.ml), [plain_groups.ml](plain_groups.ml), [plain_rings.ml](plain_rings.ml), [plain_answer.ml](plain_answer.ml) | the second statement |
| [figure_laws.ml](figure_laws.ml), [place_laws.ml](place_laws.ml), [list_laws.ml](list_laws.ml), [account_laws.ml](account_laws.ml), [group_laws.ml](group_laws.ml), [ring_laws.ml](ring_laws.ml), [refusal_laws.ml](refusal_laws.ml) | that both say the same |
| [whole_laws.ml](whole_laws.ml) | that the second statement allows one answer |
| [heart_laws.ml](heart_laws.ml), [met_laws.ml](met_laws.ml) | what a reader would expect, and that the conditions of these laws are met |
| [run.ml](run.ml) | opens files and writes, not proved |
| [build.sh](build.sh), [marks.py](marks.py) | the checks, and the contract written out once more |
| [model.py](model.py), [examples.py](examples.py), [effects.py](effects.py), [runner_test.py](runner_test.py), [breaks.py](breaks.py) | tests |
| [against_reference.py](against_reference.py) | a test beside build.sh: made-up questions, answered by [a second program](../../reference/image_areas/README.md) that another author wrote from the words of the rule alone. For the seeds 1, 4 and 5, 11,620 questions, none of the answers differs. Questions with more than a million numbers are not among them |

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
| refusals | what is in its range | what is outside |
| text | written | read from its front |

It compiles in a folder without the definition. There it finds only the byte at a place and how many numbers a file has (from `number_spec.ml`), and the type of a figure. Both statements share these. The order of the numbers in the file, the limits and the order of the reasons stand in both in other words.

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
| `one_ring` | a distance is in one ring at most |
| `the_disc` | the rings together are what lies beyond the inner circle and not beyond the outer one, and the point itself when `inner` is 0 |
| `must_be_sure` | when no class and no height is missing, the code is a number |

**The conditions are met.** The pixels of each accepted file are fair (`pixels_are_fair`), and its point fits the laws on rings (`point_told`). Two neighbours in a list can change places (`swapped`). For each n, `G` and `T` within the limits there is an accepted file (`any_question_about_groups`), and for each n and `R` one about rings. Vox knows no character with a given number, so these two laws take as given that there is one for each number from 0 to 255.

**What the words mean.** `words.ml`, which `build.sh` writes, has an equation for each of 195 words, but for one: all of the definition, of the second statement and of the five files of laws that the contract speaks of. `marks.py` holds each against the text of its definition, sign by sign. The three constants of `number_spec.ml` and `pixel_spec.ml` have it as their type. The one without is `count`. It has a law in its place, as Vox does not allow its division in a statement. The files that come from other folders define words that are not used here, and these are among the 195.

None of this says that the rule is right, or that both statements read it right. Where they misread it in one way, only the examples can show it.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones, which takes a character as its number; `Fill.blank`, which makes an array of a given length and is not total, as memory can end; and [run.ml](run.ml), with a checksum of the text that was read and tested.

## Tested only

- `examples.py`: 310 questions, with all examples of the rule. The answers were worked out by hand from its words. They have the least and the largest of each range with its neighbours, a number beside the range on both sides, lists of 1, 2, 3, 255, 256 and 257 classes, and each reason for a refusal alone and with the next. `n` = 10,000,000 is run in `runner_test.py`. That `n` · `T` = 10^9 is allowed is proved, and the examples only show that it is no *Size*, as such a file has 8 GB.
- `model.py`: the rule once more in Python, by the same author. 8,000 made-up questions, no difference. It finds slips and no wrong reading.
- `effects.py` changes each of 97 numbers of 4 questions alone. Each leads to another answer, but for 8 that are listed there with the reason.
- `runner_test.py`: 13,830 runs, 8,000 of them the made-up questions. Each of the 256 bytes at each of the 8 places of two numbers, each number of three questions with a power of two added, pipes, links, names such as `-` and `.csv`, a full disk, standard error closed or full, signals, a full stack, one file for IN and OUT, 10,000,000 pixels without an image, and 10,000,000 pixels around a point, with 320 MB in.
- `breaks.py` plants 175 mistakes and settings, and each is found where it should be:

| Kind | | Rejected by |
|---|---|---|
| in the definition, some of them in the code too | 29 | a proof in the code or in a law |
| in the code alone | 17 | its contract |
| in the second statement, which then says less | 18 | a law |
| in the definition, the code, the second statement and the laws alike | 6 | `words.ml`, and `examples.py` |
| in `run.ml` | 11 | `runner_test.py` |
| in a program built without proofs | 6 | the test that is named |
| steps on trust, laws that are not total or say less, files left out, links, names given twice or hidden, types with a condition, words without an equation or with a weak one, emptied tests, another compiler, library, solver or interpreter | 62 | `build.sh` |
| made in `build.sh` too | 1 | `examples.py`, as all proofs pass |

  The other 25 are 4 changes that are no mistake and are accepted, and 21 runs that show what a setting of the caller, an old file or a planted compiled file changes: nothing, but without the lines of `build.sh` for it something. A mistake that is made alike everywhere, and shows only for numbers that no example has, would pass.

- No second program by another author was asked for this version. Not tried: memory that ends in the middle of the work, and a file of more than 320 MB.

## Speed

Measured once each on a Mac mini (arm64) with other work on it:

| Pixels | Images | Groups | IN | Time | Memory |
|---|---|---|---|---|---|
| 1,000,000 | 20 | 4 | 176 MB | 2.8 s | 242 MB |
| 1,000,000 | 20 | 300 | 176 MB | 2.8 s | 250 MB |
| 10,000 | 1,000 | 300 | 80 MB | 4.6 s | 410 MB |
| 10,000,000 | 2 | 3 | 320 MB | 3.3 s | 394 MB |
| 10,000,000 around a point, 29 rings | | | 320 MB | 13.8 s | 1,041 MB |

The proofs use at most about 820,000 units of the solver for one step.

The whole file and the whole answer are in memory. The largest question that the rule allows, `n` · `T` = 10^9, is a file of 8 GB, and was not run.

## Reused, without a changed line

| From | What | |
|---|---|---|
| [native/sites](../sites/README.md) | `number_spec`, `pixel_code`, `number_laws` | the numbers of a file, in both statements |
| | `pixel_spec` | rounding, the type of a figure and `missing`. Its sums are not used |
| | `text_plain`, `text_laws` | the text a second time, and that there is one |
| [native/library](../library/README.md) | `fill` | an array of a given length |
| [native/zones](../zones/README.md) | `real_spec`, `walk_spec`, `maps_spec` | only `code_of` in the last, which needs the others |

`build.sh` has one checksum for all of these.

What did not fit:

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
- **The first ring with `inner` = 0** has the point itself, by the exception. All other pixels follow the general rule.
