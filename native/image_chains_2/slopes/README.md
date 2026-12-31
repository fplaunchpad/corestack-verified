# A slope against a limit, and the label of 87

Section 4 of the [rule](../../../experiments/coverage/images/rule_10.md) in Vox, and its cosine in Lean. One question takes five heights and says whether the cell is steep. The other takes also the label of the classifier and the images of Sentinel-2 of a year, and says which label is left. The latitude is worked out from the row of the grid. Nothing is rounded between the inputs and the answer but the index of an image, to millionths, as rule 4 has it.

```
native/image_chains_2/build.sh                              # proves and tests the three programs
python3 -I native/image_chains_2/slopes/lean/check.py       # after build.sh: the theorems on the cosine, about 1 min, and 3 GB of the disk while it runs
python3 -I native/image_chains_2/breaks.py slopes           # deliberate mistakes, two at a time. For its Lean part run lean/check.py keep first
```

**What stays an input**: the label of the classifier. And the caller chooses, and the program cannot check:

- the cell of the height model in which the output pixel lies, with the `edge` of its grid and its `row`. A wrong row gives the slope at another latitude;
- the five heights, those of this cell and of its four neighbours;
- the images, and in each of them the pixel. A pixel that an image does not have is `M` in its three bands. For a year before 2017 the code takes the images of the year from July 2017: the caller then gives 2017 as `year`.

## Input and output

`native/build/image_chains_2/image_chains_2_slopes IN OUT`. A line is one question, with `M` for a missing number.

| Question | Words |
|---|---|
| steep | `1 own west east south north per edge row degree top under` |
| label | `2` and the same eleven, `start year zone cloud n`, and for each of the `n` images `time share QA60 band3 band4 band8` |

| Answer | |
|---|---|
| steep | `0 steep why`. `steep` is 1, 0 or `M`. `why` is 0 with 1 or 0, and with `M` it is 1 for a missing height and 5 when the bounds of the cosine do not decide |
| label | `0 steep why wet green label label_why last`, and the state and the distance of each of the three steps, as in row 7 of [native/image_labels](../../image_labels/README.md). `label_why` is 5 when the slope is not decided and a steep cell and a flat one come to different labels, and else 0. `last` is the last step that changed the label, or 0 |

`edge` is the latitude of the north edge of the grid in degrees, and `row` counts from 0 there. The code has a grid with `edge` 60 and `per` 1,200, a `degree` of 111,195,052 mm, and the limit 1/3, which is 30 degrees.

A question that is refused has its number alone, the first in this order:

| 2 | 31 | 33 | 32 | 34 | 27 | 30 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|---|
| no question | Height | Grid | Latitude | Limit | Label | Year | Zone | Size | Time | Value |

## How it is decided

The centre of the cell is at n / m degrees, with n = 2 · `per` · `edge` - (2 · `row` + 1) and m = 2 · `per`. With c = cos² of it the slope is at least the limit exactly when c · K ≤ x², where K = `top`/`under` · s² - y² (`cosine_spec.ml`). All else is a fraction.

1. c = (1 + cos 2φ) / 2. The cosine is a sum of 31 terms in units of 10^-60, with 50 digits of pi. Its two bounds are 10^-40 apart.
2. When both bounds say the same, this is the answer. When they differ, it is `M` with reason 5.
3. Then the steps of the label are followed for a steep cell and for a flat one. The label, `last`, and the state and distance of each step are given where both agree.

c is a fraction at 0, ±30, ±45 and ±60 degrees. No centre of a cell is there, so no exact way is needed.

## Proved

**The program** (`contract` in [build.sh](../build.sh)). For every input the program gives the text of the definition, and it is right by a second statement. Two right answers are equal. All proved code is total.

The second statement speaks of places in the line. It asks x² + y² · c ≥ t · s² · c, line 3 of the rule, where the definition has K on one side. It says each step of the label by itself, where the definition has a list of steps, it says when a start of 5 has no label, where the definition follows both ways and compares, and it says the largest `green` as one that an image has and none exceeds.

These laws are about the reply of the program (`Question_spec.reply`), for a line whose words are written out:

| Law | |
|---|---|
| `whole_slope` | a question of a slope has the first refusal that holds, by a list of plain comparisons, and no other. Else its answer is 0, `steep` and `why`: 1 without a height, 5 when `decided` of `cosine_spec.ml` does not decide, and else what it says |
| `whole_label` | the same for a question of a label, with the refusals of the start, the year, the zone and the images behind those of the slope. Then come `wet` and `green` of the images of the year, and what `known_steps`, `label_told` and `steps_told` say of the steps |
| `no_image_no_index`, `one_image_more` | `wet` and `green` for a list of any length: `M` without an image, and with one more the larger of its index and that of the others. An image has an index when its time is from 1 July of `year` to the end of 29 June in the zone, its share of clouds is below `cloud`, neither bit of `QA60` is set, and both bands are there and not below 0. The index is the fraction in millionths, a half up |
| `known_steps` | with a slope that is decided, or without a height: the label, `last`, and the state and distance of each step, in plain comparisons |

And these are about parts of the definition:

| Law | |
|---|---|
| `for_lean` | for a cell that is not refused, what goes into `decided` meets the premises of the theorems below, and the slope of the definition is what comes out |
| `never_there` | the centre of a cell is never at 0, ±30, ±45 or ±60 degrees |
| `own_alone` | the height of the cell itself matters only by being there |
| `all_mirrored` | the other side of the equator, west for east, or south for north gives the same |
| `steps_come_to` | what the three steps come to, as one table of the start, `steep` and `green` |
| `label_told` | the label and its reason for any slope, start and images, in plain comparisons. With a slope that is not decided the label is that of a steep cell when that of a flat one is the same, with reason 0, and else it is `M` with reason 5. Which images count it does not say |
| `steps_told` | with a slope that is not decided, `last` and each state and distance are there exactly when they are the same for a steep cell and a flat one |
| `images_alone` | `wet` and `green` do not depend on the slope or the start |

**The real cosine**, in Lean with Mathlib. The statements are in [lean/Asked.lean](lean/Asked.lean), about `Real.cos` and the real slope (x / (s cos φ))² + (y / s)²:

| Statement | |
|---|---|
| `steep_right` | with 1 the real slope is at least the limit |
| `flat_right` | with 0 it is below |
| `open_near` | with any other answer K is above 0, and x² / K lies within 10^-30 of c, as the rule demands. The proof gives 10^-40 |
| `no_fraction` | at a latitude that is a fraction of a degree, with any numerator and denominator, between 60° south and north and none of the seven, c is no fraction (by the theorem of Niven, which Mathlib has) |
| `closer_decides` | so for each question there is a distance such that any closer bounds decide |
| `never_equal` | there the slope is never equal to the limit when the heights of west and east differ |
| `cells_good`, `at_centre` | each cell that the rule allows meets the premises of all of these, its latitude is `edge` - (2 · `row` + 1) / (2 · `per`) degrees, and it is none of the seven |
| `cell_right` | so for each such cell 1 or 0 says whether the real slope at that latitude is at least the limit |

`lean/check.py` writes `cosine_spec.ml` in Lean with the translator of native/image_values, unchanged. [Said.txt](lean/Said.txt) has what the theorems, the statements and the translated definitions say as Lean has read them, without notations and with the full names. It was read beside the files that it comes from, and `lean/check.py` refuses any other text. Then it tests the translator: Lean evaluates `decided` on 600 questions near the limit, and the program gives the same. This is a test and no proof. No theorem spans both systems: that `steep` is right for the real slope follows for a reader who believes the translation. **For the cosine Lean stands alone.** The second statement takes the two bounds from `cosine_spec.ml` as the definition does, so it would share a mistake in them.

**The conditions are met** (`premises.ml`). A cell with any heights, grid, row and limit in their ranges is not refused. For each such cell, each start and each number of images up to 10,000 there is a question of a label with an answer. It is one of the year 2020, with one zone, one share of clouds and the same image each time, so it says nothing of other years, zones or images. That they are not refused either is `whole_label`.

**What the words mean.** `words.ml` and `letters.ml` have an equation for each word of the second statement and of `cosine_spec.ml`, and `marks.py` holds each against the text of its definition.

## Not proved

- That reason 5 never comes. No question with it is known: a short search of 469,000 cells came no closer than 1.9 · 10^-22, and the second program found 6.7 · 10^-21 in 14,580 slopes. Bounds within 10^-60 would make such a question unlikely to exist at all.
- How close bounds have to be for all questions together. `closer_decides` gives a distance for each question and no number.
- That Earth Engine gives the same. It rounds the slope to 32 bits before it compares, so a slope below 30° by less than a millionth of a degree counts as steep there. By the rule this is so for about 23 of 7.6 million pairs of steps next to the limit.
- That the rule is right, or that both statements read it right.

## Reused, and what is glue

The images, `green` and the steps are the files of native/image_labels, taken by `order.txt` and unchanged. Lines without blanks and comments:

| | Vox | Lean |
|---|---|---|
| a step that no folder had: the slope against the limit (`cosine_spec`, `cell_laws` in part) | about 60 | 421 |
| glue: which number goes where, the three steps, which question is refused | about 361 | 0 |
| all new lines that are proved | 421 | 421 |
| not proved (`run.ml`) | 18 | 0 |
| taken over, without the array library of Vox | 2,537 | 0 |

The laws for a reader in `build.sh`, 182 lines, are not among these.

`waves_sum`, `sine_low`, `sine_high` and `pi_near` in `Cosine.lean`, about 50 lines, are copied from native/watershed_texts/lean/Logarithms.lean, which speaks of the statements of its own folder. `index.ml` is a copy, and `run.ml` differs from that of month in the name alone.

## Trusted

What the [folder above](../README.md) trusts, and Lean and Mathlib, by checksum, and the translator.

## Tested only

- `examples.py`: 5,446 questions, among them the examples 20 and 21 of the rule, each of the 120 rows of a grid with one cell in a degree, both sides of the limit at 82 latitudes with the nearest limit that nine digits can say (about 10^-18 away), both ends of each range, each fault beside each of every later name, each number of each of three images out of its range, 448 with numbers well inside their ranges (heights, limits, grids, years, zones, shares of clouds, and each class), and questions made by chance. A third of the slopes made by chance have a limit next to the slope itself. All but these and the 206 nearest limits were worked out by hand.
- **The way behind reason 5.** As no question with it is known, `build.sh` links the program a second time with bounds that are 0.1 apart. For this `examples.py` has 30 questions worked out by hand, and 2,000 made by chance that are compared with `model.py`, whose bounds are as wide there. 260 of their labels have a slope that is not decided.
- `model.py`: the rule once more in Python, with another series, that of cos φ, and another pi. By the same author.
- `effects.py`: each number of 24 questions changed alone has an effect, but for the first word and the number of images, which say the layout.
- `runner_test.py`: 362 runs, as for month.
- `against_reference.py`: questions of five kinds for [the second program](../../../reference/image_chains_2/README.md), which another author wrote from the words alone. For the seeds 1, 4 and 5, 30,000 questions, no answer differs: 21,987 are answered. The second program decides every slope, so the comparison says nothing of reason 5. `build.sh` compares 50 of each kind.
- `breaks.py slopes` plants mistakes, and each is found where it should be:

| Kind | | Rejected by |
|---|---|---|
| in the definition, which is also the code | 53 | a proof in Vox |
| in the second statement, which then says less | 16 | a proof in Vox |
| alike in the definition and the second statement | 7 | a law, or `words.ml` and `examples.py` |
| the same in `words.ml` and `model.py` too | 6 | a law of `cell_laws.ml`, or `examples.py`. Four of them are on the way behind reason 5 |
| the same, but wrong for few questions, such as an own height of -32 m, a share of clouds above a half, or the years from 2100 on, and three that are wrong for many: heights to 9,999 m only, two neighbours exchanged, and the zone the other way | 13 | `whole_slope`, `whole_label` or a step to them in `contract`, with a counterexample. All other proofs hold. `examples.py` sees 12 |
| in `cosine_spec.ml`, for Lean, or in the proofs of Lean | 13 | `slopes/lean/check.py` |
| in the statements of Lean, with proofs that fit: a notation behind `//-`, a name of its own in the place of a real one, a statement that says less | 3 | `slopes/lean/check.py`, by `Said.txt` |
| in `run.ml` | 6 | `runner_test.py` |
| steps on trust, laws that say less, names hidden, a changed file of another folder or of Lean, emptied tests | 20 | `build.sh` |

  3 more changes are no mistake and are accepted. The laws in Vox say nothing of the real cosine: a wrong digit of pi passes them all. Lean refuses it, and `words.ml`, which has the numbers. An error behind the 18th digit is seen by no example.

## How the words were read

- **`start`** may be any class from 0 to 255, as in rule 4. The steps change 5 and 6 alone.
- **The first step** is the test "equal to 1", so its distance is 0 or -1.
- **`wet`** is given out as in rule 4, section 8b, though no step asks for it.
- **The refusals of the slope** come first also when the start is missing or no image is there.
