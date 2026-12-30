# A slope against a limit, and the label of 87

Section 4 of the [rule](../../../experiments/coverage/images/rule_10.md) in Vox, and its cosine in Lean. One question takes five heights and says whether the cell is steep. The other takes also the label of the classifier and the images of Sentinel-2 of a year, and says which label is left. Nothing is rounded between the inputs and the answer but the index of an image, to millionths, as rule 4 has it.

```
native/image_chains_2/build.sh                              # proves and tests this program and month
python3 -I native/image_chains_2/slopes/lean/check.py       # the theorems on the cosine, about 1 min, and 3 GB of the disk while it runs
python3 -I native/image_chains_2/breaks.py slopes           # deliberate mistakes, two at a time. For its Lean part run lean/check.py keep first
```

**What stays an input**: the label of the classifier, and which heights and which pixels of the images belong to the output pixel.

## Input and output

`native/build/image_chains_2/image_chains_2_slopes IN OUT`. A line is one question, with `M` for a missing number.

| Question | Words |
|---|---|
| steep | `1 own west east south north latitude per degree top under` |
| label | `2` and the same ten, `start year zone cloud n`, and for each of the `n` images `time share QA60 band3 band4 band8` |

| Answer | |
|---|---|
| steep | `0 steep why`. `steep` is 1, 0 or `M`. `why` is 5 when it is `M` because the bounds of the cosine do not decide, and else 0 |
| label | `0 steep why wet green label last`, and the state and the distance of each of the three steps, as in row 7 of [native/image_labels](../../image_labels/README.md). `last` is the last step that changed the label, or 0 |

A question that is refused has its number alone, the first in this order:

| 2 | 31 | 32 | 33 | 34 | 27 | 30 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|---|
| no question | Height | Latitude | Grid | Limit | Label | Year | Zone | Size | Time | Value |

## How it is decided

With c = cos² of the latitude the slope is at least the limit exactly when c · K ≤ x², where K = `top`/`under` · s² - y² (`cosine_spec.ml`). All else is a fraction.

1. At 0, ±30, ±45 and ±60 degrees c is 1, 3/4, 1/2 and 1/4. The answer is exact.
2. At any other latitude c = (1 + cos 2φ) / 2. The cosine is a sum of 31 terms in units of 10^-60, with 50 digits of pi. Its two bounds are 10^-40 apart.
3. When both bounds say the same, this is the answer. When they differ, it is `M` with reason 5.

## Proved

**The program** (`contract` in [build.sh](../build.sh)). For every input the program gives the text of the definition, and it is right by a second statement. Two right answers are equal. All proved code is total.

The second statement speaks of places in the line. It asks x² + y² · c ≥ t · s² · c, line 3 of the rule, where the definition has K on one side. It says each step of the label by itself, where the definition has a list of steps, and it says the largest `green` as one that an image has and none exceeds.

| Law | |
|---|---|
| `for_lean` | what goes into the numbers of `cosine_spec.ml` meets the premises of the theorems below, and `steep` is what comes out |
| `exact_there` | at the seven latitudes it is always decided |
| `own_alone` | the height of the cell itself matters only by being there |
| `all_mirrored` | the other side of the equator, west for east, or south for north gives the same |
| `steps_come_to` | what the three steps come to, as one table of the start, `steep` and `green` |

**The real cosine**, in Lean with Mathlib. The statements are in [lean/Asked.lean](lean/Asked.lean), about `Real.cos` and the real slope (x / (s cos φ))² + (y / s)²:

| Statement | |
|---|---|
| `steep_right` | with 1 the real slope is at least the limit |
| `flat_right` | with 0 it is below |
| `open_near` | with any other answer the latitude is none of the seven, K is above 0, and x² / K lies within 10^-30 of c, as the rule demands. The proof gives 10^-40 |
| `no_fraction` | at any other latitude, in billionths of a degree, c is no fraction (by the theorem of Niven, which Mathlib has) |
| `closer_decides` | so for each question there is a distance such that any closer bounds decide |
| `never_equal` | at any other latitude the slope is never equal to the limit when the heights of west and east differ |

`lean/check.py` writes `cosine_spec.ml` in Lean with the translator of native/image_values, unchanged. No theorem spans both systems: that `steep` is right for the real slope follows for a reader who believes the translation.

**The conditions are met** (`premises.ml`). Any heights, latitude, grid and limit in their ranges are not refused, and there are questions of a label for each number of images up to 10,000.

**What the words mean.** `words.ml` and `letters.ml` have an equation for each word of the second statement and of `cosine_spec.ml`, and `marks.py` holds each against the text of its definition.

## Not proved

- That reason 5 never comes. A rough count says that it should: there are about 10^50 questions, and one falls within 10^-40 of the limit by chance about once in 10^40. None is known, and none was searched for. So no example has it, and its path through the program is proved but not tested. Bounds within 10^-60 would make such a question unlikely to exist at all.
- How close bounds have to be for all questions together. `closer_decides` gives a distance for each question and no number.
- That the rule is right, or that both statements read it right.

## Reused, and what is glue

The images, `green` and the steps are the files of native/image_labels, taken by `order.txt` and unchanged. Lines without blanks and comments:

| | Vox | Lean |
|---|---|---|
| a step that no folder had: the slope against the limit (`cosine_spec`, `cell_laws` in part) | about 60 | 422 |
| glue: which number goes where, the three steps, which question is refused | about 280 | 0 |
| all new lines that are proved | 339 | 422 |
| not proved (`run.ml`) | 18 | 0 |
| taken over, without the array library of Vox | 2,537 | 0 |

`waves_sum`, `sine_low`, `sine_high` and `pi_near` in `Cosine.lean`, about 50 lines, are copied from native/watershed_texts/lean/Logarithms.lean, which speaks of the statements of its own folder. `index.ml` is a copy, and `run.ml` differs from that of month in the name alone.

## Trusted

What the [folder above](../README.md) trusts, and Lean and Mathlib, by checksum, and the translator.

## Tested only

- `examples.py`: 4,624 questions, among them the examples 20 and 21 of the rule, both sides of the limit at each of the seven latitudes and one billionth of a degree beside them, at 77 other latitudes the nearest limit on each side that nine digits can say (about 10^-18 away), both ends of each range, each fault beside each of every later name, each number of each of three images out of its range, and questions made by chance. A third of the slopes made by chance have a limit next to the slope itself.
- `model.py`: the rule once more in Python, with another series, that of cos φ, and another pi. By the same author.
- `effects.py`: each number of 24 questions changed alone has an effect, but for the first word and the number of images, which say the layout.
- `runner_test.py`: 362 runs, as for month.
- `against_reference.py`: questions of four kinds for [the second program](../../../reference/image_chains_2/README.md), which another author wrote from the words alone. For the seeds 1, 4 and 5, 24,000 questions, no answer differs: 16,149 are answered. That program can plant mistakes in itself. 54 of them change an answer of this section, and each is seen in the first 1,500 questions. `build.sh` compares 50 of each kind.
- `breaks.py slopes` plants mistakes, and each is found where it should be:

| Kind | | Rejected by |
|---|---|---|
| in the definition, which is also the code | 41 | a proof in Vox |
| in the second statement, which then says less | 12 | a proof in Vox |
| alike in the definition and the second statement | 8 | a proof of `words.ml`, and `examples.py` |
| the same in `words.ml` and `model.py` too | 5 | `examples.py` |
| in `cosine_spec.ml`, for Lean, or in the proofs of Lean | 14 | `slopes/lean/check.py` |
| in `run.ml` | 6 | `runner_test.py` |
| steps on trust, laws that say less, names hidden, a changed file of another folder or of Lean, emptied tests | 19 | `build.sh` |

  3 more changes are no mistake and are accepted. The laws in Vox say nothing of the real cosine: a wrong digit of pi passes them all. Lean refuses it, and `words.ml`, which has the numbers. An error behind the 18th digit is seen by no example.

## How the words were read

- **A missing slope has no reason** when a height is missing. The rule names a reason for "not decided" alone.
- **An open slope with `start` 5** makes the label missing from the start on, so all three steps have the state 5, "the label is missing". With another start the slope has no effect on the label.
- **`start`** may be any class from 0 to 255, as in rule 4. The steps change 5 and 6 alone.
- **The first step** is the test "equal to 1", so its distance is 0 or -1.
- **`wet`** is given out as in rule 4, section 8b, though no step asks for it.
- **The refusals of the slope** come first also when the start is missing or no image is there.
