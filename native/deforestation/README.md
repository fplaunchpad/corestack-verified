# Risk of deforestation

Pipeline D in Vox: from three maps of forest and the distances to its edge to the expected loss of every pixel, for the test and for the application. The rule in words is [rule.md](../../experiments/pipelines/D/rule.md).

```
deforestation/build.sh               # checks the proofs, links the runner, runs the examples of section 9
python3 deforestation/breaks.py      # 101 deliberate mistakes, each has to be rejected
python3 deforestation/compare.py     # 2,000 random small maps against the rule in plain Python
python3 deforestation/speed.py 1000  # a made-up map of 12 million pixels with 1,000 divisions; needs numpy
```

## What is proved

[`Risk.risk`](risk.ml) takes eight columns of one length, three years, `gap` and `ahead`, any whole numbers. Its type says that the result `r` satisfies `is_result m r`, defined in [`risk_spec.ml`](risk_spec.ml):

- status 1 exactly when an input is outside section 2, otherwise status 2 exactly when nothing was lost from the first year to the last, otherwise the threshold and both stages;
- the threshold: the smallest distance, the first bin with 99.5% of the losses, and `N`;
- each stage: its fitted table and the regions of its prediction, in order, `T`, and status 3, 4 or 0 in this order;
- with status 0: for each region the class, `L` and `A` of its rate and its density; the density of every pixel; `rest`.

The exact densities are defined by what they have to satisfy: a real number `x > 0` for which the sum of `min(P, x * f)` over all pixels is `T`. For `T` = 0 it is `x` = 0, so that every density is 0. The result carries `x` as `level`, which is not kept when the program runs. The definition says nothing about rounds.

| Law | |
|---|---|
| `Laws.one_result` | two results for one input are equal in everything but `x`, so the definition has one answer |
| `Laws.result_shared_out` | in both stages the densities of all pixels and `rest` add up to `T`; `rest` is 0, or from 0 to below the number of pixels that can lose forest; no pixel gets more than `P` |
| `Spreading.one_answer` | two numbers `x` that give `T` give every region the same exact density |
| `Meaning.full_room` | when `T` is all the room, every pixel with a rate above 0 gets `P` |
| `Meaning.nearest`, `next_higher`, `refused` | the class that stands in, in the words of `gap` = 1, 2 and 0 |
| `Classes.class_is_first`, `class_falls`, `class_range` | the class is that of the first limit reached, never grows with the distance, and is from 1 to 30 |
| `Meaning.bin_holds`, `least_place`, `Threshold.least_below`, `Laws.not_before` | what a bin holds, that the smallest distance is one of a lost pixel and none is smaller, and that no bin before is enough |
| `Meaning.one_number`, `one_division`, `Says.lists_say` | a region is a pair; the lists have exactly the regions with a pixel, each once, in order |
| `Tables.region_range` | `0 <= L <= A` |

## What the figures mean on the input

A definition can have the same mistake as the code, and then every law that only uses the definition holds as well. These laws use the values of the input. `how_many f n` is the number of pixels for which `f` is true, and each `f` names its columns: `test_lost`, for example, is inside, forest in year 1, no forest in year 2, in division g, with `d1` in class c.

| Law | |
|---|---|
| `Plain.input_says`, `input_when` | the type of the input asks for eight columns of one length, and nothing else |
| `Plain.valid_says`, `valid_when`, `refused_input` | an input that is not refused is within every limit of section 2 at every pixel; one that is within them is not refused; a refused one has a limit of the whole that is not met, or a pixel that is wrong |
| `Plain.status_says` | which of the statuses 0, 1 and 2 there is, both ways |
| `Plain.low_says`, `threshold_says` | the smallest distance; `N - 12` is a whole number of 25 m above it; at most one loss in 200 is at `N + 13` or beyond, and more than that at `N - 12` or beyond, unless it is the first bin |
| `Plain.class_says`, `limits_are_even` | a distance is in class c exactly when it lies between two limits; every limit is the same fraction of the one before, from `N` to 25 |
| `Plain.amounts_say` | the two amounts, with a pixel of 25,000 mm by 25,000 mm |
| `Plain.test_figures`, `application_figures` | each count of a region or a class is a number of pixels, for the years of its stage |
| `Reading.test_lists`, `application_lists` | the line of every region in the table and in the prediction, or that it has none, whatever the status of either stage |
| `Reading.test_densities`, `application_densities` | `n` densities; -1, 0 or that of the line of the class and division, for every pixel |
| `Reading.test_refused`, `application_refused`, `Says.refused_region`, `refused_why` | when status 3 has to be, and what is so when it is |
| `Says.room_says` | status 4 exactly when `T` is more than `P` for each pixel with a rate above 0, when no region is without a rate |
| `Says.line_says`, `stands_in` | with status 0, one line for each region of the prediction; whose `L` and `A` it has; against every other class, why this one stands in |
| `Says.in_proportion` | any two densities below `P` are as their rates, but for the rounding, and a region that is not full never has less than its share. No `x` is needed to say it |
| `Says.all_says` | the densities as they stand in the result, without the -1, and `rest` add up to `T` |

`Says.stages_of` gives what the laws of [`says.ml`](says.ml) ask for from `is_result` alone, for both stages, also when one is refused.

## How the rounds find the answer

All rates get one denominator `d`, so a region has a whole weight `w = l * d / a`. A level `y` stands for `x = y * d`. A round keeps `P` for the regions that are full at `y` and shares the rest among the others, which gives the next level. The level never falls, and never gives more than `T`. When no further region is full, it gives exactly `T`. The set of full regions is not stored, as it follows from the level.

## Numbers

| | How |
|---|---|
| `d^29`, `N^(29-i) * 25^i` | up to 482 bits: `Bigint`. They are compared once for each whole distance below `N`, and a pixel looks its class up |
| `T` | at most 1.05 * 10^18, below 2^62. The products before the division are in `Bigint` |
| weights, levels, room, `x * l / a` | `Bigint` |
| `T3 - T1` | the years are any numbers, so the definition subtracts in `Bigint` |
| counts, sums over divisions, sums of densities | below 1.7 * 10^10 and 1.05 * 10^16: whole numbers of OCaml. `Tables.class_sums` and `Laws.regions_sum` have the bounds |

## Files

| | |
|---|---|
| `risk_spec.ml` | the definition |
| `threshold.ml`, `classes.ml` | sections 2 to 4, and 5 |
| `lines.ml`, `tables.ml` | counts of each region in one pass, sums of a class, rates |
| `spreading.ml` | section 7 for a list of regions |
| `stage.ml`, `risk.ml` | one stage, and the whole |
| `laws.ml`, `meaning.ml` | laws about every result that satisfies the definition, and about the definition |
| `plain.ml`, `says.ml`, `reading.ml` | what the figures mean on the values of the input |
| `run.ml`, `edges.ml` | not proved: the runner, and the examples |

From the library: `values`, `fill` and `by_key`, unchanged.

## The runner

`build/deforestation/run INPUT OUTPUT`

**Input**, little-endian: six 64-bit integers `n`, `T1`, `T2`, `T3`, `gap`, `ahead`, then eight columns of `n` 32-bit integers: `inside`, `division`, `s1`, `s2`, `s3`, `d1`, `d2`, `d3`. The file has exactly 48 + 32 `n` bytes. A shorter or longer one ends the program with a message and exit code 2. A negative `n` counts as no pixel, which is status 1.

**Text**, one item on a line, its name first. All numbers are whole, areas in mm². `S` is `test` or `application`.

| Line | |
|---|---|
| `status 0` | 1 or 2 when refused, and then nothing follows |
| `N 62` | the threshold |
| `S.status 0` | 3 or 4 when the stage is refused |
| `S.T 187500000` | the amount |
| `S.table CLASS DIVISION L A` | a line for each region of the fitted table |
| `S.region CLASS DIVISION PIXELS` | a line for each region of the prediction |
| `S.density CLASS DIVISION FROM L A DENSITY` | with status 0, a line for each region of the prediction: the class from which the rate came, the rate, the density |
| `S.rest 0` | with status 0 |

The exit code is 0 for every status of the rule.

**Output file**: the densities of the test and then of the application, `n` 64-bit integers each, little-endian, in the order of the input. A stage without status 0 is left out, so the file has `8 n` bytes for each stage with status 0, and none when both are refused.

## Changes of the definition

Each token of `risk_spec.ml` was changed alone: a comparison, a sign, `&&`, a number by one, a name for another of its kind. Of 1,133 changes 364 were no program. Vox rejected 764 of the other 769, two of them because it found no proof within its limits. The other 5 change nothing that can occur: a tie between two equal distances or at exactly `P`; `x` from 0 on where `T` is above 0; and two branches for a rate over 0 pixels, which no region has. A choice of the changes is in `breaks.py`, with 36 that make the same mistake in the definition and in the code.

## Not proved, and not said

- `run.ml`: reading, printing, writing. It also turns years that do not fit in 63 bits into years since the first.
- That the order of the pixels does not matter. The definition counts and adds, but no law says it.
- One law with the rate of a region, or the refusals 3 and 4, in the columns of the input alone. `Says` gives them in counts, and `Plain.test_figures` and `application_figures` turn each count into pixels.
- That the density law `in_proportion` and the sum fix the densities without `x`. That they are the only ones is `Laws.one_result`, by the definition.
- That there is memory. `Fill.blank` stops the program when there is none, so `risk` is not total. `risk_with`, which is given an array, is.
- Whether the distances are right, and everything else that the [boundary](../../experiments/pipelines/D/boundary.md) takes as given.
- Trusted: the Vox compiler, Z3, the C code of `Bigint` and of the arrays, and the real numbers of `Vox_real`, which exist only in proofs.

Speed on an Apple M4 Pro, 12 million pixels, 7 million inside, 800,000 with forest: about 3 s and 1.0 GB, with one division or with 1,000.
