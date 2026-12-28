# Risk of deforestation

Pipeline D in Vox: from three maps of forest and the distances to its edge to the expected loss of every pixel, for the test and for the application. The rule in words is [rule.md](../../experiments/pipelines/D/rule.md).

```
deforestation/build.sh               # checks the proofs, links the runner, runs the examples and runner.py
python3 deforestation/breaks.py      # 230 deliberate mistakes, each has to be rejected or found
python3 deforestation/compare.py     # 2,000 random small maps against the rule in plain Python
python3 deforestation/speed.py 1000  # a made-up map of 12 million pixels with 1,000 divisions; needs numpy
```

## What is proved

[`Program.run`](program.ml) takes the length of the input file and its numbers of 32 bits: the first 12, and the rest in eight equal parts. It ends for every such input and does not raise. Its type says that the output satisfies `is_output`, defined in [`format.ml`](format.ml):

- a file that is too short or too long is called so, by the length for its `n`;
- otherwise the maps are those of the file: which number is `n`, a year, `gap` or `ahead`, with all 64 bits, and which part is which column;
- the lines are `lines` of the result, with their names, order and numbers, and the numbers of the densities file are `densities` of the result: the arrays of the stages with status 0, the test first;
- the result `r` satisfies `is_result m r` for these maps `m`, defined in [`risk_spec.ml`](risk_spec.ml).

`is_result` says:

- status 1 exactly when an input is outside section 2, otherwise status 2 exactly when nothing was lost from the first year to the last, otherwise the threshold and both stages;
- the threshold: the smallest distance, the first bin with 99.5% of the losses, and `N`;
- each stage: its fitted table and the regions of its prediction, in order, `T`, and status 3, 4 or 0 in this order;
- with status 0: for each region the class, `L` and `A` of its rate and its density; the density of every pixel; `rest`.

[`Risk.risk`](risk.ml) is the calculation without the file. It takes eight columns of one length, three years of any size, `gap` and `ahead`.

The exact densities are defined by what they have to satisfy: a real number `x > 0` for which the sum of `min(P, x * f)` over all pixels is `T`. For `T` = 0 it is `x` = 0, so that every density is 0. The result carries `x` as `level`, which is not kept when the program runs. The definition says nothing about rounds.

| Law | |
|---|---|
| `Laws.one_result` | two results for one input are equal in everything but `x`, so the definition has one answer |
| `Laws.result_shared_out` | in both stages the densities of all pixels and `rest` add up to `T`; `rest` is 0, or from 0 to below the number of pixels that can lose forest; no pixel gets more than `P` |
| `Spreading.one_answer` | two numbers `x` that give `T` give every region the same exact density |
| `Meaning.full_room` | when `T` is all the room, every pixel with a rate above 0 gets `P` |
| `Meaning.nearest`, `next_higher`, `refused` | the class that stands in, for `gap` = 1, 2 and 0 of the input, for both stages |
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
| `Reading.test_rate`, `application_rate` | whose `L` and `A` a region has, in numbers of pixels, and against every other class why this one stands in, for the `gap` of the input |
| `Reading.test_lines`, `application_lines` | with status 0, one line for each region of the prediction, with that rate |
| `Reading.test_no_rate`, `test_room`, and the same for `application` | status 3 exactly when a region with forest has no such rate; without it, status 4 exactly when `T` is more than `P` for each pixel with forest whose rate is above 0 |
| `Says.in_proportion` | any two densities below `P` are as their rates, but for the rounding, and a region that is not full never has less than its share. No `x` is needed to say it |
| `Reading.test_sum`, `application_sum` | the densities as they stand in the result, without the -1, and `rest` add up to `T` |

`Says.stages_of` gives what the laws of [`says.ml`](says.ml) ask for from `is_result` alone, for both stages, also when one is refused.

## The same for what the program returns

The laws above hold for every result that satisfies the definition. [`told.ml`](told.ml) applies them to the output of `Program.run` and uses only its type, so a contract that says less is rejected there.

| Law | |
|---|---|
| `Told.run_says` | in one statement: when a file is too short or too long, which status there is, and for any class, division, other class and pixel all laws of the lists, lines, densities, statuses and sums of both stages, the amounts and the threshold |
| `Told.run_proportional` | the densities of any two regions are as their rates |
| `Told.refused_input`, `refused_test`, `refused_application` | for a refusal, the pixel or the region that is the reason |
| `Told.columns_say`, `settings_say`, `wide_says` | the places in the file, written out, and which number two halves of 32 bits are |
| `Told.written_out` | the lines of a result with two entries in each list, written out with their names |

## How the rounds find the answer

All rates get one denominator `d`, so a region has a whole weight `w = l * d / a`. A level `y` stands for `x = y * d`. A round keeps `P` for the regions that are full at `y` and shares the rest among the others, which gives the next level. The level never falls, and never gives more than `T`. When no further region is full, it gives exactly `T`. The set of full regions is not stored, as it follows from the level.

## Numbers

| | How |
|---|---|
| `d^29`, `N^(29-i) * 25^i` | up to 482 bits: `Bigint`. They are compared once for each whole distance below `N`, and a pixel looks its class up |
| `T` | at most 1.05 * 10^18, below 2^62. The products before the division are in `Bigint` |
| weights, levels, room, `x * l / a` | `Bigint` |
| `T3 - T1` | the years are any whole numbers: `Bigint` |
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
| `format.ml`, `program.ml` | the definition of the two formats, and the whole program |
| `plain.ml`, `says.ml`, `reading.ml`, `told.ml` | what the figures mean on the values of the input, for any result and for that of the program |
| `run.ml` | not proved: the runner |
| `edges.ml`, `runner.py` | tests: the examples with the numbers of section 2 to 7, and whole files for the runner |

From the library: `values`, `fill` and `by_key`, unchanged.

## The runner

`build/deforestation/run INPUT OUTPUT`

**Input**, little-endian: six 64-bit integers `n`, `T1`, `T2`, `T3`, `gap`, `ahead`, then eight columns of `n` 32-bit integers: `inside`, `division`, `s1`, `s2`, `s3`, `d1`, `d2`, `d3`. The file has exactly 48 + 32 `n` bytes, and the 64-bit numbers can have any value. A shorter or longer one ends the program with a message and exit code 2. A negative `n` counts as no pixel, which is status 1.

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

## Deliberate mistakes

Each token of `risk_spec.ml` was changed alone: a comparison, a sign, `&&`, a number by one, a name for another of its kind. Of 1,133 changes 364 were no program, and Vox rejected 764 of the other 769. The other 5 change nothing that can occur: a tie between two equal distances or at exactly `P`; `x` from 0 on where `T` is above 0; and two branches for a rate over 0 pixels, which no region has. That was done with years of 63 bits; for the lines of the years, `format.ml` and `program.ml` it was done as they are here. Of 647 changes 318 were no program, 323 were rejected, and 6 change nothing, such as -2 in place of -1 for a number that is no `int`.

`breaks.py` has a choice of the changes, 36 that make the same mistake in the definition and in the code, and the 95 changes of two reviews by their numbers. Vox rejects 222 of the 230. The other 8 are in `run.ml`, and `runner.py` finds them.

## Not proved, and not said

- `run.ml`: that the numbers are those of the bytes, that the characters are those of the lines, the messages and the exit code. It cuts the file into 12 numbers and eight equal parts and knows no more of the format.
- That there is memory. `Program.space` makes one array and stops the program when it cannot. It is given nothing of the input. Everything else is total, which does not count the memory and the stack that it needs.
- That the order of the pixels does not matter. The definition counts and adds, but no law says it.
- That the density law `in_proportion` and the sum fix the densities without `x`. That they are the only ones is `Laws.one_result`, by the definition.
- Whether the distances are right, and everything else that the [boundary](../../experiments/pipelines/D/boundary.md) takes as given.
- Trusted: the Vox compiler, Z3, the C code of `Bigint` and of the arrays, and the real numbers of `Vox_real`, which exist only in proofs.

Speed on an Apple M4 Pro, 12 million pixels, 7 million inside, 800,000 with forest: about 3 s and 1.0 GB, with one division or with 1,000.
