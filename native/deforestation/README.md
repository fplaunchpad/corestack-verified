# Risk of deforestation

Pipeline D in Vox: from three maps of forest and the distances to its edge to the expected loss of every pixel, for the test and for the application. The rule in words is [rule.md](../../experiments/pipelines/D/rule.md).

```
deforestation/build.sh               # checks the proofs, links the runner, runs the examples
python3 deforestation/breaks.py      # 89 deliberate mistakes, each has to be found
python3 deforestation/compare.py     # 2,000 random small maps against the rule in plain Python, and broken files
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
| `Meaning.one_number`, `table_has`, `table_rises`, `one_division` | a region is a pair; the table has exactly the regions with a counted pixel, in order |
| `Meaning.asked_has`, `asked_rises`, `line_for_each` | the same for the regions of the prediction, and the lines with the densities are those regions, one by one |
| `Classes.both_ends`, `even_steps` | limit 0 is `N`, limit 29 is 25 m, and the 29th power changes by the same factor `25/N` from each limit to the next |
| `Totals.threshold_in_words` | at least 99.5% of the losses are nearer than `N + 13`, and fewer nearer than `N - 12` |
| `Totals.rate_steps`, `class_total` | a region has its own rate, or that of its class, or that of the class that stands in; the sums over the divisions are numbers of pixels of the class |
| `Meaning.in_proportion`, `higher_rate` | exact densities below `P` are in proportion to the rates, a rate of 0 gives 0, and a higher rate gives no less |
| `Tables.region_range` | `0 <= L <= A` |

These are about a whole result and name the columns of the map, not the stages of the definition:

| Law | |
|---|---|
| `Totals.lists_hold` | the `A`, `L` and pixels of the lists add up to the pixels with these states in `s1`, `s2` and `s3` |
| `Totals.amounts` | `T` of the test is `P` for each pixel lost from `T2` to `T3`; `T` of the application is the whole part of `P * ahead *` (the sum of `L` in its table) `/ (T3 - T1)` |
| `Totals.pixel_in_lists` | every pixel is in the lists with its division and the class of `d1`, `d2` or `d3`; its density is that of its line, 0 or -1, each where the rule says so |
| `Totals.gap_kept` | when the table has a class, status 3 comes only with `gap` = 0, and no class of the table is one that `gap` prefers to a class that stands in. That this class is in the table itself is in `Totals.rate_steps` |

## What can find a mistake in the definition

The proof of the program compares it with the definition, so a mistake that is in both passes it. For `test_stage`, `application_stage` and `room` there is not even a second text, as the program runs the definition itself. The laws are what is left. `breaks.py` therefore plants 15 mistakes in the definition and in the program together, and expects a law to fail.

A law cannot know that a number of the rule is the right one. The limits of section 2 are only stated, in the definition and in the program. For them there are the examples in `edges.ml`, with both ends of every range and the first number beyond. `breaks.py` plants 6 such mistakes: Vox accepts them, and the examples fail. The laws state `P`, 25 m, 99.5% and the 12 m of `N` a second time, so a slip in one place is found, but not a wrong reading of the rule.

`class_of` is used by the laws of pixels as it is. What it means is in the laws of `Classes`.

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
| `laws.ml`, `meaning.ml`, `totals.ml` | laws about every result that satisfies the definition, about the definition, and about the result and the columns of the map |
| `run.ml`, `edges.ml` | not proved: the runner, and the examples of section 9, the open points and the ends of the ranges |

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

## Not proved, and not said

- `run.ml`: reading, printing, writing. It also turns years that do not fit in 63 bits into years since the first.
- That the order of the pixels does not matter. The definition counts and adds, but no law says it. Nor does a law say that the values that are not read have no effect; `compare.py` fills them with numbers out of range.
- That there is memory. `Fill.blank` stops the program when there is none, so `risk` is not total. `risk_with`, which is given an array, is.
- Whether the distances are right, and everything else that the [boundary](../../experiments/pipelines/D/boundary.md) takes as given.
- Trusted: the Vox compiler, Z3, the C code of `Bigint` and of the arrays, and the real numbers of `Vox_real`, which exist only in proofs.

Speed on an Apple M4 Pro, 12 million pixels, 7 million inside, 800,000 with forest: about 3 s and 1.0 GB, with one division or with 1,000.
